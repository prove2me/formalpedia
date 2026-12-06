-- Prove2me | solution 1 for ssc_d1_active_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:34.35955+00:00
-- url     : https://prove2.me/submissions/c5b1cd56-5e98-4ab5-bc6e-ffe0bce68bfe

import Definitions.hex_d8.hex_0b.Def_SscParameters
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
private theorem sumHalves (x d : ℕ) : (Finset.range d).sum (fun j => x/2^j) ≤ 2*x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero,Nat.div_one]
    have shift (j : ℕ) : x/2^(j+1)=(x/2)/2^j := by rw [Nat.div_div_eq_div_mul,pow_succ']; 
    simp_rw [shift]
    have bound := ih (x/2)
    omega

theorem solution (s L M C depth : ℕ) (hC : 0<C)
    (large : (2*Ssc.D1.taperDenominator)^30*C^10 ≤ L)
    (active : Ssc.D1.leafThreshold s L < M) (shrink : M*8^depth ≤ C*s) :
    8^depth ≤ C*L.sqrt ∧
      0<Ssc.D1.phaseWidth L depth ∧ L^4≤(Ssc.D1.phaseWidth L depth)^5 ∧
      Ssc.D1.packetLogSize L depth ≤ 4*(L/Ssc.D1.taperDenominator) := by
  let K := Ssc.D1.taperDenominator
  let B := 2^depth
  let v := Ssc.D1.phaseWidth L depth
  have Kpos : 0<K := by decide
  have Bpos : 0<B := Nat.two_pow_pos _
  have Lpos : 0<L := lt_of_lt_of_le (by positivity : 0<(2*K)^30*C^10) large
  have Mpos : 0<M := Nat.zero_lt_of_lt active
  have lower : s≤L.sqrt*M := (ceilDiv_le_iff_le_mul (Nat.sqrt_pos.mpr Lpos)).mp active.le
  have depthBound : 8^depth ≤ C*L.sqrt := by
    apply Nat.le_of_mul_le_mul_left _ Mpos
    calc
      _ ≤ C*s := shrink
      _ ≤ C*(L.sqrt*M) := Nat.mul_le_mul_left _ lower
      _ = _ := by ring
  have sixth : B^6 ≤ C^2*L := by
    calc
      B^6 = (8^depth)^2 := by
        change ((2:ℕ)^depth)^6=(8^depth)^2
        rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_mul,←pow_mul]
        congr 1
        omega
      _ ≤ (C*L.sqrt)^2 := Nat.pow_le_pow_left depthBound _
      _ = C^2*L.sqrt^2 := mul_pow .. 
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' L)
  have major : (2*K*B)^5 ≤ L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 6≠0)).mp
    calc
      ((2*K*B)^5)^6 = (2*K)^30*(B^6)^5 := by ring
      _ ≤ (2*K)^30*(C^2*L)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sixth _)
      _ = (2*K)^30*C^10*L^5 := by ring
      _ ≤ L*L^5 := Nat.mul_le_mul_right _ large
      _ = L^6 := by ring
  have divPos : 0<K*B := Nat.mul_pos Kpos Bpos
  have fits : K*B≤L := by
    calc
      K*B ≤ 2*K*B := by rw [Nat.mul_assoc]; omega
      _ ≤ (2*K*B)^5 := Nat.le_self_pow (by decide) _
      _ ≤ L := major
  have vpos : 0<v := Nat.div_pos fits divPos
  have hv : L ≤ (2*K*B)*v := by
    have less := Nat.lt_mul_div_succ L divPos
    change L < K*B*(v+1) at less
    calc
      _ ≤ K*B*(v+1) := less.le
      _ ≤ K*B*(v+v) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have fifth : L^4 ≤ v^5 := by
    apply Nat.le_of_mul_le_mul_left _ Lpos
    calc
      L*L^4 = L^5 := by ring
      _ ≤ ((2*K*B)*v)^5 := Nat.pow_le_pow_left hv _
      _ = (2*K*B)^5*v^5 := mul_pow ..
      _ ≤ L*v^5 := Nat.mul_le_mul_right _ major
  refine ⟨depthBound,vpos,fifth,?_⟩
  have cap := sumHalves (L/K) (depth+1)
  unfold Ssc.D1.packetLogSize Ssc.D1.phaseWidth
  simp_rw [←Nat.div_div_eq_div_mul]
  change 2*(Finset.range (depth+1)).sum (fun j => L/K/2^j)≤4*(L/K)
  omega
