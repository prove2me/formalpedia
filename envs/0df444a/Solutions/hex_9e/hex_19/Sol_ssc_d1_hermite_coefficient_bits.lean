-- Prove2me | solution 1 for ssc_d1_hermite_coefficient_bits
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:03.742055+00:00
-- url     : https://prove2.me/submissions/345af8d3-3d58-48a1-9b27-93fca48832dd

import Theorems.hex_4f.hex_a9.Thm_ssc_d1_hermite_jet_height
import Theorems.hex_7e.hex_46.Thm_ssc_d1_hermite_numeric_envelopes
namespace CoefficientBitsProof
open Ssc.D1.RationalJet

private theorem nonnegative (xs : List ℚ) : 0≤mass xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact add_nonneg (abs_nonneg _) ih

private theorem item {q : ℚ} {xs : List ℚ} (h : q∈xs) : |q|≤mass xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|mem
    · exact le_add_of_nonneg_right (nonnegative _)
    · exact (ih mem).trans (le_add_of_nonneg_left (abs_nonneg _))


end CoefficientBitsProof

theorem solution {a p : ℕ} (b t : Ssc.D1.Grid a) (u h : ℕ) (data : ℕ → ZMod (2^p)) :
    let N := 2^(a+1)
    let L := N*(h*u)
    let m := h*(u-Ssc.D1.gridLevel t)
    let d := (a+1)*N*L*m
    let B := d+m+p+(2+(a+2)*L)*m
    ∀ q ∈ Ssc.D1.RationalJet.quotientJet (Ssc.D1.centeredGridRep b) u h t data,
      q.den ≤ 2^d ∧ q.num.natAbs ≤ 2^B := by
  let N := 2^(a+1)
  let L := N*(h*u)
  let m := h*(u-Ssc.D1.gridLevel t)
  let d := (a+1)*N*L*m
  let v := (2+(a+2)*L)*m
  let B := d+m+p+v
  let Q := Ssc.D1.RationalJet.quotientJet (Ssc.D1.centeredGridRep b) u h t data
  obtain ⟨_,_,den,amp⟩ := ssc_d1_hermite_jet_height b t u h data
  obtain ⟨bigDen,bigMass,absNum⟩ := ssc_d1_hermite_numeric_envelopes a L m
  change (N.factorial^L)^m≤2^d at bigDen
  change (2+(N+1)^L)^m≤2^v at bigMass
  change ∀ q ∈ Q, q.den≤2^d ∧ q.num.natAbs≤2^B
  intro q hq
  have hd : q.den≤2^d := (Nat.le_of_dvd (by positivity : 0<(N.factorial^L)^m) (den q hq)).trans bigDen
  refine ⟨hd,?_⟩
  have hqv := (CoefficientBitsProof.item (xs:=Q) hq).trans amp
  have hm : (m:ℚ)≤(2:ℚ)^m := by exact_mod_cast m.lt_two_pow_self.le
  have hw : (2+((N:ℚ)+1)^L)^m≤(2:ℚ)^v := by exact_mod_cast bigMass
  have hq' : |q|≤(2:ℚ)^(m+p+v) := by
    rw [pow_add,pow_add]
    exact hqv.trans (mul_le_mul (mul_le_mul_of_nonneg_right hm (by positivity)) hw (by positivity) (by positivity))
  have hden : (q.den:ℚ)≤(2:ℚ)^d := by exact_mod_cast hd
  have out : (q.num.natAbs:ℚ)≤(2:ℚ)^B := by
    rw [absNum]
    have res := mul_le_mul hq' hden (Nat.cast_nonneg q.den) (by positivity)
    calc
      _ ≤ _ := res
      _ = (2:ℚ)^B := by rw [←pow_add]; congr 1; dsimp [B]; omega
  exact_mod_cast out
