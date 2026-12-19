-- Prove2me | solution 1 for PrimeGap186.trial_normalized_power_inputs
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:52:49.138101+00:00
-- url     : https://prove2.me/submissions/6ed356f8-22d3-4f67-8aff-2853f520f47e

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
namespace PrimeGap186.NormInput
lemma down (a b : ℕ) (hb : 0 < b) : ((a/b : ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b
lemma up (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ (((a+b-1)/b : ℕ):ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr
  have h : a ≤ ((a+b-1)/b)*b := by
    rw [mul_comm]
    have := Nat.mod_lt (a+b-1) hb
    have := Nat.mod_add_div (a+b-1) b
    omega
  exact_mod_cast h
lemma ratio (A B L U : ℕ) (Z : ℝ) (hb : 0 < B) (hl : 0 < L)
    (lo : (L:ℝ) ≤ Z) (hi : Z ≤ U) :
    ((A/(B*U):ℕ):ℝ) ≤ (A:ℝ)/(B*Z) ∧
    (A:ℝ)/(B*Z) ≤ (((A+B*L-1)/(B*L):ℕ):ℝ) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hl
  have hz := hp.trans_le lo
  have hu : 0 < U := by exact_mod_cast hz.trans_le hi
  constructor
  · refine (down A (B*U) (by positivity)).trans ?_
    rw [Nat.cast_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hi (by positivity))
  · refine le_trans ?_ (up A (B*L) (by positivity))
    rw [Nat.cast_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left lo (by positivity))
set_option maxHeartbeats 800000 in
lemma power (S C H P Q T d w L U e : ℕ) (Z : ℝ)
    (hs : 0 < S) (hc : 0 < C) (hq : 0 < Q) (hd : 0 < d)
    (hH : H*C = S*S) (hl : 0 < L) (lo : (L:ℝ) ≤ S*Z) (hi : (S:ℝ)*Z ≤ U) :
    let A := P*w*H*T^e
    let B := Q*d^e
    let x := (S:ℝ)*(((w:ℝ)/C * (P/Q : ℝ) / Z) * ((T:ℝ)/d)^e)
    ((A/(B*U):ℕ):ℝ) ≤ x ∧ x ≤ (((A+B*L-1)/(B*L):ℕ):ℝ) := by
  intro A B x
  have hb : 0 < B := by unfold B; positivity
  have hz : (0:ℝ) < Z := pos_of_mul_pos_right
    ((show (0:ℝ)<L by exact_mod_cast hl).trans_le lo) (Nat.cast_nonneg _)
  have he : (H:ℝ) = S*S/(C:ℝ) :=
    (eq_div_iff (by positivity : (C:ℝ) ≠ 0)).mpr (by exact_mod_cast hH)
  have eq : x = (A:ℝ)/(B*(S*Z)) := by
    unfold A B x
    push_cast
    rw [he, div_pow]
    field_simp
  rw [eq]
  exact ratio A B L U _ hb hl lo hi
end PrimeGap186.NormInput
open PrimeGap186.NormInput
set_option exponentiation.threshold 512 in
set_option maxHeartbeats 2400000 in
theorem solution (l w u : Fin 98264 → ℕ) (hw : ∀ j, l j ≤ w j ∧ w j ≤ u j) :
    let S : ℕ := 2^176
    let d : ℕ := 2*(2624989*98304)
    let T := fun j : ℕ => (2*j+1)*2742997
    let X := fun j => 100*d + T j
    let Y := fun j => 5*d + 907*T j
    let P := fun j => (21*100*d*Y j + 179*5*d*X j)^2
    let Q := fun j => (200*X j*Y j)^2
    let L := ∑ j ∈ Finset.range 98264, S*P j / Q j
    let U := ∑ j ∈ Finset.range 98264, (S*P j + Q j - 1) / Q j
    let A := fun (v : Fin 98264 → ℕ) (j : Fin 98264) (e : ℕ) =>
      P j.val * v j * 2^288 * T j.val ^ e
    let B := fun (j : Fin 98264) (e : ℕ) => Q j.val * d^e
    let a := fun j : Fin 98264 =>
      ((w j : ℝ) / 2^64) * (trialProfileValue j.val : ℝ)^2 / (trialProfileNormalizer : ℝ)
    let t := fun j : Fin 98264 => (trialCellMidpoint j.val : ℝ)
    0 < L ∧ (L:ℝ) ≤ S*(trialProfileNormalizer : ℝ) ∧
    (S:ℝ)*(trialProfileNormalizer : ℝ) ≤ U ∧
    ∀ j e, ((A l j e / (B j e * U) : ℕ):ℝ) ≤ S*(a j * t j ^ e) ∧
      (S:ℝ)*(a j * t j ^ e) ≤ (((A u j e + B j e * L - 1) / (B j e * L) : ℕ):ℝ) := by
  intro S d T X Y P Q L U A B a t
  have hd : 0 < d := by decide
  have hS : 0 < S := by decide
  have hQ (j : ℕ) : 0 < Q j := by unfold Q X Y; positivity
  have ht (j : ℕ) : (trialCellMidpoint j : ℝ) = (T j : ℝ)/d := by
    norm_num [trialCellMidpoint, trialMesh, T, d]
    ring
  have hp (j : ℕ) : (trialProfileValue j : ℝ)^2 = (P j:ℝ)/Q j := by
    unfold trialProfileValue trialProfile
    push_cast
    rw [ht]
    unfold P Q X Y
    push_cast
    field_simp
    ring
  have hZ : (S:ℝ)*(trialProfileNormalizer : ℝ) =
      ∑ j ∈ Finset.range 98264, ((S*P j:ℕ):ℝ)/Q j := by
    unfold trialProfileNormalizer
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp,mul_div_assoc]
  have hl : 0 < L := by
    refine lt_of_lt_of_le (b := S*P 0 / Q 0) ?_ (Finset.single_le_sum
      (f := fun j => S*P j / Q j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by decide)))
    exact Nat.div_pos (by decide) (hQ 0)
  have lo : (L:ℝ) ≤ S*(trialProfileNormalizer : ℝ) := by
    rw [hZ]
    unfold L
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => down _ _ (hQ i)
  have hi : (S:ℝ)*(trialProfileNormalizer : ℝ) ≤ U := by
    rw [hZ]
    unfold U
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => up _ _ (hQ i)
  refine ⟨hl,lo,hi,?_⟩
  intro j e
  have h := power S (2^64) (2^288) (P j.val) (Q j.val) (T j.val) d (w j) L U e
    (trialProfileNormalizer : ℝ) hS (by decide) (hQ _) hd (by decide) hl lo hi
  have mid : ((A w j e / (B j e * U) : ℕ):ℝ) ≤ S*(a j * t j ^ e) ∧
      (S:ℝ)*(a j * t j ^ e) ≤ (((A w j e + B j e * L - 1) / (B j e * L) : ℕ):ℝ) := by
    unfold a t
    rw [hp,ht]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using! h
  have mono (v v' : Fin 98264 → ℕ) (h : v j ≤ v' j) : A v j e ≤ A v' j e :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
  constructor
  · apply le_trans _ mid.1
    exact Nat.cast_le.mpr (Nat.div_le_div_right (mono l w (hw j).1))
  · apply le_trans mid.2
    exact Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (mono w u (hw j).2) _) _))
