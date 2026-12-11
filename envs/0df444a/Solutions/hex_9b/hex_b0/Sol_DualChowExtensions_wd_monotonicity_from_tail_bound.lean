-- Prove2me | solution 1 for DualChowExtensions.wd_monotonicity_from_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:16:13.742229+00:00
-- url     : https://prove2.me/submissions/da6e34d2-9102-44d4-9b84-cd9dacca5418

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Theorems.hex_9d.hex_c7.Thm_DualChowExtensions_sumPrefix_nonneg
import Theorems.hex_c1.hex_e6.Thm_DualChowExtensions_wd_four_term_identity

open DualChowExtensions

theorem solution
    (Ψ ψ : Nat → Int) (j tailLen : Nat) (T_upper : Int)
    (hΨ_nn : 0 ≤ Ψ (j + 1))
    (hψ_j_nn : 0 ≤ ψ j)
    (hψ_dec : ψ (j + 1) ≤ ψ j)
    (hΨ_dec : Ψ (j + 1) ≤ Ψ j)
    (hΨ_ge_ψ_jp : ψ (j + 1) ≤ Ψ (j + 1))
    (hP_nn : ∀ k, k < j → 0 ≤ ψ k)
    (hT_nn : 0 ≤ sumRange (fun i => Ψ i - ψ i) (j + 2) tailLen)
    (hT_le : sumRange (fun i => Ψ i - ψ i) (j + 2) tailLen ≤ T_upper)
    (hQuad : (Ψ j - Ψ (j + 1)) * T_upper ≤ Ψ (j + 1) * Ψ (j + 1)) :
    let Pj := sumPrefix ψ j
    let T := sumRange (fun i => Ψ i - ψ i) (j + 2) tailLen
    let wj := Ψ j + Pj
    let wjp := Ψ (j + 1) + Pj + ψ j
    let dj := Ψ j + (Ψ (j + 1) - ψ (j + 1)) + T
    let djp := Ψ (j + 1) + T
    wj * djp ≤ wjp * dj := by
  intro Pj T wj wjp dj djp
  have hPj : 0 ≤ Pj := sumPrefix_nonneg ψ j hP_nn
  have hdiff_nn : 0 ≤ Ψ j - Ψ (j + 1) := by omega
  have hT1a : (Ψ j - Ψ (j + 1)) * T ≤ (Ψ j - Ψ (j + 1)) * T_upper :=
    Int.mul_le_mul_of_nonneg_left hT_le hdiff_nn
  have hTerm1 : 0 ≤ Ψ (j + 1) * Ψ (j + 1) - (Ψ j - Ψ (j + 1)) * T := by omega
  have hdj_ge : Ψ (j + 1) ≤ dj := by dsimp only [dj]; omega
  have hT2a : Ψ (j + 1) * ψ (j + 1) ≤ Ψ (j + 1) * ψ j :=
    Int.mul_le_mul_of_nonneg_left hψ_dec hΨ_nn
  have hT2b : Ψ (j + 1) * ψ j ≤ dj * ψ j :=
    Int.mul_le_mul_of_nonneg_right hdj_ge hψ_j_nn
  have hT2c : dj * ψ j = ψ j * dj := Int.mul_comm _ _
  have hTerm2 : 0 ≤ ψ j * (Ψ j + (Ψ (j + 1) - ψ (j + 1)) + T) - Ψ (j + 1) * ψ (j + 1) := by
    dsimp only [dj] at hT2b hT2c
    omega
  have hTerm3 : 0 ≤ Pj * (Ψ j - ψ (j + 1)) :=
    Int.mul_nonneg hPj (by omega)
  have hid := wd_four_term_identity (Ψ j) (ψ j) (Ψ (j + 1)) (ψ (j + 1)) Pj T
  dsimp only [wj, wjp, dj, djp] at hid ⊢
  omega
