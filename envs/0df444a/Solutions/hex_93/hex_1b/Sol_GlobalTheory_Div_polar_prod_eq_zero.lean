-- Prove2me | solution 1 for GlobalTheory.Div.polar_prod_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:13:39.601221+00:00
-- url     : https://prove2.me/submissions/45cc41ef-6d23-494b-bdfb-9b0e9a5e4232

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_30.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFunctionalVanishesOnMonomial
import Theorems.hex_5d.hex_e8.Thm_GlobalTheory_PolarFlat_altSum_eq_zero
import Theorems.hex_94.hex_36.Thm_GlobalTheory_PolarFlat_polar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ArInt
theorem solution (D : ℕ) (Ψ : MvPolynomial (Fin D) ℝ →ₗ[ℝ] ℝ) (j : Fin D)
    (h : ∀ n : Fin D → ℤ, Ψ (lin (fun i => (n i : ℝ)) ^ D) =
      Ψ (lin (fun i => (Function.update n j 0 i : ℝ)) ^ D)) :
    Ψ (∏ k, MvPolynomial.X k) = 0 := by
  classical
  let e : Finset (Fin D) → Fin D → ℤ := fun S i => if i ∈ S then 1 else 0
  have hlin : ∀ S, lin (fun i => ((e S i : ℤ) : ℝ)) = ∑ i, if i ∈ S then (X i : MvPolynomial (Fin D) ℝ) else 0 := by
    intro S
    unfold lin
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [e, hi]
  have hB : ∑ S : Finset (Fin D), ((-1 : ℤ) ^ S.card) •
      Ψ ((∑ i, if i ∈ S then (X i : MvPolynomial (Fin D) ℝ) else 0) ^ D) = 0 := by
    refine GlobalTheory.PolarFlat.altSum_eq_zero D j _ fun S hj => ?_
    have hu : Function.update (e (insert j S)) j 0 = e S := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [e, hj]
      · simp [e, hi, Function.update_of_ne hi]
    rw [← hlin (insert j S), ← hlin S, h, hu]
  have hP := congrArg Ψ (GlobalTheory.PolarFlat.polar D)
  rw [map_sum] at hP
  simp_rw [map_zsmul] at hP
  rw [hB, map_nsmul, map_zsmul] at hP
  have hcard : (Finset.univ.filter fun f : Fin D → Fin D => Function.Surjective f).card ≠ 0 := by
    apply Finset.card_ne_zero_of_mem (a := id)
    simp [Function.surjective_id]
  have h1 := (smul_eq_zero.1 hP.symm).resolve_left hcard
  rw [zsmul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by simp)
