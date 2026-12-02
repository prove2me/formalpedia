-- Prove2me | solution 1 for UnitaryProducts.norm_le_one_of_hermitian_off_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:07:02.399402+00:00
-- url     : https://prove2.me/submissions/61cfe540-d7a5-4197-8819-e231c5c1c04a

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_89.hex_69.Thm_UnitaryProducts_norm_le_add_of_abs_re_inner_deriv_le_off_countable
public import Theorems.hex_de.hex_a6.Thm_UnitaryProducts_evalCLM_apply
public import Theorems.hex_8f.hex_f6.Thm_UnitaryProducts_norm_evalCLM_apply_le
public import Theorems.hex_5f.hex_17.Thm_UnitaryProducts_re_inner_I_smul_hermitian_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {K U : ℝ → 𝕄} {a b : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hK : ∀ t ∈ Icc a b, t ∉ S → (K t).IsHermitian)
    (hUc : ContinuousOn U (Icc a b))
    (hU : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U (-I • (K t * U t)) (Icc a b) t)
    (hUa : ‖U a‖ ≤ 1) : ∀ t ∈ Icc a b, ‖U t‖ ≤ 1 := by
  intro t ht
  rw [← Matrix.l2_opNorm_toEuclideanCLM (U t)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hv := norm_le_add_of_abs_re_inner_deriv_le_off_countable
    (y := fun s ↦ evalCLM v (U s))
    (y' := fun s ↦ evalCLM v (-I • (K s * U s))) S hS ht.1 (le_refl 0)
    (((evalCLM v).continuous.comp_continuousOn hUc).mono hsub)
    (fun s hs hn ↦ ((evalCLM v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      ((hU s (hsub (Ioo_subset_Icc_self hs)) hn).mono hsub))
    (fun s hs hn ↦ by
      have he : evalCLM v (-I • (K s * U s)) =
          (-I : ℂ) • (Matrix.toEuclideanCLM (𝕜 := ℂ) (K s) (evalCLM v (U s))) := by
        simp only [map_smul, evalCLM_apply, map_mul, ContinuousLinearMap.mul_apply]
      rw [he, re_inner_I_smul_hermitian_eq_zero (hK s (hsub (Ioo_subset_Icc_self hs)) hn),
        abs_zero, zero_mul])
  exact ((by simpa only [zero_mul, add_zero] using hv :
    ‖evalCLM v (U t)‖ ≤ ‖evalCLM v (U a)‖).trans ((norm_evalCLM_apply_le _ _).trans
      (mul_le_mul_of_nonneg_right hUa (norm_nonneg _))))
end UnitaryProducts
