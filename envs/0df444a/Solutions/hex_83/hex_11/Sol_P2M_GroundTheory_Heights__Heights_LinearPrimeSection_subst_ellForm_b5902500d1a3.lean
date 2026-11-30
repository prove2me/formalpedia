-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_ellForm_b5902500d1a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:34.39519+00:00
-- url     : https://prove2.me/submissions/05d54c7d-e0bb-4e5e-a562-8a94b13b7714

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
omit [Fintype T]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {n : ℕ} (M : T → Fin (n + 2) → k) (c : T) (j₀ : Fin (n + 2)) (h : M c j₀ ≠ 0) :
    ∀ f, f - liftBack j₀ (subst M c j₀ f) ∈ Ideal.span {ellForm M c} := by
  set I := Ideal.span {ellForm M c}
  have key : (Ideal.Quotient.mkₐ k I).comp ((liftBack j₀).comp (subst M c j₀)) = Ideal.Quotient.mkₐ k I := by
    apply MvPolynomial.algHom_ext
    rintro (_ | j)
    · simp [subst, liftBack]
    · by_cases hj : j = j₀
      · subst hj
        simp only [AlgHom.comp_apply, subst, aeval_X, Option.elim, Fin.insertNth_apply_same]
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton']
        simp only [liftBack, map_neg, map_sum, map_mul, rename_C, rename_X, Option.map_some]
        refine ⟨-C (M c j)⁻¹, ?_⟩
        have e : ∀ j' : Fin (n + 1), C (M c (j.succAbove j') / M c j) * X (some (j.succAbove j')) =
            C (M c j)⁻¹ * (C (M c (j.succAbove j')) * X (some (j.succAbove j'))) := by
          intro j'
          rw [div_eq_mul_inv, C_mul]
          ring
        have hx : C (M c j)⁻¹ * C (M c j) = (1 : MvPolynomial (Option (Fin (n + 2))) k) := by
          rw [← C_mul, inv_mul_cancel₀ h, C_1]
        rw [ellForm, Fin.sum_univ_succAbove _ j]
        simp only [e, ← Finset.mul_sum]
        linear_combination (-X (some j)) * hx
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
        simp [subst, liftBack]
  intro f
  rw [← Ideal.Quotient.eq]
  have := congrArg (fun φ => φ f) key
  simpa using this.symm
end GroundTheory.Heights₂.Heights.LinearPrimeSection
