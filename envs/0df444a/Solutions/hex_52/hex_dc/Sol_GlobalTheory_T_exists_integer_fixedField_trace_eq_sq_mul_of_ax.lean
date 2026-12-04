-- Prove2me | solution 1 for GlobalTheory.T.exists_integer_fixedField_trace_eq_sq_mul_of_ax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:44.540893+00:00
-- url     : https://prove2.me/submissions/fb20e623-5e55-4d8a-8dd6-ae75dfaeebbc

import Mathlib
import Definitions.hex_aa.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegerFixedFieldTraceEqSqMulOfAx
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_6d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegerFixedFieldTraceEqSqMulOfAxStatement
import Theorems.hex_76.hex_be.Thm_GlobalTheory_PMon_Ram_exists_integer_fixedField_trace_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p r : ℕ) (x : L) (a : (L ≃ₐ[F] L) → ℤ) (J : Subgroup (L ≃ₐ[F] L)) [J.Normal] (σ₁ : L ≃ₐ[F] L) (c : ℤ), (p : L) ≠ 0 → AxIn F L p → (∀ σ : L ≃ₐ[F] L, ∃ z ∈ 𝒪[L], σ x - x = (a σ : L) + (p : L) ^ r * z) → (∀ σ ∈ J, (p : ℤ) ^ r ∣ a σ) → c * (p : ℤ) ^ r = (J.index : ℤ) * a σ₁ → ∃ z : 𝒪[↥(IntermediateField.fixedField J)], Algebra.trace F ↥(IntermediateField.fixedField J) (z : ↥(IntermediateField.fixedField J)) = (p : F) ^ 2 * (c : F) := by
  first | exact @GlobalTheory.PMon.Ram.exists_integer_fixedField_trace_eq | exact GlobalTheory.PMon.Ram.exists_integer_fixedField_trace_eq | (intros; apply GlobalTheory.PMon.Ram.exists_integer_fixedField_trace_eq <;> assumption)
end _root_.GlobalTheory.T
