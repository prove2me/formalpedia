-- Prove2me | solution 1 for GlobalTheory.LeviDesc.hint_comp_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:21:46.933995+00:00
-- url     : https://prove2.me/submissions/312954f7-ca93-4d69-acca-8c490f5f7bf8

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedOpenCompactEqIntegralDivStatement
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionDistribHaarCharEqAbsHalfSqStatement
import Definitions.hex_93.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompLinearMapMatrixNonarchLocalFieldStatement
import Definitions.hex_9d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactIntegralMatrixAddSubgroupStatement
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompLinearAutLocallyConstantCompactSupportMatrixStatement
import Definitions.hex_df.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedMatrixIntegralCompLinearEquivDet
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_13.hex_89.Thm_GlobalTheory_T_adicCompletion_distribHaarChar_eq_absHalf_sq
import Theorems.hex_ed.hex_83.Thm_GlobalTheory_T_comp_linearAut_locallyConstant_compactSupport_matrix
import Theorems.hex_3e.hex_10.Thm_GlobalTheory_T_exists_open_compact_integralMatrixAddSubgroup
import Theorems.hex_fa.hex_b8.Thm_GlobalTheory_T_haarIntegralNormalizedOpenCompact_eq_integral_div
import Theorems.hex_35.hex_a9.Thm_GlobalTheory_T_integral_comp_linearMap_matrix_nonarchLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open MeasureTheory
namespace GlobalTheory.LeviDesc
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (a b : ℕ) (L : Matrix (Fin a) (Fin b) (w.adicCompletion E) →ₗ[w.adicCompletion E] Matrix (Fin a) (Fin b) (w.adicCompletion E)) (φ : Matrix (Fin a) (Fin b) (w.adicCompletion E) → ℂ), LinearMap.det L ≠ 0 → (∃ U : AddSubgroup (Matrix (Fin a) (Fin b) (w.adicCompletion E)), IsOpen (U : Set (Matrix (Fin a) (Fin b) (w.adicCompletion E))) ∧ ∀ x, ∀ y ∈ U, φ (x + y) = φ x) → HasCompactSupport φ → hint (intMat a b w) (fun X => φ (L (Multiplicative.toAdd X))) = (absHalf w (LinearMap.det L) ^ 2)⁻¹ * hint (intMat a b w) (fun X => φ (Multiplicative.toAdd X)) := by
  intro E _ _ w a b L φ hL hU hc
  obtain ⟨Λ, hΛo, hΛc, hΛ⟩ := GlobalTheory.T.exists_open_compact_integralMatrixAddSubgroup E w a b
  obtain ⟨hU', hc', hlc⟩ := GlobalTheory.T.comp_linearAut_locallyConstant_compactSupport_matrix E w a b L φ hL hU hc
  letI : MeasurableSpace (Matrix (Fin a) (Fin b) (w.adicCompletion E)) := borel _
  haveI : BorelSpace (Matrix (Fin a) (Fin b) (w.adicCompletion E)) := ⟨rfl⟩
  let μ : Measure (Matrix (Fin a) (Fin b) (w.adicCompletion E)) := Measure.addHaar
  have hμ : μ.IsAddHaarMeasure := inferInstance
  rw [hΛ, GlobalTheory.T.haarIntegralNormalizedOpenCompact_eq_integral_div _ μ hμ Λ hΛo hΛc _ hU' hc', GlobalTheory.T.haarIntegralNormalizedOpenCompact_eq_integral_div _ μ hμ Λ hΛo hΛc _ hU hc,
    GlobalTheory.T.integral_comp_linearMap_matrix_nonarchLocalField _ a b L hL φ μ hμ, GlobalTheory.T.adicCompletion_distribHaarChar_eq_absHalf_sq E w _ hL]
  ring
end GlobalTheory.LeviDesc
