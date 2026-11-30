-- Prove2me | solution 1 for GlobalTheory.TorsionForm.CurvExt.baseD_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:48.634454+00:00
-- url     : https://prove2.me/submissions/78200e4a-1df1-42b7-94f6-b02882809ec1

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_ea.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecompositionStatement
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibnizStatement
import Definitions.hex_26.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticommStatement
import Definitions.hex_56.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZeroStatement
import Definitions.hex_d6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnStatement
import Definitions.hex_3a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnSquarePeriodFunction
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.CurvExt
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.CurvExt
theorem _root_.solution (β : Fin n → E) (φ : E → ℂ) (b : E) (w : Ext (n + n + g)) :
    baseD β φ b w = ∑ i, (d10 φ b (β i) • wedge (dt g i) w + d01 φ b (β i) • wedge (dtb g i) w) := by
  simp only [baseD, wedge_smul]
end GlobalTheory.TorsionForm.CurvExt
