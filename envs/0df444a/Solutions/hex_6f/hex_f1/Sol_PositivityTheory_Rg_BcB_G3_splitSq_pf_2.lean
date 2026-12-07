-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.G3.splitSq_pf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:50:52.182971+00:00
-- url     : https://prove2.me/submissions/dd6053df-e086-4bb2-a91a-aec8c9f4ccf0

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_58.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PSplitSq
import Theorems.hex_fc.hex_1a.Thm_CompanionTheory_Rg_BcB_G3_splitSq_pf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3
theorem _root_.solution (h1 : TensorCompl) : SplitSq := by
  first
  | exact (CompanionTheory.Rg.BcB.G3.splitSq_pf h1)
  | (intros; exact (CompanionTheory.Rg.BcB.G3.splitSq_pf h1))
  | (apply CompanionTheory.Rg.BcB.G3.splitSq_pf <;> first | assumption | infer_instance)
