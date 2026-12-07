-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.G3.quadField_pf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:53:52.792184+00:00
-- url     : https://prove2.me/submissions/8b39aea1-1ca2-4bfe-b063-9033c52b0f41

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_8b.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NegOneNotSqSqrtTwo
import Definitions.hex_bf.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PQuadField
import Theorems.hex_9b.hex_d8.Thm_CompanionTheory_Rg_BcB_G3_quadField_pf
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
open QuadFieldP QuadraticAlgebra
theorem _root_.solution : QuadField := by
  first
  | exact CompanionTheory.Rg.BcB.G3.quadField_pf
  | (intros; exact CompanionTheory.Rg.BcB.G3.quadField_pf)
  | (apply CompanionTheory.Rg.BcB.G3.quadField_pf <;> first | assumption | infer_instance)
