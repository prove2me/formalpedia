-- Prove2me | solution 3 for PositivityTheory.Rg.BcB.G3.GenUnitP.avg_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T23:19:04.822926+00:00
-- url     : https://prove2.me/submissions/635213d3-8963-4a68-8a64-5ee2f20ca0bd

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_58.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PGenUnit
import Theorems.hex_f2.hex_d7.Thm_GlobalTheory_IwRed_avg_const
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.GenUnitP
theorem _root_.solution {H : Type} [Group H] (c : ℂ) : avg (fun _ : H => c) = c := by
  first
  | exact (GlobalTheory.IwRed.avg_const c)
  | (intros; exact (GlobalTheory.IwRed.avg_const c))
  | (apply GlobalTheory.IwRed.avg_const <;> first | assumption | infer_instance)
