-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelEqProof.map_pFin_ratGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:49.439748+00:00
-- url     : https://prove2.me/submissions/59b5b2ca-40c2-4f1f-a325-ae345f6950c2

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_87.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapPFinThetaGL
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelEqProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
namespace GlobalTheory.CompanionTheory.AdelEqProof
theorem _root_.solution (d : GL (Fin n) E) :
    GeneralLinearGroup.map (pFin E) (ratGL E n d) = ratF E n d := by
  apply Units.ext
  ext i j
  rfl
end GlobalTheory.CompanionTheory.AdelEqProof
