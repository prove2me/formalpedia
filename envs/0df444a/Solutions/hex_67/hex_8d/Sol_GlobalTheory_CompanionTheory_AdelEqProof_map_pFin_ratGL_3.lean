-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.AdelEqProof.map_pFin_ratGL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:52:50.942946+00:00
-- url     : https://prove2.me/submissions/299d9f4c-0bbb-4e07-a0dd-f51a26c07162

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_87.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapPFinThetaGL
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
theorem solution (d : GL (Fin n) E) :
    GeneralLinearGroup.map (pFin E) (ratGL E n d) = ratF E n d := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold GeneralLinearGroup.map; try unfold pFin; try unfold ratGL; first | rfl | omega | ring | norm_num | simp_all | grind)
