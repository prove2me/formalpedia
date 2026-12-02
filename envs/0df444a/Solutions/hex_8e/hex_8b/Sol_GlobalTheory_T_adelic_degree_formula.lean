-- Prove2me | solution 1 for GlobalTheory.T.adelic_degree_formula
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T09:30:54.527882+00:00
-- url     : https://prove2.me/submissions/43258b2e-24c4-40bc-9f81-e2f1df037075

import Mathlib
import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_2d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormulaStatement
import Theorems.hex_88.hex_15.Thm_GlobalTheory_CompanionTheory_DegAdelicProof_degAdelic_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
set_option maxHeartbeats 1000000
theorem solution : MulF → MulI → LogAbsBasic → FinSupp → DegAdelic := by
  first
  | exact (fun hh1 => (fun hh2 => (fun hh3 => (fun hh4 => (GlobalTheory.CompanionTheory.DegAdelicProof.degAdelic_of hh1 hh2 hh3 hh4)))))
  | (intros; exact (fun hh1 => (fun hh2 => (fun hh3 => (fun hh4 => (GlobalTheory.CompanionTheory.DegAdelicProof.degAdelic_of hh1 hh2 hh3 hh4))))))
  | (apply GlobalTheory.CompanionTheory.DegAdelicProof.degAdelic_of <;> first | assumption | infer_instance)
