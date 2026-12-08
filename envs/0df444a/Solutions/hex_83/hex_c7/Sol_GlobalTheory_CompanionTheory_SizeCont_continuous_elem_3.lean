-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.SizeCont.continuous_elem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:41:01.905483+00:00
-- url     : https://prove2.me/submissions/dc8a5e80-740d-4c8b-9653-68198c3fefe2

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_50.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlaces
import Definitions.hex_f2.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLogSizeM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
open GlobalTheory.CompanionTheory.Size
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SizeCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem solution (p : Fin n × Fin n) :
    Continuous fun A : Matrix (Fin n) (Fin n) (Ad E) => A p.1 p.2 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
