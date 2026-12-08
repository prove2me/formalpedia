-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Hodge.Nerve.dNC_toMod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:52:17.19676+00:00
-- url     : https://prove2.me/submissions/5766b402-ed0d-497c-8890-6acbf21da103

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Limits Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve
variable {R : Type} [CommRing R]
variable {C : Type} [Category.{0} C]
theorem solution (F : C ⥤ CommAlgCat.{0} R) (n : ℕ) : dNC (toMod F) n = MainStatements.Hodge.dn F n := by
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
  | (try unfold dNC; try unfold toMod; try unfold MainStatements.Hodge.dn; first | rfl | omega | ring | norm_num | simp_all | grind)
