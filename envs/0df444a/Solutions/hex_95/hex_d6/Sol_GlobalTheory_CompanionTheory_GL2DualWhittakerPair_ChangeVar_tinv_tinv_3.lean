-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar.tinv_tinv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:19:33.011871+00:00
-- url     : https://prove2.me/submissions/abf7f5d8-94f4-401e-88f6-c01656c18edb

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_01.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationFourthHypothesis
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_7e.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualChangeOfVariablesIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
theorem solution (z : GL (Fin 2) F) : tinv (tinv z) = z := by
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
  | (try unfold tinv; first | rfl | omega | ring | norm_num | simp_all | grind)
