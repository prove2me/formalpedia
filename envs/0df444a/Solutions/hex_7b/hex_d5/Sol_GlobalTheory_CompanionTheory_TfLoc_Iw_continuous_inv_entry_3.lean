-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.TfLoc.Iw.continuous_inv_entry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:48:35.042228+00:00
-- url     : https://prove2.me/submissions/1e410162-6be0-4e4c-8951-96607b879fa9

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_d8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel PositivityTheory.Rg.Tf.Loc Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc GlobalTheory.CompanionTheory.TfLoc.Iw
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
theorem solution (i j : Fin m) :
    Continuous fun g : GL (Fin m) F => ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i j := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
