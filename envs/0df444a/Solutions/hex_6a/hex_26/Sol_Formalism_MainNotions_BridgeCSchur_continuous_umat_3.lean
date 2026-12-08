-- Prove2me | solution 3 for Formalism.MainNotions.BridgeCSchur.continuous_umat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:23:26.193057+00:00
-- url     : https://prove2.me/submissions/d9a256c7-fe1d-400b-8378-08f5bbb1eea9

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution : Continuous (fun g : Formalism.REAL.UJ ε => umat g) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Formalism.REAL.UJ; try unfold umat; first | fun_prop | continuity | measurability | simp_all | aesop)
