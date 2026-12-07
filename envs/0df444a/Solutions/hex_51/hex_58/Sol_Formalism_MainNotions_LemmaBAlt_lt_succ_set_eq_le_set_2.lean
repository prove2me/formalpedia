-- Prove2me | solution 2 for Formalism.MainNotions.LemmaBAlt.lt_succ_set_eq_le_set
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:41.941485+00:00
-- url     : https://prove2.me/submissions/069211c0-2eaf-4db0-83cf-088d79980141

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
theorem solution (i : Fin N) : {j : Fin N | j.val < i.succ.val} = {j : Fin N | j ≤ i} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
