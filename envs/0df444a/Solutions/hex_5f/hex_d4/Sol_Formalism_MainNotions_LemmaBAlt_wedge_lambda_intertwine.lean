-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.wedge_lambda_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:42:31.076635+00:00
-- url     : https://prove2.me/submissions/e649ada3-2209-412a-8b3c-4308fdcb3db5

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_15.hex_6c.Thm_Formalism_MainNotions_LemmaBAlt_lambda_wedge_conjugate
import Theorems.hex_a4.hex_33.Thm_Formalism_MainNotions_LemmaBAlt_conjugate_operator_sum
import Theorems.hex_a8.hex_d7.Thm_Formalism_MainNotions_LemmaBAlt_right_wedge_eq_sum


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
variable {n : ℕ} {P : Type*} [CommRing P]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (u v : Fin n → P) (θ : P) (x : Fin n → P) (K : Finset (Fin n) → P) :
    wedgeR (fun m => x m + (θ - 1) * v m * ∑ b, u b * x b) (lambdaOperator u v θ K) = lambdaOperator u v θ (wedgeR x K) := by
  rw [right_wedge_eq_sum, right_wedge_eq_sum]
  exact conjugate_operator_sum (exteriorWedge P) (lambdaOperator u v θ) u v (θ - 1) (fun b => lambda_wedge_conjugate u v θ b) x K
end Formalism.MainNotions.LemmaBAlt
