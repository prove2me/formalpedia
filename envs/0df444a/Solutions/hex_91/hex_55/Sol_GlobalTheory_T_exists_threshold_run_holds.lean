-- Prove2me | solution 1 for GlobalTheory.T.exists_threshold_run_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T07:10:26.515853+00:00
-- url     : https://prove2.me/submissions/e1df1fd2-240b-4306-b79a-bf444f01310b

import Mathlib
import Definitions.hex_17.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsThresholdRunHolds
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_59.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsThresholdRunHoldsStatement
import Theorems.hex_5d.hex_30.Thm_GlobalTheory_FinalJoin_runHolds_of_parOK
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∃ x₀ : ℝ → ℝ → ℝ, ∀ (D : D7) (T : Top D) (h : LawsP T) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p : ℕ), (∀ j, InR D j → ParOK T EX p j) → RunHolds x₀ h hinj EX p := by
  first | exact @GlobalTheory.FinalJoin.runHolds_of_parOK | exact GlobalTheory.FinalJoin.runHolds_of_parOK | (intros; apply GlobalTheory.FinalJoin.runHolds_of_parOK <;> assumption)
end _root_.GlobalTheory.T
