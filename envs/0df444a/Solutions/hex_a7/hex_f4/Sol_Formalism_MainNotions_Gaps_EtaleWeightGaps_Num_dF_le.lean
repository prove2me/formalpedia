-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.dF_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:50:31.016481+00:00
-- url     : https://prove2.me/submissions/3d4733d8-7c64-43dd-9aa4-71a21eff56da

import Definitions.hex_e1.hex_ce.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_DiscriminantPowEightLeSqrt
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
import Definitions.hex_62.hex_57.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NonvanishingSectionCondition
import Theorems.hex_d7.hex_5f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_eQ
import Theorems.hex_78.hex_cb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_dL
import Theorems.hex_67.hex_e2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_DF_wL_le
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
theorem _root_.solution : (DF (runOf T S hZ).wL : ℝ) ≤ 2 * ((D.R.f : ℝ) * D.R.r) * L.sc.b := by
  refine (rn_of T S hZ).dL ?_
  have h := (runOf T S hZ).DF_wL_le
  rw [eQ] at h
  exact h
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
