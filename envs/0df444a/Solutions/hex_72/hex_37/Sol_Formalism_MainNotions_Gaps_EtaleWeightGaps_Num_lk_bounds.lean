-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.lk_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:04:36.165813+00:00
-- url     : https://prove2.me/submissions/1df7d20b-d5a1-4e1d-afcf-3fc18b7a28c5

import Definitions.hex_62.hex_57.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NonvanishingSectionCondition
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_1b.hex_37.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FourthHypothesisOfParams
import Theorems.hex_7b.hex_0c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_A_le_Z
import Theorems.hex_da.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_pos
import Theorems.hex_d3.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_b_pos
import Theorems.hex_fd.hex_a2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_ka_le
import Theorems.hex_16.hex_ba.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_one_le_L
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of
import Theorems.hex_88.hex_c7.Thm_Formalism_MainNotions_WeightFamilies_Wt_one_le_size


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
theorem _root_.solution : 1 ≤ 1 + Real.log (runOf T S hZ).ka.size ∧ 1 + Real.log (runOf T S hZ).ka.size ≤ 6 * zBase L := by
  have hR := rn_of T S hZ
  have h1 := WeightFamilies.Wt.one_le_size (runOf T S hZ).ka
  have h2 := ka_le T S hZ
  have hA := hR.forty_eight_le_constant
  have hb := hR.b_pos
  constructor
  · have := Real.log_nonneg h1; linarith
  · have a1 : Real.log (runOf T S hZ).ka.size ≤ Real.log (4 * ((D.R.f : ℝ) * D.R.r) * L.sc.b) :=
      Real.log_le_log (by linarith) h2
    have a2 : Real.log (4 * ((D.R.f : ℝ) * D.R.r) * L.sc.b) = Real.log (4 * ((D.R.f : ℝ) * D.R.r)) + L.sc.L := by
      rw [Real.log_mul (by positivity) hb.ne']
      congr 1
      exact Real.log_exp _
    have a3 : Real.log (4 * ((D.R.f : ℝ) * D.R.r)) ≤ 4 * ((D.R.f : ℝ) * D.R.r) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have a4 := A_le_Z L
    have a5 : L.sc.L ≤ zBase L := by
      unfold zBase
      have := one_le_L L
      nlinarith
    linarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
