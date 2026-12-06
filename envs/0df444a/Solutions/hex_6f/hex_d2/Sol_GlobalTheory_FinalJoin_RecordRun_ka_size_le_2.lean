-- Prove2me | solution 2 for GlobalTheory.FinalJoin.RecordRun.ka_size_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:45.225846+00:00
-- url     : https://prove2.me/submissions/ba679919-55ef-45f2-a4ba-6828433bf631

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Theorems.hex_4f.hex_61.Thm_GlobalTheory_FinalJoin_RecordRun_DF_ka_le
import Theorems.hex_c1.hex_cb.Thm_Formalism_MainNotions_DIV_Cons_kaWt_n
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_82.hex_08.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_A_le_kf
import Theorems.hex_d4.hex_5b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Bs_b_ge
import Theorems.hex_e5.hex_9e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_le_Ab
import Theorems.hex_da.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_pos
import Theorems.hex_d3.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_b_pos
import Theorems.hex_c9.hex_a8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_enV
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of
import Theorems.hex_4a.hex_16.Thm_GlobalTheory_RunJoin_InhAll_DF_ka_le
import Theorems.hex_57.hex_6f.Thm_GlobalTheory_RunJoin_InhAll_extra_le
import Theorems.hex_5d.hex_33.Thm_GlobalTheory_RunJoin_InhAll_mu_le_r
import Theorems.hex_5a.hex_4b.Thm_GlobalTheory_RunJoin_InhAll_size_eq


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
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.RecordRun
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh GlobalTheory.RunJoin.InhAll GlobalTheory.FinalJoin
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} {j : ℕ}
variable (T : ParamsT D L P) (hK : DV.KapDef D) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L) (hx : 3 ≤ L.sc.x)
  (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include h1 h2
include S hZ hx
namespace GlobalTheory.FinalJoin.RecordRun
theorem _root_.solution : (kaR T hK j).size ≤ 7 * ((D.R.k : ℝ) * D.R.f * L.sc.b) := by
  have hR := rn_of T S hZ
  have a1 := DF_ka_le T hK hx h1 h2
  have a2 := extra_le hR (mu_le_r (D := D) (j := j))
  have hb := hR.b_pos
  have a3 := mul_le_mul_of_nonneg_right (A_le_kf (D := D)) hb.le
  have a4 := hR.b_le_Ab
  have a5 : (2 : ℝ) ≤ L.sc.b := le_trans (by norm_num) hR.toBs.b_ge
  rw [size_eq, show (kaR T hK j).n = D.R.nV from kaWt_n _ _ _ _, enV T]
  linarith
end GlobalTheory.FinalJoin.RecordRun
