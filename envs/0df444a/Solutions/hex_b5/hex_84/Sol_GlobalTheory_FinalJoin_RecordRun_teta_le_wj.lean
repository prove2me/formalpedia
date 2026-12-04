-- Prove2me | solution 1 for GlobalTheory.FinalJoin.RecordRun.teta_le_wj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:05:13.383107+00:00
-- url     : https://prove2.me/submissions/f0f5769d-a075-4d17-b64f-3a00ddbd48a5

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Theorems.hex_99.hex_f8.Thm_GlobalTheory_FinalJoin_RecordRun_exists_thick
import Theorems.hex_bd.hex_d7.Thm_P2M_GlobalTheory_FinalJoin_RecordRun_b__pos_d58e5895f9f1
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_da.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_pos
import Theorems.hex_d3.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_b_pos
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
namespace GlobalTheory.FinalJoin.RecordRun
theorem _root_.solution (P : ParameterChoice' D L) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau) :
    (D.R.t : ℝ) * L.etaSz ≤ wj D j τ := by
  obtain ⟨τ0, h0⟩ := exists_thick L
  have a1 := (L.win_thick j h1 h2 τ0 h0).1
  have a2 := P.X''_ratio j j τ0 τ h1 h2 h1 h2
  have hx : 0 < L.sc.x := by linarith [L.sc.one_lt_alt]
  have hb := b_pos L
  have hn : (0 : ℝ) < D.R.n := by
    have : 1 ≤ D.R.n := Formalism.HC.Frame.ord_pos _
    exact_mod_cast this
  have hb' := b'_pos L
  have hw : 0 < L.sc.w'' D.R.n := by unfold Scale.w''; positivity
  refine P.teta.trans ?_
  have a3 := a1.trans a2
  unfold Scale.X'' Scale.a at a3
  rw [div_mul_eq_mul_div, le_div_iff₀ hw] at a3
  rw [div_le_iff₀ hx]
  refine le_of_mul_le_mul_left ?_ hb
  linarith
end GlobalTheory.FinalJoin.RecordRun
