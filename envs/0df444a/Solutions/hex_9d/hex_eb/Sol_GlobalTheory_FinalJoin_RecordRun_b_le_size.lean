-- Prove2me | solution 1 for GlobalTheory.FinalJoin.RecordRun.b_le_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:41:35.872903+00:00
-- url     : https://prove2.me/submissions/a8ecacef-9c68-4ed4-8df3-91b4de47a267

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
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_FinalJoin_RecordRun_aP_eq_rat
import Theorems.hex_c1.hex_cb.Thm_Formalism_MainNotions_DIV_Cons_kaWt_n
import Theorems.hex_55.hex_a6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_f_ge
import Theorems.hex_e0.hex_15.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_r_ge
import Theorems.hex_16.hex_74.Thm_GlobalTheory_RunJoin_InhAll_one_le_mu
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
namespace GlobalTheory.FinalJoin.RecordRun
theorem _root_.solution (T : ParamsT D L P) (hK : DV.KapDef D) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    L.sc.b ≤ (kaR T hK j).size := by
  have hk : 5 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  obtain ⟨τ, h0⟩ := exists_thick L
  have a1 := (L.win_thick j h1 h2 τ h0).1
  have hp : 0 < (D.R.sigW j).1 := by show 0 < D.R.k + j - 1; omega
  have e := aP_eq_rat T hK h1 h2 τ ⟨0, hp⟩
  unfold DV.sigPar at e
  rw [dif_pos (show 0 < D.R.k - 1 by omega)] at e
  have a2 := (L.cloud_v τ ⟨0, show 0 < D.R.k - 1 by omega⟩).1
  have a3 : (kaR T hK j).aP τ ⟨0, hp⟩ ≤ WeightAlgebra.DF (kaR T hK j) := by
    unfold WeightAlgebra.DF degP
    refine le_trans ?_ (Finset.single_le_sum (f := fun τ => (∑ i, (kaR T hK j).aP τ i) + ∑ i, (kaR T hK j).aM τ i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ))
    exact le_add_right (Finset.single_le_sum (f := (kaR T hK j).aP τ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have a4 : ((kaR T hK j).aP τ ⟨0, hp⟩ : ℝ) ≤ WeightAlgebra.DF (kaR T hK j) := by exact_mod_cast a3
  have hn : (kaR T hK j).n = D.R.nV := kaWt_n _ _ _ _
  have a5 : (D.R.k : ℝ) + j + D.R.t ≤ (D.R.nV : ℝ) + 1 := by
    exact_mod_cast (by unfold Ranks.nV Ranks.r; omega : D.R.k + j + D.R.t ≤ D.R.nV + 1)
  have hf : (8 : ℝ) ≤ D.R.f := by exact_mod_cast f_ge D
  have hr : (6 : ℝ) ≤ D.R.r := by exact_mod_cast r_ge D
  have hm := one_le_mu (D := D) (j := j)
  have a6 : (D.R.nV : ℝ) ≤ D.R.f * mu D j * D.R.r * D.R.nV := by
    refine le_mul_of_one_le_left (Nat.cast_nonneg _) ?_
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hm) (by linarith)
  have a7 : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  rw [size_eq, hn]
  push_cast at e
  linarith
end GlobalTheory.FinalJoin.RecordRun
