-- Prove2me | solution 1 for GlobalTheory.RunJoin.InhAll.setC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:45:53.085247+00:00
-- url     : https://prove2.me/submissions/d87e6ac4-dbc2-4db6-9221-525b1ed35252

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Theorems.hex_28.hex_c0.Thm_GlobalTheory_RunJoin_InhAll_prog_last
import Theorems.hex_87.hex_9d.Thm_GlobalTheory_RunJoin_InhAll_dimY_eq_top
import Theorems.hex_3b.hex_7c.Thm_GlobalTheory_RunJoin_InhAll_n0_le_Ns
import Theorems.hex_55.hex_ad.Thm_GlobalTheory_RunJoin_InhAll_isL
import Theorems.hex_a3.hex_01.Thm_GlobalTheory_RunJoin_InhAll_isF
import Theorems.hex_56.hex_66.Thm_GlobalTheory_RunJoin_InhAll_gap_prog
import Theorems.hex_ac.hex_af.Thm_GlobalTheory_RunJoin_InhAll_ncAt_ka
import Theorems.hex_f6.hex_62.Thm_GlobalTheory_RunJoin_InhAll_ka_size_le
import Theorems.hex_20.hex_2e.Thm_GlobalTheory_RunJoin_InhAll_wL_size_le
import Theorems.hex_77.hex_72.Thm_Formalism_BasicNotions_ParamsT_nP_ge
import Theorems.hex_5a.hex_2c.Thm_Formalism_BasicNotions_ParamsT_nW_40
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_82.hex_08.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_A_le_kf
import Theorems.hex_da.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_pos
import Theorems.hex_15.hex_a9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_sq_mul_sq_le
import Theorems.hex_5f.hex_e4.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_isF
import Theorems.hex_70.hex_d1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_isL
import Theorems.hex_21.hex_41.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_ka_size_le
import Theorems.hex_a3.hex_05.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_ncAt_ka
import Theorems.hex_70.hex_91.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_wL_size_le
import Theorems.hex_d3.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_b_pos
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of
import Theorems.hex_4a.hex_6c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_two_mul_order_sq_le_length
import Theorems.hex_42.hex_5c.Thm_P2M_Formalism_BasicNotions_ParamsT_even_nP__d16dd7786498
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
open GlobalTheory GlobalTheory.RunJoin GlobalTheory.RunJoin.InhAll
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh
open GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {j : ℕ}
variable {L : SizeData₂ D} {P : ParameterChoice' D L}
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include h1 h2
namespace GlobalTheory.RunJoin.InhAll
theorem _root_.solution {B : WeightFamilies.Prov D} {Q : ModuliIntegralCharts.Prov D} (X : PJ D B Q j) (hO : OPO L B) {C A : ℝ} (hD : DomAt D L j T.nWn C) :
    SetC L X 10 C A (ka j (runOf T S hZ)) (wL j (runOf T S hZ)) (wF j (runOf T S hZ)) T.TO T.nP T.nWn (h0R T) := by
  have hTpos : 0 < T.TO := by have := T.TO_40; omega
  have hd : WeightFamilies.dimY D j = T.Dp := (dimY_eq_top h1 h2).trans (dm_eq T)
  have hb0 : (0 : ℝ) ≤ L.sc.b := (Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.b_pos L).le
  have hkf : (0 : ℝ) ≤ (D.R.k : ℝ) * D.R.f * L.sc.b :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hb0
  have hAk := mul_le_mul_of_nonneg_right (A_le_kf (D := D)) hb0
  have h2T : 2 * (T.TO : ℝ) ^ 2 ≤ ((runOf T S hZ).kl : ℝ) := two_mul_order_sq_le_length T S hZ
  unfold SetC
  refine ⟨rfl, fun τ i hi => ?_, fun τ i hi => ?_, ?_, fun τ => ?_, fun τ i hi => ?_, fun τ i hi => ?_, ?_,
    T.even_nP₂, T.nP_ge, T.nW_lo.2.2, ?_, T.nW_lo.1, (runOf T S hZ).split, isL (runOf T S hZ) h1 h2,
    isF (runOf T S hZ), ?_, ?_, ?_, ?_, ?_, T.nW_40, ?_, ?_, hO, hD⟩
  · exact gap_prog (runOf T S hZ) h1 h2 (l := (runOf T S hZ).kl) i hi
  · exact gap_prog (runOf T S hZ) h1 h2 (l := (runOf T S hZ).Tq * (runOf T S hZ).Q0) i hi
  · unfold h0R; exact le_rfl
  · have h := ncAt_ka (runOf T S hZ) h1 h2 τ
    have h' : ((runOf T S hZ).kl : ℝ) + D.R.t + 1 ≤ (ncAt (ka j (runOf T S hZ)) τ : ℝ) := by exact_mod_cast h
    have ht : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
    unfold h0R
    nlinarith [sq_nonneg (T.TO : ℝ)]
  · have e : (ka j (runOf T S hZ)).aP τ i = (runOf T S hZ).kl := prog_last _ _ _ i (by omega)
    rw [e]; unfold h0R; linarith
  · have e : (ka j (runOf T S hZ)).aM τ i = (runOf T S hZ).Tq * (runOf T S hZ).Q0 :=
      prog_last _ _ _ i (by omega)
    rw [e]
    have hR := rn_of T S hZ
    have hq : L.sc.b ≤ (T.TO : ℝ) * (q0N T : ℝ) := hR.q0lo
    have hA : ((D.R.f : ℝ) * D.R.r) ^ 2 * (T.TO : ℝ) ^ 2 ≤ L.sc.b := hR.sq_mul_sq_le
    have h48 : (48 : ℝ) ≤ (D.R.f : ℝ) * D.R.r := hR.forty_eight_le_constant
    have hTq : T.TO ≤ (runOf T S hZ).Tq := by
      show T.TO ≤ T.TO + WeightFamilies.dimY D D.R.m + 2; omega
    have hTq' : (T.TO : ℝ) ≤ ((runOf T S hZ).Tq : ℝ) := by exact_mod_cast hTq
    have hq0 : (0 : ℝ) ≤ (q0N T : ℝ) := Nat.cast_nonneg _
    have hm := mul_le_mul_of_nonneg_right hTq' hq0
    have hsq : 2 * (T.TO : ℝ) ^ 2 ≤ ((D.R.f : ℝ) * D.R.r) ^ 2 * (T.TO : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); nlinarith
    have ec : (((runOf T S hZ).Tq * (runOf T S hZ).Q0 : ℕ) : ℝ) = ((runOf T S hZ).Tq : ℝ) * (q0N T : ℝ) := by
      push_cast; rfl
    rw [ec]; unfold h0R; linarith
  · have h := ka_size_le T S hZ h1 h2
    nlinarith
  · unfold sizeConstantAtParamsWeight; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · have hT : (0 : ℝ) < (T.TO : ℝ) := by exact_mod_cast hTpos
    rw [le_div_iff₀ hT]
    have h := wL_size_le T S hZ h1 h2
    nlinarith
  · exact hTpos
  · rw [hd]; have := T.TO_40; omega
  · rw [hd]; exact T.TO_40
  · rw [hd]; exact T.TO_nW
  · calc n0 D j ≤ _ := n0_le_Ns h1 h2
      _ = D.R.r + 2 * (2 * 5 ^ 4 * D.R.r) * (T.Dp + 1) := by rw [← dm_eq T]; try rfl
      _ ≤ T.TO := T.order_ge_rank_bound
  · rw [hd]; exact T.TO_11D2
end GlobalTheory.RunJoin.InhAll
