-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_combo_tendsto_4dd06e261bd7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:08:06.86938+00:00
-- url     : https://prove2.me/submissions/bcae44fe-2550-40f0-bd61-61175c1b345c

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_ce.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PLimitsExist
import Theorems.hex_24.hex_be.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_cad7ae45b4aa
import Theorems.hex_c9.hex_80.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Comb_IsAlt_add_0410d0a13fef
import Theorems.hex_6e.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Comb_IsAlt_sub_e9512e82a813
import Theorems.hex_34.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
import Theorems.hex_37.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (h82 : HeightSumIdentity.Statement) (hsum : RestSummable.Statement)
    {d : IndexData} (S : EndSystem d) (hin : HeightIdentityInputs S) (B0 : ℕ)
    (F : XPoly d) (Q : ℕ → Fin d.f → XPoly d) (hQ : IsHomDecomp d F Q) :
    ∃ L : ℝ, Tendsto (fun B : ℕ => aB S B0 B * (shSum d F : ℝ) + bB S B0 B * (totSum d F : ℝ))
      atTop (𝓝 L) := by
  obtain ⟨B1, hB1⟩ := h82 d S hin B0
  obtain ⟨C, hC⟩ := hB1 F Q hQ
  have hR : Tendsto (fun B : ℕ => ∑ p ∈ primesIn S B0 B, rest₂ d S.vol p (S.frob p) Q) atTop
      (𝓝 (restTot S B0 Q)) :=
    tendsto_sum_primesIn S B0 _ (summable_abs_iff.mp (hsum d S B0 F Q hQ.2.2))
  have hlog : Tendsto (fun B : ℕ => C * Real.log B / B) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at h
    refine h.congr (fun B => ?_)
    simp [mul_div_assoc]
  have hE : Tendsto (fun B : ℕ => S.PP B0 F - (S.vol * (S.hh F - aB S B0 B * (shSum d F : ℝ) -
      bB S B0 B * (totSum d F : ℝ)) + ∑ p ∈ primesIn S B0 B, rest₂ d S.vol p (S.frob p) Q))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlog
    filter_upwards [eventually_ge_atTop (max (B0 + 1) B1)] with B hB
    rw [Real.norm_eq_abs]
    exact hC B (lt_of_lt_of_le (Nat.lt_succ_self B0) (le_trans (le_max_left _ _) hB))
      (le_trans (le_max_right _ _) hB)
  refine ⟨(0 - S.PP B0 F + S.vol * S.hh F + restTot S B0 Q) / S.vol, ?_⟩
  have hc1 : Tendsto (fun _ : ℕ => S.PP B0 F) atTop (𝓝 (S.PP B0 F)) := tendsto_const_nhds
  have hc2 : Tendsto (fun _ : ℕ => S.vol * S.hh F) atTop (𝓝 (S.vol * S.hh F)) :=
    tendsto_const_nhds
  refine ((((hE.sub hc1).add hc2).add hR).div_const S.vol).congr (fun B => ?_)
  rw [div_eq_iff S.vol_pos.ne']
  ring
end GroundTheory.Heights₂.Heights.TheoremB
