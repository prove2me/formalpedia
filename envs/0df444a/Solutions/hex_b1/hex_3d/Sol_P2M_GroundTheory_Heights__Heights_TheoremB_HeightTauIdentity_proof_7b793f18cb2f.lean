-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_HeightTauIdentity_proof_7b793f18cb2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:50.048298+00:00
-- url     : https://prove2.me/submissions/19fbcab4-470f-4e34-9074-dc498a305d85

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_53.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_TendstoSumPrimesInRestP
import Theorems.hex_f7.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_tendsto_sum_primesIn_restP_9a7bbfac5dff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace HeightTauIdentity
theorem _root_.solution (h82 : HeightSumIdentity.Statement) (hsum : RestSummable.Statement) :
    HeightTauIdentity.Statement := by
  intro d S hin B0 A0 b0 hA hb F Q hQ
  obtain ⟨B1, hB1⟩ := h82 d S hin B0
  obtain ⟨C, hC⟩ := hB1 F Q hQ
  have hrest := tendsto_sum_primesIn_restP S B0 Q (hsum d S B0 F Q hQ.2.2)
  set L : ℕ → ℝ := fun B => S.vol * (S.hh F - aB S B0 B * (shSum d F : ℝ) -
      bB S B0 B * (totSum d F : ℝ)) + ∑ p ∈ primesIn S B0 B, rest₂ d S.vol p (S.frob p) Q with hLdef
  have hL : Tendsto L atTop (𝓝 (S.vol * (S.hh F - A0 * (shSum d F : ℝ) - b0 * (totSum d F : ℝ)) +
      restTot S B0 Q)) :=
    ((((tendsto_const_nhds (x := S.hh F)).sub (hA.mul_const _)).sub
      (hb.mul_const _)).const_mul S.vol).add hrest
  have hlog : Tendsto (fun B : ℕ => C * Real.log B / B) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).const_mul C
    simpa [Function.comp_def, mul_div_assoc] using h
  have hdiff : Tendsto (fun B => S.PP B0 F - L B) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlog
    filter_upwards [eventually_gt_atTop B0, eventually_ge_atTop B1] with B hB0 hB1'
    rw [Real.norm_eq_abs]
    exact hC B hB0 hB1'
  have hsum' := hL.add hdiff
  rw [add_zero] at hsum'
  have hconst : Tendsto (fun _ : ℕ => S.PP B0 F) atTop
      (𝓝 (S.vol * (S.hh F - A0 * (shSum d F : ℝ) - b0 * (totSum d F : ℝ)) + restTot S B0 Q)) :=
    hsum'.congr (fun B => by ring)
  exact tendsto_nhds_unique tendsto_const_nhds hconst
end HeightTauIdentity
end GroundTheory.Heights₂.Heights.TheoremB
