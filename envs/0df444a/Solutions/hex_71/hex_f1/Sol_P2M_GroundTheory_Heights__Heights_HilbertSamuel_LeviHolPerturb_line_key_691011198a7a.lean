-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_line_key_691011198a7a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:19:59.760139+00:00
-- url     : https://prove2.me/submissions/735bb899-d97b-491d-b380-b84a515ef8a7

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_a0.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviHolPerturb
import Theorems.hex_1e.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_hasDerivAt_of_contDiffAt_two_6f97a5c90702
import Theorems.hex_62.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_deriv_deriv_mul_f6649563c540

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
theorem _root_.solution {X : ℝ → ℝ} {A Φ : ℝ → ℂ} (hX : ContDiffAt ℝ 2 X 0) (hA : ContDiffAt ℝ 2 A 0)
    (hΦ : ContDiffAt ℝ 2 Φ 0) (h0 : Φ 0 = 0) (h1 : deriv Φ 0 = 0) :
    deriv (fun t => X t * (‖A t + Φ t‖ ^ 2 - ‖A t‖ ^ 2)) 0 = 0 ∧
      deriv (deriv fun t => X t * (‖A t + Φ t‖ ^ 2 - ‖A t‖ ^ 2)) 0 =
        2 * X 0 * inner ℝ (A 0) (deriv (deriv Φ) 0) := by
  have hg : (fun t => X t * (‖A t + Φ t‖ ^ 2 - ‖A t‖ ^ 2)) =
      fun t => X t * (2 * inner ℝ (A t) (Φ t) + inner ℝ (Φ t) (Φ t)) := by
    funext t
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq]
    ring
  rw [hg]
  obtain ⟨hX1, hX2⟩ := hasDerivAt_of_contDiffAt_two hX
  obtain ⟨hA1, hA2⟩ := hasDerivAt_of_contDiffAt_two hA
  obtain ⟨hΦ1, hΦ2⟩ := hasDerivAt_of_contDiffAt_two hΦ
  have hN2 : ContDiffAt ℝ 2 (fun t => 2 * inner ℝ (A t) (Φ t) + inner ℝ (Φ t) (Φ t)) 0 :=
    (contDiffAt_const.mul (hA.inner ℝ hΦ)).add (hΦ.inner ℝ hΦ)
  have hN0 : (2 * inner ℝ (A 0) (Φ 0) + inner ℝ (Φ 0) (Φ 0) : ℝ) = 0 := by simp [h0]
  have hNd : HasDerivAt (fun t => 2 * inner ℝ (A t) (Φ t) + inner ℝ (Φ t) (Φ t)) 0 0 := by
    have h := ((hA1.self_of_nhds.inner ℝ hΦ1.self_of_nhds).const_mul 2).add
      (hΦ1.self_of_nhds.inner ℝ hΦ1.self_of_nhds)
    exact h.congr_deriv (by simp [h0, h1])
  have hev : deriv (fun t => 2 * inner ℝ (A t) (Φ t) + inner ℝ (Φ t) (Φ t)) =ᶠ[𝓝 0]
      fun t => 2 * (inner ℝ (A t) (deriv Φ t) + inner ℝ (deriv A t) (Φ t)) +
        (inner ℝ (Φ t) (deriv Φ t) + inner ℝ (deriv Φ t) (Φ t)) := by
    filter_upwards [hA1, hΦ1] with t ha hp
    exact (((ha.inner ℝ hp).const_mul 2).add (hp.inner ℝ hp)).deriv
  have hNdd : deriv (deriv fun t => 2 * inner ℝ (A t) (Φ t) + inner ℝ (Φ t) (Φ t)) 0 =
      2 * inner ℝ (A 0) (deriv (deriv Φ) 0) := by
    rw [hev.deriv_eq]
    have h := ((((hA1.self_of_nhds.inner ℝ hΦ2).add (hA2.inner ℝ hΦ1.self_of_nhds)).const_mul 2).add
      ((hΦ1.self_of_nhds.inner ℝ hΦ2).add (hΦ2.inner ℝ hΦ1.self_of_nhds)))
    refine h.deriv.trans ?_
    simp [h0, h1]
  have key := deriv_deriv_mul hX hN2
  beta_reduce at key
  refine ⟨?_, ?_⟩
  · refine (hX1.self_of_nhds.mul hNd).deriv.trans ?_
    simp [h0]
  · rw [key, hNdd, hN0, hNd.deriv]
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
