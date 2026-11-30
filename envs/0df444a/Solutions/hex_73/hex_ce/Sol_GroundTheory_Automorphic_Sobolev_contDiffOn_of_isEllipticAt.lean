-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.contDiffOn_of_isEllipticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:09:16.07694+00:00
-- url     : https://prove2.me/submissions/f263af31-1290-4a0a-8562-eb70158d0ceb

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Theorems.hex_0c.hex_5f.Thm_GroundTheory_Automorphic_Sobolev_exists_contDiffOn_of_locally_memSobolev
import Theorems.hex_9a.hex_ff.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_regularity_le
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_1f.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_bump_eq_one
import Theorems.hex_cd.hex_fb.Thm_GroundTheory_Automorphic_Sobolev_tsupport_bump


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {m : ℕ} (hm : 1 ≤ m)
    {Ω : Set E} (hΩ : IsOpen Ω) (hT : ∀ x ∈ Ω, IsEllipticAt T m x) {u : 𝓢'(E, ℂ)} {s₀ : ℝ}
    (hu : MemSobolev s₀ 2 u) {F : 𝓢'(E, ℂ)} (hF : ∀ t, MemSobolev t 2 F)
    (hTF : Distribution.IsVanishingOn (T u - F) Ω) :
    ∃ g : E → ℂ, ContDiffOn ℝ ∞ g Ω ∧ ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → tsupport φ ⊆ Ω →
      u φ = ∫ x, φ x • g x := by
  refine exists_contDiffOn_of_locally_memSobolev hΩ fun x hx ↦ ?_
  obtain ⟨δ, hδ, hreg⟩ := (hT x hx).regularity_le hm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  set δ' := min δ ε
  have hδ' : 0 < δ' := lt_min hδ hε
  have hr : 0 < δ' / 4 := by positivity
  refine ⟨bump x hr, ?_, fun t ↦ hreg δ' ⟨hδ', min_le_left _ _⟩ u s₀ hu F hF
    (hTF.mono ((Metric.ball_subset_ball (min_le_right _ _)).trans hball)) _ ?_ t⟩
  · filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact bump_eq_one x hr (Metric.ball_subset_closedBall hy)
  · refine (tsupport_bump x hr).trans fun y hy ↦ ?_
    rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]; linarith
end GroundTheory.Automorphic.Sobolev
