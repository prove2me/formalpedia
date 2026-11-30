-- Prove2me | solution 1 for GlobalTheory.StripGrowth.int_coord_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:48:36.860186+00:00
-- url     : https://prove2.me/submissions/3cf158df-c2eb-41ca-a781-c6d7fe2b5e43

import Mathlib
import Definitions.hex_a3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCoordsOfLinearIndependentStatement
import Definitions.hex_fb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyGrowthSpreadOfIntegralMonodromyStatement
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialGrowthOfPeriodicIntegralSpans
import Theorems.hex_02.hex_7d.Thm_P2M_GlobalTheory_T_continuousOn_coords_of_linearIndependent__e8ae21390d02


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.StripGrowth
namespace GlobalTheory.StripGrowth
theorem _root_.solution (g m : ℕ) (U : Set ℂ) (hU : IsPreconnected U) (μ ν : ℂ → Fin m → Fin g → ℂ)
    (hμ : ContinuousOn μ U) (hν : ContinuousOn ν U) (hli : ∀ s ∈ U, LinearIndependent ℝ (μ s))
    (hn : ∀ s ∈ U, ∀ j, ∃ n : Fin m → ℤ, ν s j = ∑ i, n i • μ s i) :
    ∃ P : Fin m → Fin m → ℤ, ∀ s ∈ U, ∀ j, ν s j = ∑ i, P j i • μ s i := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨0, by simp⟩
  choose! n hnE using hn
  have key : ∀ j, ∀ s ∈ U, n s j = n s₀ j := by
    intro j
    have hcont : ContinuousOn (fun s i => ((n s j i : ℤ) : ℝ)) U := by
      refine GlobalTheory.T.continuousOn_coords_of_linearIndependent' g m U μ (fun s => ν s j) (fun s i => (n s j i : ℝ)) hμ ?_ hli ?_
      · exact (continuous_apply j).comp_continuousOn hν
      · intro s hs
        rw [hnE s hs j]
        simp [Int.cast_smul_eq_zsmul]
    have hcz : ContinuousOn (fun s => n s j) U := by
      rw [continuousOn_pi] at hcont ⊢
      intro i
      exact (Int.isUniformEmbedding_coe_real.isEmbedding.continuousOn_iff).2 (hcont i)
    intro s hs
    exact hU.constant hcz hs hs₀
  exact ⟨n s₀, fun s hs j => by rw [hnE s hs j, key j s hs]⟩
end GlobalTheory.StripGrowth
