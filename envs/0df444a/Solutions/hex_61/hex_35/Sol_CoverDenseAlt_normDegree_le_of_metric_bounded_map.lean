-- Prove2me | solution 1 for CoverDenseAlt.normDegree_le_of_metric_bounded_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:36:37.311247+00:00
-- url     : https://prove2.me/submissions/2aecec1d-2a22-4a66-8790-372d8ae0666a

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Definitions.hex_ad.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PNormComparison
import Definitions.hex_e5.hex_fd.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeLeOfMetricBoundedMap
import Theorems.hex_bc.hex_34.Thm_CoverDenseAlt_normDeg_map
import Theorems.hex_46.hex_fa.Thm_CoverDenseAlt_rank_map
import Theorems.hex_b5.hex_25.Thm_CoverDenseAlt_rank_pos
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
namespace CoverDenseAlt
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (E E' : HermitianBundle.{0} K) (φ : E.carrier →ₗ[𝓞 K] E'.carrier) (c : ℝ), Function.Injective φ → 0 < c → (∀ (σ : K →+* ℂ) (x : Fibre σ E.carrier), sqAt E' σ (φ.lTensor (ComplexAt σ) x) ≤ c * sqAt E σ x) → (∀ F : Submodule (𝓞 K) E.carrier, E.normDegree F ≤ E'.normDegree (F.map φ) + E.rank F / 2 * Real.log c) ∧ E.slopeMax ≤ E'.slopeMax + ((Real.log c / 2 : ℝ) : EReal) := by
  intro K _ _ E E' φ c hφ hc h
  refine ⟨normDeg_map E E' φ c hφ hc h, iSup₂_le fun F hF => ?_⟩
  have hne : F.map φ ≠ ⊥ := by
    intro h0
    have := rank_map E E' φ hφ F
    rw [h0] at this
    have h1 := rank_pos E hF
    rw [← this] at h1
    simp [HermitianBundle.rank] at h1
  have hle : ((E'.slope (F.map φ) : ℝ) : EReal) ≤ E'.slopeMax := le_iSup₂_of_le (F.map φ) hne le_rfl
  refine le_trans ?_ (add_le_add_left hle _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hr : (0 : ℝ) < E.rank F := by exact_mod_cast rank_pos E hF
  have hd := normDeg_map E E' φ c hφ hc h F
  unfold HermitianBundle.slope
  rw [rank_map E E' φ hφ, div_add' _ _ _ hr.ne']
  refine div_le_div_of_nonneg_right ?_ hr.le
  linarith
end CoverDenseAlt
