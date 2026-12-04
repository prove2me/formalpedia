-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.J.nset_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:38:09.150676+00:00
-- url     : https://prove2.me/submissions/d79f2c59-abc8-4a4b-be7d-72b905fdf091

import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_4a.hex_11.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_HasCharPath

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace CompanionTheory.RgExh.Dec.J
theorem _root_.solution (ε : Fin n → Bool) {V : Type} [AddCommGroup V] [Module ℂ V] {ι κ : Type}
    (c : ι → V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) (d : κ → V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ))
    (h1 : ∀ i, ∃ k, c i = d k) (h2 : ∀ k, ∃ i, d k = c i) (A : Matrix (Fin n) (Fin n) ℂ)
    (μ : MeasureTheory.Measure (ReciprocityTheory.ChartRestriction.DS.S7.UJ ε)) (s : ℝ) : NSet ε c A μ s = NSet ε d A μ s := by
  ext u
  constructor
  · intro hu k
    obtain ⟨i, hi⟩ := h2 k
    rw [hi]; exact hu i
  · intro hu i
    obtain ⟨k, hk⟩ := h1 i
    rw [hk]; exact hu k
end CompanionTheory.RgExh.Dec.J
