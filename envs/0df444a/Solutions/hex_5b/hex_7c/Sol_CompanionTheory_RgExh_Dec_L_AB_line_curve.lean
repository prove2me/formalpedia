-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.AB.line_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:19:50.29648+00:00
-- url     : https://prove2.me/submissions/edc2f3f2-5340-4b2e-b366-8ee679580b79

import Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs
import Definitions.hex_50.hex_6c.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_LineCurve
import Theorems.hex_dc.hex_05.Thm_CompanionTheory_RgExh_Dec_L_AB_continuous_aT
import Theorems.hex_a3.hex_1b.Thm_UpperTheory_Reformulated_B_Qk16_isClosedEmbedding_toM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)} {m : ℕ}
    {A : Fin m → Matrix (Fin n) (Fin n) ℂ} {ν : ∀ j, Measure (PSub ε (A j))} {τ : Fin m → S7.UJ ε → ℝ}
    {r : Fin m → ℝ} {Z : Fin m → Finset ℂ} {M c₁ R₀ C : ℝ}
namespace CompanionTheory.RgExh.Dec.L.AB
theorem _root_.solution (H : Hyp ε S m A ν τ r Z M c₁ R₀ C) (j : Fin m) (x : PSub ε (A j)) :
    ∃ ℓ : ℝ → PSub ε (A j), Continuous (fun t => ((ℓ t : PSub ε (A j)) : S7.UJ ε)) ∧
      ∀ t, S7.toM ((ℓ t : PSub ε (A j)) : S7.UJ ε) = S7.toM (x : S7.UJ ε) * aT (A j) t ∧ τ j (ℓ t) = τ j x + t := by
  refine ⟨fun t => Classical.choose (H.lines j x t), ?_, fun t => Classical.choose_spec (H.lines j x t)⟩
  rw [(ReciprocityTheory.ChartRestriction.DS.S7.isClosedEmbedding_toM ε).isInducing.continuous_iff]
  have : (fun g : S7.UJ ε => S7.toM g) ∘ (fun t => ((Classical.choose (H.lines j x t) : PSub ε (A j)) : S7.UJ ε)) =
      fun t => S7.toM (x : S7.UJ ε) * aT (A j) t := by
    funext t
    exact (Classical.choose_spec (H.lines j x t)).1
  rw [this]
  exact continuous_const.matrix_mul (continuous_aT (A j))
end CompanionTheory.RgExh.Dec.L.AB
