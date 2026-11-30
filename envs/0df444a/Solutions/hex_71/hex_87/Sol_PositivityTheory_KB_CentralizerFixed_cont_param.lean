-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.cont_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:49:01.271802+00:00
-- url     : https://prove2.me/submissions/024011f0-ecee-4c6e-b785-344c7abd4b00

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {n : ℕ}
    {f : ℝ → (Fin n → ℝ) → E} {s : Set (Fin n → ℝ)} (hs : IsCompact s) (hsm : MeasurableSet s)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => f p.1 p.2) (Set.univ ×ˢ s)) :
    Continuous fun x => ∫ y in s, f x y := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).prod hs).bddAbove_image
    (hf.norm.mono (Set.prod_mono (Set.subset_univ _) le_rfl))
  have hsec : ∀ y ∈ s, Continuous fun x => f x y := fun y hy => by
    have h := hf.comp (s := Set.univ) (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ => (x, y)))
      (fun (x : ℝ) _ => ⟨trivial, hy⟩)
    exact continuousOn_univ.mp h
  apply continuousAt_of_dominated (bound := fun _ => M)
  · filter_upwards with x
    exact ContinuousOn.aestronglyMeasurable
      (hf.comp (s := s) (Continuous.continuousOn (by fun_prop : Continuous fun y : Fin n → ℝ => (x, y)))
        (fun (y : Fin n → ℝ) hy => ⟨trivial, hy⟩)) hsm
  · filter_upwards [Icc_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1)] with x hx
    rw [ae_restrict_iff' hsm]
    filter_upwards with y hy
    exact hM ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · exact integrableOn_const hs.measure_ne_top
  · rw [ae_restrict_iff' hsm]
    filter_upwards with y hy
    exact (hsec y hy).continuousAt
end PositivityTheory.KB.CentralizerFixed
