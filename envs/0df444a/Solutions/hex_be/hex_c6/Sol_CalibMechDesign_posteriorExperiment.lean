-- Prove2me | solution 1 for CalibMechDesign.posteriorExperiment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:00:16.201417+00:00
-- url     : https://prove2.me/submissions/48774e2a-6608-4355-9b56-306b73cc36be

import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

open MeasureTheory
open CalibMechDesign
open scoped ENNReal

theorem solution {Ω X : Type*} [Fintype Ω] [MeasurableSpace X]
    (p : Ω → ℝ) (π : Ω → unitInterval → X) (T : X → Belief Ω)
    (hπ : ∀ ω, Measurable (π ω)) (hT : IsPosteriorMap p π T) :
    let β := fun ω => (volume : Measure unitInterval).map (T ∘ π ω)
    IsExperiment β ∧ beliefDist p β = (signalDist p π).map T ∧ BayesPlausible p β := by
  dsimp only
  have hm (ω) := hT.1.comp (hπ ω)
  have hdist : beliefDist p (fun ω => (volume : Measure unitInterval).map (T ∘ π ω)) =
      (signalDist p π).map T := by
    ext D hD
    simp [beliefDist, signalDist, Measure.map_apply hT.1 hD, Measure.finsetSum_apply,
      hT.1 hD, Measure.map_apply (hm _) hD, Measure.map_apply (hπ _) (hT.1 hD),
      Set.preimage_comp]
  refine ⟨fun ω => Measure.isProbabilityMeasure_map (hm ω).aemeasurable, hdist, ?_⟩
  intro ω D hD
  rw [hdist, Measure.map_apply (hm ω) hD, setLIntegral_map hD _ hT.1]
  · exact hT.2 ω _ (hT.1 hD)
  · exact ENNReal.measurable_ofReal.comp ((measurable_pi_apply ω).comp measurable_subtype_coe)
