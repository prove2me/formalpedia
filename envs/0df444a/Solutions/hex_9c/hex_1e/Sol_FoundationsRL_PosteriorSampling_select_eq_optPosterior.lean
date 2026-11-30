-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.select_eq_optPosterior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:34.431743+00:00
-- url     : https://prove2.me/submissions/5f76b225-468c-443b-98cd-84437b47b2f7

import Mathlib
import Definitions.hex_86.hex_88.Def_FoundationsRL_PosteriorSampling_IsPosteriorSampling
import Definitions.hex_90.hex_64.Def_FoundationsRL_PosteriorSampling_posterior

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

namespace PSB

/-- The (history, (π⋆, f⋆)) law disintegrates against the history law and the posterior. -/
lemma postJoint_eq {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
    (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    (jointLaw μ π t).map (fun p => (p.2, (sel.toFun p.1, (fun a => meanReward p.1 a : Fin A → ℝ))))
      = histLaw μ π t ⊗ₘ posterior μ sel π t := by
  have hm : Measurable (fun p : BanditModel A × BanditHistory A t =>
      (p.2, (sel.toFun p.1, (fun a => meanReward p.1 a : Fin A → ℝ)))) :=
    measurable_snd.prodMk ((sel.measurable.comp measurable_fst).prodMk
      (measurable_meanVec.comp measurable_fst))
  have hfst : ((jointLaw μ π t).map (fun p => (p.2, (sel.toFun p.1,
      (fun a => meanReward p.1 a : Fin A → ℝ))))).fst = histLaw μ π t := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]; rfl
  set ρ := (jointLaw μ π t).map (fun p => (p.2, (sel.toFun p.1,
      (fun a => meanReward p.1 a : Fin A → ℝ)))) with hρ
  have hd : ρ.fst ⊗ₘ ρ.condKernel = ρ := Measure.disintegrate ρ ρ.condKernel
  rw [← hd]
  rw [hfst]; rfl

end PSB

open PSB in
theorem solution {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (T : ℕ)
    (hπ : IsPosteriorSampling μ sel π T) (t : ℕ) (ht : t < T) :
    ∀ᵐ h ∂histLaw μ π t, π.select t h = optPosterior μ sel π t h := by
  have h1 := hπ t ht
  have h2 : (jointLaw μ π t).map (fun p => (p.2, sel.toFun p.1)) =
      histLaw μ π t ⊗ₘ (posterior μ sel π t).map Prod.fst := by
    rw [Measure.compProd_map measurable_fst, ← postJoint_eq, Measure.map_map
      (measurable_id.prodMap measurable_fst)]
    · rfl
    · exact measurable_snd.prodMk ((sel.measurable.comp measurable_fst).prodMk
        (measurable_meanVec.comp measurable_fst))
  rw [h1] at h2
  filter_upwards [Kernel.ae_eq_of_compProd_eq h2] with h hh
  rw [hh, Kernel.map_apply _ measurable_fst]; rfl
