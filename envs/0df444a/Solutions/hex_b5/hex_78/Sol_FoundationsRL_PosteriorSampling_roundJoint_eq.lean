-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.roundJoint_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:56.246193+00:00
-- url     : https://prove2.me/submissions/3804d7eb-279f-436c-b05c-f12aade4a556

import Mathlib
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

theorem solution {A : ℕ} (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    roundJoint μ sel π t = (jointLaw μ π t ⊗ₘ stepKernel (π.select t)).map
      (fun x => (x.1.2, (x.2.1, x.2.2, sel.toFun x.1.1, (fun a => meanReward x.1.1 a : Fin A → ℝ)))) := by
  rw [roundJoint, jointLaw, extendLaw, Measure.map_map]
  · congr 1
    funext x
    simp [appendRound, Fin.snoc_castSucc, Fin.snoc_last]
  · refine (measurable_pi_lambda _ fun s => (measurable_pi_apply _).comp measurable_snd).prodMk ?_
    have hl : Measurable fun p : BanditModel A × BanditHistory A (t + 1) => p.2 (Fin.last t) :=
      (measurable_pi_apply _).comp measurable_snd
    exact (measurable_fst.comp hl).prodMk ((measurable_snd.comp hl).prodMk
      ((sel.measurable.comp measurable_fst).prodMk (measurable_meanVec.comp measurable_fst)))
  · exact (measurable_fst.comp measurable_fst).prodMk
      (measurable_appendRound.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
