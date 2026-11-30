-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.histLaw_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:57.479394+00:00
-- url     : https://prove2.me/submissions/2ab4e00f-f16e-4fec-bbc2-f1c75d516f3d

import Mathlib
import Theorems.hex_fa.hex_b6.Thm_FoundationsRL_PosteriorSampling_roundJoint_fst

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

theorem solution {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    histLaw μ π (t + 1) = (histLaw μ π t ⊗ₘ roundLaw μ sel π t).map
      (fun x => appendRound x.1 (x.2.1, x.2.2.1)) := by
  have hd : histLaw μ π t ⊗ₘ roundLaw μ sel π t = roundJoint μ sel π t := by
    rw [← roundJoint_fst μ sel π t, roundLaw]
    exact Measure.disintegrate _ _
  rw [hd, roundJoint, Measure.map_map, histLaw]
  · congr 1
    funext p
    simp only [Function.comp_apply, appendRound]
    exact (Fin.snoc_init_self p.2).symm
  · exact measurable_appendRound.comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  · refine (measurable_pi_lambda _ fun s => (measurable_pi_apply _).comp measurable_snd).prodMk ?_
    have hl : Measurable fun p : BanditModel A × BanditHistory A (t + 1) => p.2 (Fin.last t) :=
      (measurable_pi_apply _).comp measurable_snd
    exact (measurable_fst.comp hl).prodMk ((measurable_snd.comp hl).prodMk
      ((sel.measurable.comp measurable_fst).prodMk (measurable_meanVec.comp measurable_fst)))
