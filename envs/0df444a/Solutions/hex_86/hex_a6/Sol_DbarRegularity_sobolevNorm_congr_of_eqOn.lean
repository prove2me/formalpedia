-- Prove2me | solution 1 for DbarRegularity.sobolevNorm_congr_of_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T23:32:23.195479+00:00
-- url     : https://prove2.me/submissions/ecb829ae-04e9-4cfb-ba1a-e43d1230e303

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib



namespace DbarRegularity

open MeasureTheory Filter Topology
open scoped ENNReal

theorem sobolevNorm_congr_of_eqOn_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E) (hfg : Set.EqOn f g U) :
    sobolevNorm k p U f = sobolevNorm k p U g := by
  unfold sobolevNorm
  refine Finset.sum_congr rfl fun j _ => ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  have h : f =ᶠ[𝓝 z] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hfg
  exact (h.iteratedFDeriv ℝ j).eq_of_nhds

end DbarRegularity

open DbarRegularity

open MeasureTheory
open scoped ENNReal

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) (hU : IsOpen U) (f g : ℂ → E) (hfg : Set.EqOn f g U) :
    sobolevNorm k p U f = sobolevNorm k p U g :=
  sobolevNorm_congr_of_eqOn_aux k p U hU f g hfg
