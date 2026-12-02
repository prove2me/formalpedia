-- Prove2me | solution 1 for InfoRelaxTS.Gap.theorem_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:29:01.474849+00:00
-- url     : https://prove2.me/submissions/c2abb062-a31c-4005-b93f-edac14e260d3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_4b.hex_e1.Thm_InfoRelaxTS_Gap_ts_bound_60
import Theorems.hex_82.hex_93.Thm_InfoRelaxTS_Gap_fh_bound_61
import Theorems.hex_02.hex_9d.Thm_InfoRelaxTS_Gap_vz_bound_62

open MeasureTheory ProbabilityTheory InfoRelaxTS.Gap

theorem solution {K : ℕ} [NeZero K] (M : NEFModel K) (L ν : ℝ) (ξ : Fin K → ℝ) (T : ℕ)
    (sel : (Fin K → ℝ) → Fin K) (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ))
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hprior : ∀ a, IsProperPrior M a (ξ a, ν))
    (hint : ∀ a, Integrable (fun r : ℝ => r) (predLaw M a (ξ a, ν)))
    (hsel : IsArgmaxSel sel) (hsel_meas : Measurable sel)
    (hasel : IsOptAllocSel asel) (hasel_meas : ∀ T', Measurable (asel T'))
    (hT : 2 ≤ T) :
    WTS M T (fun a => (ξ a, ν)) - V M (tsPol M sel) T (fun a => (ξ a, ν)) ≤
        2 * Real.sqrt L * (1 / Real.sqrt ν + Real.sqrt (2 * Real.log T) *
          ((K : ℝ) / Real.sqrt ν + 2 * Real.sqrt ((K : ℝ) * T))) ∧
      WFH M T (fun a => (ξ a, ν)) - V M (fhPol M sel) T (fun a => (ξ a, ν)) ≤
        2 * Real.sqrt L * (1 / Real.sqrt ν + Real.sqrt (2 * Real.log T) *
          ((K : ℝ) / Real.sqrt ν + 2 * Real.sqrt ((K : ℝ) * T)
            - (1 / 3) * Real.sqrt ((T : ℝ) / K))) ∧
      WVZ M T (fun a => (ξ a, ν)) - V M (vzPol M asel sel) T (fun a => (ξ a, ν)) ≤
        Real.sqrt L * (1 / Real.sqrt ν + Real.sqrt (2 * Real.log T) *
          ((K : ℝ) / Real.sqrt ν + 2 * Real.sqrt ((K : ℝ) * T)
            - (1 / 3) * Real.sqrt ((T : ℝ) / K))) :=
  ⟨ts_bound_60 M L ν ξ T sel hnorm hsmooth hprior hsel hsel_meas hT,
   fh_bound_61 M L ν ξ T sel hnorm hsmooth hprior hsel hsel_meas hT,
   vz_bound_62 M L ν ξ T sel asel hnorm hsmooth hprior hsel hsel_meas hasel hasel_meas hT⟩
