-- Prove2me | solution 1 for DbarRegularity.sobolevNorm_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:52:23.562908+00:00
-- url     : https://prove2.me/submissions/94fdd7e2-6f08-465a-b230-2a7f065d17be

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas



namespace DbarRegularity

open MeasureTheory
open scoped ENNReal

theorem sobolevNorm_zero_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (p : ℝ≥0∞) (U : Set ℂ) : sobolevNorm k p U (fun _ : ℂ => (0 : E)) = 0 := by
  unfold sobolevNorm
  refine Finset.sum_eq_zero fun i _ => ?_
  refine le_antisymm ?_ bot_le
  calc eLpNorm (iteratedFDeriv ℝ i (fun _ : ℂ => (0 : E))) p (volume.restrict U)
      ≤ eLpNorm (fun _ : ℂ => (0 : ℝ)) p (volume.restrict U) :=
        eLpNorm_mono fun z => by rw [iteratedFDeriv_zero_fun]; simp
    _ = 0 := eLpNorm_zero'

end DbarRegularity

open DbarRegularity

open MeasureTheory
open scoped ENNReal

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (p : ℝ≥0∞)
    (U : Set ℂ) : sobolevNorm k p U (fun _ : ℂ => (0 : E)) = 0 :=
  DbarRegularity.sobolevNorm_zero_aux k p U
