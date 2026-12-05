-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.exists_rightThresholds_deriv_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:14:08.411738+00:00
-- url     : https://prove2.me/submissions/86263a80-741d-49d5-b72f-6b3285240664

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Set
open scoped Topology

/-- Realise a right derivative as a limit of ordinary derivatives at nearby
interior points without any continuity assumption on the ordinary derivative.
The selected right thresholds need not be monotone. -/
theorem solution
    {f : ℝ → ℝ} {a d : ℝ}
    (hcont : ContinuousOn f (Ici a)) (hdiff : DifferentiableOn ℝ f (Ioi a))
    (hd : HasDerivWithinAt f d (Ici a) a) :
    ∃ u : ℕ → ℝ,
      (∀ n, a < u n ∧ u n < a + 1 / ((n : ℝ) + 1)) ∧
      Tendsto u atTop (𝓝 a) ∧ Tendsto (fun n => deriv f (u n)) atTop (𝓝 d) := by
  let b : ℕ → ℝ := fun n => a + 1 / ((n : ℝ) + 1)
  have hab (n : ℕ) : a < b n := lt_add_of_pos_right a (by positivity)
  have hm (n : ℕ) : ∃ c ∈ Ioo a (b n), deriv f c = slope f a (b n) :=
    exists_deriv_eq_slope' f (hab n)
      (hcont.mono fun _ hx => hx.1)
      (hdiff.mono fun _ hx => hx.1)
  choose u huI hu using hm
  have hb : Tendsto b atTop (𝓝 a) := by
    simpa [b] using ((tendsto_const_nhds (x := a)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hulim : Tendsto u atTop (𝓝 a) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => (huI n).1.le) (fun n => (huI n).2.le)
  have hb' : Tendsto b atTop (𝓝[Ici a \ {a}] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb, Eventually.of_forall fun n =>
      ⟨(hab n).le, (hab n).ne'⟩⟩
  refine ⟨u, huI, hulim, ?_⟩
  exact ((hasDerivWithinAt_iff_tendsto_slope.mp hd).comp hb').congr' <|
    Eventually.of_forall (fun n => (hu n).symm)
