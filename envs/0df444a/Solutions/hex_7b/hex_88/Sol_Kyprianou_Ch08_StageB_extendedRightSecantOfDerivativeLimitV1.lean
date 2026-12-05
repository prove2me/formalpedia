-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.extendedRightSecantOfDerivativeLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:47:04.398366+00:00
-- url     : https://prove2.me/submissions/00f772a8-eafb-483d-9609-47aced10f2cd

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.EReal.Lemmas

open Filter Set Topology

/-- An extended limit of interior derivatives is the same limit for endpoint secants. -/
theorem solution (f : ℝ → ℝ) (L : EReal)
    (hc : ContinuousOn f (Ici 0))
    (hd : DifferentiableOn ℝ f (Ioi 0))
    (hL : Tendsto (fun y : ℝ => ((deriv f y : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (fun x : ℝ => (((f x - f 0) / x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  classical
  have hM (x : ℝ) (hx : 0 < x) :
      ∃ y ∈ Ioo 0 x, deriv f y = (f x - f 0) / x := by
    have hc' : ContinuousOn f (Icc 0 x) := hc.mono fun _ hy => hy.1
    have hd' : DifferentiableOn ℝ f (Ioo 0 x) := hd.mono fun _ hy => hy.1
    simpa using exists_deriv_eq_slope f hx hc' hd'
  let c (x : ℝ) := if hx : 0 < x then Classical.choose (hM x hx) else 0
  have hcM (x : ℝ) (hx : 0 < x) :
      c x ∈ Ioo 0 x ∧ deriv f (c x) = (f x - f 0) / x := by
    simpa [c, hx] using Classical.choose_spec (hM x hx)
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have h0 : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (hpos.mono fun x hx => (hcM x hx).1.1.le)
      (hpos.mono fun x hx => (hcM x hx).1.2.le) nhdsWithin_le_nhds
  have hc0 : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_inf.2 ⟨h0, tendsto_principal.2 (hpos.mono fun x hx => (hcM x hx).1.1)⟩
  exact (hL.comp hc0).congr' (hpos.mono fun x hx => by
    change ((deriv f (c x) : ℝ) : EReal) = _
    rw [(hcM x hx).2])
