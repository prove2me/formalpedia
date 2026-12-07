-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.forward_decoder_gives_actual_transition
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:48:00.991582+00:00
-- url     : https://prove2.me/submissions/3f1835be-b205-47db-b58b-dbf9e31cd75c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (kill : Ω → Mass) (hk : Measurable kill)
    (x : ℝ) (t : Time) :
    let S := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
    let Z (w : Ω) : S := ⟨fun r => X.path 0 w - X.path r w,
      fun r => tendsto_const_nhds.sub (hX.1 w r)⟩
    let V (s : Time) (p : ℝ × (S × Mass)) := p.1 - p.2.1.val s
    let D (p : ℝ × (S × Mass)) : Mass :=
      let θ := Clock.inverse (Clock.reciprocal V p) (t : Mass)
      let τ := Levy.firstStrictNegative V p
      if p.2.2 ≠ ⊤ ∧ p.2.2 ≤ θ then ⊤
      else if τ ≠ ⊤ ∧ τ ≤ θ then 0
      else if θ = ⊤ then ⊤
      else ENNReal.ofReal (V θ.toNNReal p)
    ∀ Q : Measure (S × Mass), SFinite Q →
      Measurable D →
      (X.law x).map (fun w => (Z w,kill w)) = Q →
      (X.law x).map (fun w => lampertiForward X kill w t) =
        Q.map (fun v => D (x,v)) ∧
      ∀ B : Set Mass, MeasurableSet B → Measurable (fun y : ℝ => Q.map (fun v => D (y,v)) B) := by
  dsimp only
  intro Q hQ hD hLaw
  letI : SFinite Q := hQ
  let S := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
  let Z (w : Ω) : S := ⟨fun r => X.path 0 w - X.path r w,
    fun r => tendsto_const_nhds.sub (hX.1 w r)⟩
  let V (s : Time) (p : ℝ × (S × Mass)) := p.1 - p.2.1.val s
  let D (p : ℝ × (S × Mass)) : Mass :=
    let θ := Clock.inverse (Clock.reciprocal V p) (t : Mass)
    let τ := Levy.firstStrictNegative V p
    if p.2.2 ≠ ⊤ ∧ p.2.2 ≤ θ then ⊤
    else if τ ≠ ⊤ ∧ τ ≤ θ then 0
    else if θ = ⊤ then ⊤
    else ENNReal.ofReal (V θ.toNNReal p)
  change Measurable D at hD
  change (X.law x).map (fun w => (Z w,kill w)) = Q at hLaw
  let G := fun w => (Z w,kill w)
  have hz : Measurable Z := Measurable.subtype_mk <|
    measurable_pi_lambda _ (fun r => (X.coordinate_measurable 0).sub (X.coordinate_measurable r))
  have hg : Measurable G := hz.prodMk hk
  letI : IsProbabilityMeasure (X.law x) := X.probability x
  have hStart : ∀ᵐ w ∂X.law x, X.path 0 w = x :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (X.coordinate_measurable 0) measurable_const)).2 (X.initial x)
  refine ⟨?_,?_⟩
  · have hComp : (fun w => lampertiForward X kill w t) =ᵐ[X.law x] fun w => D (x,G w) := by
      filter_upwards [hStart] with w hw
      have hh (r : Time) : V r (x,G w) = X.path r w := by simp [V,G,Z,hw]
      have hClock : Clock.reciprocal V (x,G w) = Clock.reciprocal X.path w := by
        funext r
        simp only [Clock.reciprocal,hh]
      have hCut : Levy.firstStrictNegative V (x,G w) = Levy.firstStrictNegative X.path w := by
        simp only [Levy.firstStrictNegative,hh]
      simp only [lampertiForward,D,hClock,hCut,hh,G]
    rw [Measure.map_congr hComp, ← hLaw]
    exact (Measure.map_map (hD.comp (measurable_const.prodMk measurable_id)) hg).symm
  · intro B hB
    have hMeas := measurable_measure_prodMk_left (ν := Q) (hD hB)
    change Measurable (fun y : ℝ => Q ((Prod.mk y) ⁻¹' (D ⁻¹' B))) at hMeas
    convert hMeas using 1
    funext y
    change Q.map (fun v => D (y,v)) B = Q ((Prod.mk y) ⁻¹' (D ⁻¹' B))
    have hDy : Measurable (fun v => D (y,v)) := hD.comp (measurable_const.prodMk measurable_id)
    exact Measure.map_apply hDy hB
