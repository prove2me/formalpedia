-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.forward_population_decoder_on_right_continuous_paths
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:47:04.347462+00:00
-- url     : https://prove2.me/submissions/08e06c17-f780-420b-9273-27c71dcece3a

import Theorems.hex_14.hex_de.Thm_Kyprianou_Ch10_LampertiRepair_generic_forward_lamperti_measurable
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution (t : Time) :
    let S := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
    let X (s : Time) (p : ℝ × (S × Mass)) := p.1 - p.2.1.val s
    let kill (p : ℝ × (S × Mass)) := p.2.2
    Measurable (fun p =>
      let θ := Clock.inverse (Clock.reciprocal X p) (t : Mass)
      let τ := Levy.firstStrictNegative X p
      if kill p ≠ ⊤ ∧ kill p ≤ θ then (⊤ : Mass)
      else if τ ≠ ⊤ ∧ τ ≤ θ then 0
      else if θ = ⊤ then ⊤
      else ENNReal.ofReal (X θ.toNNReal p)) := by
  let S := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
  let X (s : Time) (p : ℝ × (S × Mass)) := p.1 - p.2.1.val s
  let kill (p : ℝ × (S × Mass)) := p.2.2
  have he (s : Time) : Measurable (fun g : S => g.val s) :=
    (measurable_pi_apply s).comp measurable_subtype_coe
  have hX (s : Time) : Measurable (X s) :=
    measurable_fst.sub ((he s).comp (measurable_fst.comp measurable_snd))
  have hR (p : ℝ × (S × Mass)) (r : Time) :
      ContinuousWithinAt (fun s => X s p) (Ici r) r :=
    tendsto_const_nhds.sub (p.2.1.property r)
  have hk : Measurable kill := measurable_snd.comp measurable_snd
  exact Kyprianou.Ch10.LampertiRepair.generic_forward_lamperti_measurable X hX hR kill hk t
