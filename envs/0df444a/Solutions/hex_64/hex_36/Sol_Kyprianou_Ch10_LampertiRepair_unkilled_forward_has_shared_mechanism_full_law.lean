-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.unkilled_forward_has_shared_mechanism_full_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:18:19.927206+00:00
-- url     : https://prove2.me/submissions/54724817-71ea-4957-80c4-27aa283462e4

import Theorems.hex_41.hex_97.Thm_Kyprianou_Ch10_LampertiRepair_shared_cumulant_mechanism_gives_same_full_population_law
import Theorems.hex_fb.hex_fb.Thm_Kyprianou_Ch10_LampertiRepair_original_forward_lamperti_complete
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths Ω) (Y : CSBPRaw D) (T : Mechanism.Parameters)
    (hX : Levy.HasLevyLaw X)
    (hK : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hID : HasIdentifiedMechanism Y T)
    (x : Time) (hx : 0 < x) :
    (X.law (x : ℝ)).map (fun w : Ω => fun t : Time => lampertiForward X (fun _ => ⊤) w t) =
      (Y.law x).map (fun w : D => fun t : Time => Y.process t w) := by
  let k := fun _ : Ω => (⊤ : Mass)
  have hI : IndependentKilling X k := by
    intro r
    letI : IsProbabilityMeasure (X.law r) := X.probability r
    simp only [k,MeasurableSpace.comap_const]
    exact indep_bot_left _
  have hE (r : Time) (_ : 0 < r) : Killing.HasExponentialKilling (X.law (r : ℝ)) k T.killing := by
    intro t
    letI : IsProbabilityMeasure (X.law (r : ℝ)) := X.probability r
    simp [k,hk]
  obtain ⟨Z,hBZ,hMZ,_,hIDZ,hLaw,hRead⟩ :=
    Kyprianou.Ch10.LampertiRepair.original_forward_lamperti_complete X k T measurable_const hX hI hK hE
  have H := Kyprianou.Ch10.LampertiRepair.shared_cumulant_mechanism_gives_same_full_population_law Z Y T hBZ hB hMZ hM hIDZ hID x
  rw [hLaw x hx] at H
  have hEq : (fun w t => Z.process t w) =ᵐ[X.law (x : ℝ)] fun w t => lampertiForward X k w t := by
    filter_upwards [hRead x hx] with w hw
    exact funext hw
  rwa [Measure.map_congr hEq] at H
