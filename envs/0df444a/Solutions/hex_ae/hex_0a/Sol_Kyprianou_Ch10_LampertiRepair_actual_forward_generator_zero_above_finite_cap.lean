-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_generator_zero_above_finite_cap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:28:54.371802+00:00
-- url     : https://prove2.me/submissions/517019e8-d9ae-434a-afee-491369874bd3

import Theorems.hex_ee.hex_b1.Thm_Kyprianou_Ch10_LampertiRepair_inverse_strictly_before_cutoff_iff_level_below_occupation
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (b u s q : Time)
    (hCap : (b : Mass) = min (Clock.inverse (Clock.reciprocal X.path w) (u : Mass)) (kill w))
    (hLevel : (b : Mass) = Clock.inverse (Clock.reciprocal X.path w) (u : Mass) →
      0 < X.path b w → Clock.reciprocal X.path w b = (u : Mass))
    (hA : Clock.reciprocal X.path w b < (s : Mass)) (hs : s ≤ u) :
    let G (z : Mass) := z.toReal * (expNegMass q z).toReal
    G (lampertiForward X kill w s) = 0 := by
  let A := Clock.reciprocal X.path w
  let θ (t : Time) := Clock.inverse A (t : Mass)
  have hM : Monotone θ := fun _ _ ht =>
    sInf_le_sInf (fun _ hz => ⟨hz.1,(ENNReal.coe_le_coe.mpr ht).trans_lt hz.2⟩)
  have hB : (b : Mass) ≤ θ s := by
    refine le_of_not_gt fun h => ?_
    have H := (Kyprianou.Ch10.LampertiRepair.inverse_strictly_before_cutoff_iff_level_below_occupation (fun t _ => Clock.positiveReciprocal (X.path t w)) (s : Mass) b).mp h
    exact hA.not_gt H
  by_cases hk : kill w ≤ (b : Mass)
  · have hKn : kill w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hk
    have H : lampertiForward X kill w s = ⊤ := by
      unfold lampertiForward
      exact if_pos ⟨hKn,hk.trans hB⟩
    rw [H]
    simp
  · have hP : (b : Mass) < kill w := lt_of_not_ge hk
    have hbθ : (b : Mass) = θ u := by
      rcases le_total (θ u) (kill w) with H | H
      · exact hCap.trans (min_eq_left H)
      · exact False.elim (hk (hCap.trans (min_eq_right H)).ge)
    have hθ : θ s = (b : Mass) := le_antisymm ((hM hs).trans_eq hbθ.symm) hB
    have hX0 : X.path b w ≤ 0 := by
      by_contra! h
      have H := hLevel hbθ h
      exact hA.not_ge (H.trans_ge (ENNReal.coe_le_coe.mpr hs))
    have hOut : lampertiForward X kill w s = 0 := by
      unfold lampertiForward
      change (if kill w ≠ ⊤ ∧ kill w ≤ θ s then ⊤ else
        if _ then 0 else if θ s = ⊤ then ⊤ else ENNReal.ofReal (X.path (θ s).toNNReal w)) = 0
      rw [hθ]
      simp only [hP.not_ge,and_false,if_false]
      split
      · rfl
      · simp [ENNReal.ofReal_eq_zero.mpr hX0]
    rw [hOut]
    simp
