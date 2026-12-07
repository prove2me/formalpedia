-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.actual_reverse_lifetime_equals_total_progeny_without_abrupt_crossings
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:19:37.15452+00:00
-- url     : https://prove2.me/submissions/1fb62728-f29d-4659-a85b-33e9a8be969f

import Theorems.hex_08.hex_12.Thm_Kyprianou_Ch10_ProgenyClock_finite_lifetime_bounded_driver_excludes_population_infinity
import Theorems.hex_46.hex_db.Thm_Kyprianou_Ch10_Bridges_occupation_inverse_below_total_progeny
import Theorems.hex_95.hex_7a.Thm_Kyprianou_Ch10_Bridges_reverse_lifetime_agrees_with_total_progeny
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω D : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (w : Ω) (X : Time → D → ℝ) (d : D)
    (life : D → Mass) (x : Time)
    (hStart : Y.process 0 w = (x : Mass))
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hFinite : ∀ a : ℕ, x ≤ (a : Time) → ∀ τ : Time,
      upcross Y (a : Time) w = (τ : Mass) → Y.process τ w < ⊤)
    (hDriverBound : ∀ b : Time, ∃ M : ℝ, ∀ t ≤ b, X t d ≤ M)
    (hMatch : ∀ t : Time, lampertiReverse Y w t = Killing.atLifetime X life t d) :
    life d = Progeny.total Y.process w := by
  by_cases hLife : life d = ⊤
  · rw [hLife]
    symm
    apply top_unique
    by_contra! hPro
    let u := (Progeny.total Y.process w).toNNReal
    have hu : (u : Mass) = Progeny.total Y.process w := ENNReal.coe_toNNReal hPro.ne
    have hinv := Kyprianou.Ch10.Bridges.occupation_inverse_below_total_progeny Y.process w hPath (u : Mass)
    have hTop : Clock.inverse (Clock.occupation Y.process w) (u : Mass) = ⊤ := by
      by_contra hneq
      exact (hinv.mp (lt_top_iff_ne_top.mpr hneq)).not_ge hu.ge
    have he := hMatch u
    unfold lampertiReverse Killing.atLifetime at he
    rw [hTop,hLife] at he
    simp at he
  · obtain ⟨M,hM⟩ := hDriverBound (life d).toNNReal
    obtain ⟨n,hn⟩ := exists_nat_ge (max x (Real.toNNReal M))
    have hx : x ≤ (n : Time) := (le_max_left _ _).trans hn
    have hMn : M ≤ (n : ℝ) :=
      (Real.le_coe_toNNReal M).trans
        (by exact_mod_cast ((le_max_right x M.toNNReal).trans hn))
    have hB (t : Time) (ht : (t : Mass) < life d) : X t d ≤ (n : ℝ) := by
      have htl : t ≤ (life d).toNNReal := ENNReal.coe_le_coe.mp
        (by rw [ENNReal.coe_toNNReal hLife]; exact ht.le)
      exact (hM t htl).trans hMn
    have hBoundEvery := Kyprianou.Ch10.ProgenyClock.finite_lifetime_bounded_driver_excludes_population_infinity Y w X d
      life (n : Time) (hStart.trans_le (ENNReal.coe_le_coe.mpr hx)) hPath hRight (hFinite n hx) hB hMatch
    exact Kyprianou.Ch10.Bridges.reverse_lifetime_agrees_with_total_progeny Y X w d life hPath
      (fun u _ => ne_top_of_le_ne_top ENNReal.coe_ne_top (hBoundEvery _)) (fun t => (hMatch t).symm)

