-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_upper_clock_contact_and_immediate_crossing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:27:54.848883+00:00
-- url     : https://prove2.me/submissions/eb6abedf-bc1e-4e14-9c14-34649046e0a1

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_61.hex_69.Def_Kyprianou_Ch01_ExplicitLevyExamples
import Theorems.hex_8b.hex_03.Thm_Kyprianou_Ch01_firstUpperPassageContinuousContactAtFiniteTimeMcKean

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch01 Kyprianou.Ch08

/-- A positive fixed point of the strict upper clock is a diagonal record
contact. Conversely, at such a contact, immediate strict upward crossing
forces the strict clock to take exactly the contact time. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (w : Ω)
    (hB : Continuous (fun t => B t w)) (h0 : B 0 w = 0)
    (t : ℝ≥0) (ht : 0 < t) :
    let H := firstUpperPassage B (t : ℝ) w
    (H = (t : WithTop ℝ≥0) →
      B t w = runningSup B t w ∧ B t w = (t : ℝ)) ∧
    (B t w = runningSup B t w → B t w = (t : ℝ) →
      (∀ ε : ℝ≥0, 0 < ε → ∃ u : ℝ≥0, 0 < u ∧ u < ε ∧ B (t + u) w > B t w) →
      H = (t : WithTop ℝ≥0)) := by
  let C : Set ℝ≥0 := {r | 0 < r ∧ (t : ℝ) < B r w}
  let M : Set ℝ := {y | ∃ r : ℝ≥0, r ≤ t ∧ y = B r w}
  have hM : BddAbove M := by
    have hc := (isCompact_Icc (α := ℝ≥0) (a := 0) (b := t)).image hB
    refine hc.bddAbove.mono ?_
    rintro y ⟨r, hr, rfl⟩
    exact ⟨r, ⟨bot_le, hr⟩, rfl⟩
  have htm : B t w ∈ M := ⟨t, le_rfl, rfl⟩
  have hInf : BddBelow C := ⟨0, fun _ _ => bot_le⟩
  constructor
  · intro hp
    have hv := firstUpperPassageContinuousContactAtFiniteTimeMcKean B w (t : ℝ)
      (by exact_mod_cast ht) hB h0 t hp
    have hm : runningSup B t w ≤ (t : ℝ) := by
      apply csSup_le ⟨_, htm⟩
      intro y hy
      rcases hy with ⟨r, hr, rfl⟩
      by_contra! hy
      have hr0 : 0 < r := by
        by_contra! h
        have hr' : r = 0 := le_antisymm h (bot_le)
        subst r
        rw [h0] at hy
        exact (not_lt_of_ge (show 0 ≤ (t : ℝ) by positivity)) hy
      have hx : (sInf C : ℝ≥0) = t := by
        have he : ∃ u : ℝ≥0, 0 < u ∧ (t : ℝ) < B u w := ⟨r, hr0, hy⟩
        simpa only [firstUpperPassage, he, if_true, Set.setOf_mem_eq, WithTop.coe_inj, C] using hp
      have hr' : t ≤ r := hx ▸ csInf_le hInf (show r ∈ C from ⟨hr0, hy⟩)
      have he : r = t := le_antisymm hr hr'
      rw [he, hv] at hy
      exact lt_irrefl _ hy
    have hle : B t w ≤ runningSup B t w := le_csSup hM htm
    exact ⟨le_antisymm hle (hv.symm ▸ hm), hv⟩
  · intro hm hv hFuture
    have hex : ∃ u : ℝ≥0, 0 < u ∧ (t : ℝ) < B u w := by
      obtain ⟨u, hu, _, hbu⟩ := hFuture 1 zero_lt_one
      exact ⟨t + u, add_pos ht hu, hv ▸ hbu⟩
    have hs : sInf C = t := by
      refine le_antisymm (le_of_not_gt ?_) (le_csInf hex ?_)
      · intro hh
        obtain ⟨u, hu, hult, hbu⟩ := hFuture (sInf C - t) (tsub_pos_of_lt hh)
        have huC : t + u ∈ C := ⟨add_pos ht hu, hv ▸ hbu⟩
        have hlt : t + u < sInf C := by
          have hz := add_lt_add_left hult t
          rwa [tsub_add_cancel_of_le hh.le, add_comm u t] at hz
        exact hlt.not_ge (csInf_le hInf huC)
      · intro r hr
        by_contra! hrt
        have hb : B r w ≤ runningSup B t w := le_csSup hM ⟨r, hrt.le, rfl⟩
        have hr' : (t : ℝ) < B r w := hr.2
        exact hr'.not_ge (hb.trans_eq (hm.symm.trans hv))
    change firstUpperPassage B (t : ℝ) w = _
    simpa only [firstUpperPassage, hex, if_true, WithTop.coe_inj, C] using hs
