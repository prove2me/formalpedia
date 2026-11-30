-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.uniqueCompletedMaximiserEqualsLastContactV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:03:56.021365+00:00
-- url     : https://prove2.me/submissions/39446dbd-224d-4fa6-af66-f44a224e7b0c

import Theorems.hex_ae.hex_d5.Thm_Kyprianou_Ch06_Bridges_completedGraphMaximiserExistsV2
import Theorems.hex_ac.hex_85.Thm_Kyprianou_Ch06_Bridges_noContactStrictBelowBaselineV2
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- If a completed maximum epoch is unique and the terminal maximum is
approachable strictly before the horizon, it equals the last contact epoch. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real) (w : Omega)
    (e g : NNReal)
    (hRC : ∀ r, ContinuousWithinAt (fun u => X u w) (Ici r) r)
    (hb : ∀ r, BddAbove ((fun u : NNReal => X u w) '' Icc 0 r))
    (hge : g ≤ e)
    (hg : ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
      |(u : Real) - (g : Real)| < eps ∧ runningMaximum X e w - eps < X u w)
    (huniq : ∀ r : NNReal, r ≤ e →
      (∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
        |(u : Real) - (r : Real)| < eps ∧ runningMaximum X e w - eps < X u w) → r = g)
    (hprior : ∀ eps : Real, 0 < eps → ∃ u : NNReal, u < e ∧
      runningMaximum X e w - eps < X u w) :
    lastEpochAtRunningMaximum X e w = g := by
  let C := insert (0 : NNReal) {s : NNReal | s < e ∧
    X s w = runningMaximum X s w}
  let c := sSup C
  have hCne : C.Nonempty := ⟨0,mem_insert _ _⟩
  have hCbd : BddAbove C := by
    refine ⟨e,?_⟩
    intro r hr
    rcases mem_insert_iff.mp hr with rfl | hr
    · exact zero_le
    · exact hr.1.le
  have hmono {r t : NNReal} (h : r ≤ t) :
      runningMaximum X r w ≤ runningMaximum X t w := by
    apply csSup_le (show ((fun u => X u w) '' Icc 0 r).Nonempty from
      ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩)
    rintro _ ⟨u,hu,rfl⟩
    exact le_csSup (hb t) ⟨u,⟨hu.1,hu.2.trans h⟩,rfl⟩
  have hle : c ≤ g := by
    apply csSup_le hCne
    intro r hr
    rcases mem_insert_iff.mp hr with rfl | hr
    · exact zero_le
    by_contra! hgr
    have hheight : runningMaximum X r w = runningMaximum X e w := by
      apply le_antisymm (hmono hr.1.le)
      by_contra! hlt
      let eps := min (((r : Real)-(g : Real))/2)
        ((runningMaximum X e w-runningMaximum X r w)/2)
      have heps : 0 < eps := lt_min (by exact div_pos (sub_pos.mpr (by exact_mod_cast hgr)) (by norm_num))
        (by linarith)
      obtain ⟨u,hu,hug,hval⟩ := hg eps heps
      have ht : (u : Real) < (r : Real) := by
        rw [abs_lt] at hug
        have hh := min_le_left (((r : Real)-(g : Real))/2)
          ((runningMaximum X e w-runningMaximum X r w)/2)
        change eps ≤ _ at hh
        linarith
      have hv : X u w ≤ runningMaximum X r w :=
        le_csSup (hb r) ⟨u,⟨zero_le,by exact_mod_cast ht.le⟩,rfl⟩
      have hh := min_le_right (((r : Real)-(g : Real))/2)
        ((runningMaximum X e w-runningMaximum X r w)/2)
      change eps ≤ _ at hh
      linarith
    have hrmax : ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
        |(u : Real)-(r : Real)| < eps ∧ runningMaximum X e w - eps < X u w := by
      intro eps heps
      exact ⟨r,hr.1.le,by simpa using heps,by rw [hr.2,hheight]; linarith⟩
    exact (ne_of_gt hgr) (huniq r hr.1.le hrmax)
  have hge' : g ≤ c := by
    by_contra! hcg
    obtain ⟨a,hca,hag⟩ := exists_between hcg
    have hae : a < e := hag.trans_le hge
    have hNo (r : NNReal) (har : a < r) (hre : r < e) :
        X r w ≠ runningMaximum X r w := by
      intro h
      have hrC : r ∈ C := mem_insert_of_mem _ ⟨hre,h⟩
      exact (not_le_of_gt (hca.trans har)) (le_csSup hCbd hrC)
    have hall (u : NNReal) (hu : u < e) : X u w ≤ runningMaximum X a w := by
      by_cases hua : u ≤ a
      · exact le_csSup (hb a) ⟨u,⟨zero_le,hua⟩,rfl⟩
      · exact (Bridges.noContactStrictBelowBaselineV2 X w a u (lt_of_not_ge hua)
          hRC hb (fun r har hru => hNo r har (hru.trans_lt hu))).le
    have heq : runningMaximum X a w = runningMaximum X e w := by
      apply le_antisymm (hmono hae.le)
      by_contra! hh
      obtain ⟨u,hu,hx⟩ := hprior ((runningMaximum X e w-runningMaximum X a w)/2) (by linarith)
      linarith [hall u hu]
    obtain ⟨⟨r,hr,hrmax⟩,_⟩ := Bridges.completedGraphMaximiserExistsV2
      (fun u => X u w) a (hb a)
    have hrmax' : ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e ∧
        |(u : Real)-(r : Real)| < eps ∧ runningMaximum X e w - eps < X u w := by
      intro eps heps
      obtain ⟨u,hu,hd,hx⟩ := hrmax eps heps
      exact ⟨u,hu.trans hae.le,hd,by rw [← heq]; exact hx⟩
    exact (ne_of_lt (hr.trans_lt hag)) (huniq r (hr.trans hae.le) hrmax')
  exact le_antisymm hle hge'
