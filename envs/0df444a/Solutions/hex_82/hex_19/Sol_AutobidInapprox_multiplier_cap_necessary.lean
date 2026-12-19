-- Prove2me | solution 1 for AutobidInapprox.multiplier_cap_necessary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:02:45.70682+00:00
-- url     : https://prove2.me/submissions/03ed7060-1184-4d46-ab31-2788c0528358

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical
open AutobidInapprox

namespace MCN

def I (v M : ℝ) : Instance (Fin 1) (Fin 1) :=
  Instance.mk (fun _ _ => v) M (fun _ => 0) (fun _ _ => 0)

lemma price0 (v M : ℝ) (m : Fin 1 → ℝ) (i j : Fin 1) : (I v M).price m i j = 0 := by
  have hho : (I v M).highestOther m i j = 0 := by
    unfold Instance.highestOther
    refine le_antisymm ((Finset.fold_max_le 0).2 ⟨le_rfl, fun k hk => ?_⟩)
      ((Finset.le_fold_max 0).2 (Or.inl le_rfl))
    exfalso
    simp [Subsingleton.elim k i] at hk
  unfold Instance.price
  rw [hho]
  simp [Instance.effReserve, I]

lemma top (v M : ℝ) (m : Fin 1 → ℝ) (i j : Fin 1) : (I v M).IsTopBid m i j := by
  intro i'; rw [Subsingleton.elim i' i]

lemma eq_M (v M : ℝ) (hv : 0 < v) (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ)
    (h : (I v M).IsEquilibrium m x) : m 0 = M := by
  obtain ⟨-, -, -, hall, -, hpace⟩ := h
  -- the item is fully allocated
  have hx : x 0 0 = 1 := by
    obtain ⟨hle, hlt⟩ := hall 0
    simp only [Fin.sum_univ_one] at hle hlt
    by_contra hne
    have := (hlt (lt_of_le_of_ne hle hne) 0 (top v M m 0 0)).1
    simp [Instance.effReserve, I] at this
  by_contra hm
  have := hpace 0 hm
  simp only [Fin.sum_univ_one, price0, hx] at this
  simp [I] at this
  linarith

end MCN

theorem solution (v : ℝ) (hv : 0 < v) :
    (∀ M : ℝ, 1 ≤ M → ∃ (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      (Instance.mk (fun _ _ => v) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 1) (Fin 1)).IsEquilibrium m x) ∧
    (∀ (M : ℝ) (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      (Instance.mk (fun _ _ => v) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 1) (Fin 1)).IsEquilibrium m x → m 0 = M) ∧
    ¬ ∃ (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ), ∀ M : ℝ, m 0 ≤ M →
      (Instance.mk (fun _ _ => v) M (fun _ => 0) (fun _ _ => 0) :
        Instance (Fin 1) (Fin 1)).IsEquilibrium m x := by
  refine ⟨fun M hM => ⟨fun _ => M, fun _ _ => 1, ?_⟩, fun M m x h => MCN.eq_M v M hv m x h, ?_⟩
  · change (MCN.I v M).IsEquilibrium _ _
    refine ⟨fun _ => ⟨hM, le_rfl⟩, fun _ _ => ⟨zero_le_one, le_rfl⟩, fun i j _ => ⟨MCN.top v M _ i j, ?_⟩,
      fun j => ⟨by simp, fun h => by simp at h⟩, fun i => ?_, fun i h => absurd rfl h⟩
    · simp [Instance.effReserve, Instance.bid, MCN.I]; nlinarith
    · simp only [Fin.sum_univ_one, MCN.price0]; simp [MCN.I]; exact hv.le
  · rintro ⟨m, x, h⟩
    have h1 := MCN.eq_M v (m 0 + 1) hv m x (h (m 0 + 1) (by linarith))
    linarith
