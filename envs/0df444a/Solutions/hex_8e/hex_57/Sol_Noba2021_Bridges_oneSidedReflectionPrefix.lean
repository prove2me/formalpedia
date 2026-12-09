-- Prove2me | solution 1 for Noba2021.Bridges.oneSidedReflectionPrefix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:50:59.449871+00:00
-- url     : https://prove2.me/submissions/e5535020-1927-4da5-b573-b2865459e129

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open Set Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

private theorem prefix_sup_eq (f g : ℝ → ℝ) (T : ℝ)
    (h : ∀ s ≤ T, f s = g s) : ∀ t ≤ T, rsup f t = rsup g t := by
  intro t ht
  unfold rsup
  exact iSup_congr (fun s => h s (s.2.trans ht))

private theorem prefix_sup_zero (f : ℝ → ℝ) (T : ℝ)
    (h : ∀ s ≤ T, f s = 0) : ∀ t ≤ T, rsup f t = 0 := by
  intro t ht
  have H := prefix_sup_eq f (fun _ => 0) T h t ht
  letI : Nonempty (Iic t) := ⟨⟨t,mem_Iic.mpr le_rfl⟩⟩
  simpa only [rsup,ciSup_const] using H

theorem solution (y : ℝ → ℝ) (a T : ℝ) :
    let l := updL y a (fun _ => 0)
    let r := updR y (fun _ => 0)
    ((∀ t ≤ T, y t+r t ≤ a) → ∀ t ≤ T, Lst y a t = 0 ∧ Rst y a t = r t) ∧
    ((∀ t ≤ T, 0 ≤ l t ∧ 0 ≤ y t-l t) →
      ∀ t ≤ T, Lst y a t = l t ∧ Rst y a t = 0) := by
  intro l r
  constructor
  · intro hyr
    have key : ∀ n, ∀ t ≤ T, (iter y a n).1 t = 0 ∧ (iter y a n).2 t = r t := by
      intro n
      induction n with
      | zero => intro t _; exact ⟨rfl, rfl⟩
      | succ n ih =>
        have h1 : ∀ t ≤ T, (iter y a (n+1)).1 t = 0 := by
          intro t ht
          show rsup (fun s => max 0 (y s + (iter y a n).2 s - a)) t = 0
          apply prefix_sup_zero _ T _ t ht
          intro s hs
          rw [(ih s hs).2]
          have := hyr s hs
          exact max_eq_left (by linarith)
        refine fun t ht => ⟨h1 t ht, ?_⟩
        show rsup (fun s => max 0 ((iter y a (n+1)).1 s - y s)) t =
          rsup (fun s => max 0 ((fun _ => (0:ℝ)) s - y s)) t
        apply prefix_sup_eq _ _ T _ t ht
        intro s hs
        simp only [h1 s hs]
    intro t ht
    constructor
    · unfold Lst
      rw [show (fun n => (iter y a n).1 t) = fun _ => (0:ℝ) from funext fun n => (key n t ht).1]
      exact ciSup_const
    · unfold Rst
      rw [show (fun n => (iter y a n).2 t) = fun _ => r t from funext fun n => (key n t ht).2]
      exact ciSup_const
  · intro hl
    have hr0 : ∀ t ≤ T, r t = 0 := by
      apply prefix_sup_zero _ T
      intro s hs
      have := hl s hs
      exact max_eq_left (by linarith)
    have key : ∀ n, ∀ t ≤ T, (iter y a (n+1)).1 t = l t ∧ (iter y a (n+1)).2 t = 0 := by
      intro n
      induction n with
      | zero =>
        have h1 : ∀ t ≤ T, (iter y a (0+1)).1 t = l t := by
          intro t ht
          show rsup (fun s => max 0 (y s + r s - a)) t =
            rsup (fun s => max 0 (y s + (fun _ => (0:ℝ)) s - a)) t
          apply prefix_sup_eq _ _ T _ t ht
          intro s hs; simp only [hr0 s hs]
        refine fun t ht => ⟨h1 t ht, ?_⟩
        show rsup (fun s => max 0 ((iter y a (0+1)).1 s - y s)) t = 0
        apply prefix_sup_zero _ T _ t ht
        intro s hs
        rw [h1 s hs]
        have := hl s hs
        exact max_eq_left (by linarith)
      | succ n ih =>
        have h1 : ∀ t ≤ T, (iter y a (n+1+1)).1 t = l t := by
          intro t ht
          show rsup (fun s => max 0 (y s + (iter y a (n+1)).2 s - a)) t =
            rsup (fun s => max 0 (y s + (fun _ => (0:ℝ)) s - a)) t
          apply prefix_sup_eq _ _ T _ t ht
          intro s hs; simp only [(ih s hs).2]
        refine fun t ht => ⟨h1 t ht, ?_⟩
        show rsup (fun s => max 0 ((iter y a (n+1+1)).1 s - y s)) t = 0
        apply prefix_sup_zero _ T _ t ht
        intro s hs
        rw [h1 s hs]
        have := hl s hs
        exact max_eq_left (by linarith)
    intro t ht
    have hl0 := (hl t ht).1
    have hz : ∀ n, (iter y a n).1 t ≤ l t := by
      intro n
      cases n with
      | zero => exact hl0
      | succ n => exact (key n t ht).1.le
    constructor
    · unfold Lst
      apply le_antisymm (ciSup_le hz)
      have hb : BddAbove (range fun n => (iter y a n).1 t) := ⟨l t, by rintro _ ⟨n, rfl⟩; exact hz n⟩
      have := le_ciSup hb 1
      rw [(key 0 t ht).1] at this
      exact this
    · unfold Rst
      have : (fun n => (iter y a n).2 t) = fun _ => (0:ℝ) := by
        funext n
        cases n with
        | zero => exact hr0 t ht
        | succ n => exact (key n t ht).2
      rw [this]; exact ciSup_const
