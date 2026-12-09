-- Prove2me | solution 1 for Noba2021.Bridges.reflectionPrefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:19:00.643521+00:00
-- url     : https://prove2.me/submissions/46aef29f-9527-4645-8e51-b5a687908eeb

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib.Tactic
open Set
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

private theorem eq_rsup {f g : ℝ → ℝ} {t : ℝ} (h : ∀ s ≤ t, f s = g s) :
    rsup f t = rsup g t := by
  unfold rsup
  exact iSup_congr (fun s => h s s.2)

private theorem iter_eq (y z : ℝ → ℝ) (a T : ℝ)
    (h : ∀ s ≤ T, y s = z s) (n : ℕ) :
    ∀ t ≤ T, (iter y a n).1 t = (iter z a n).1 t ∧
      (iter y a n).2 t = (iter z a n).2 t := by
  have u (A B : ℝ → ℝ) (hAB : ∀ s ≤ T, A s = B s) (t : ℝ) (ht : t ≤ T) :
      updL y a A t = updL z a B t := by
    unfold updL
    exact eq_rsup (fun s hs => by rw [h s (hs.trans ht), hAB s (hs.trans ht)])
  have l (A B : ℝ → ℝ) (hAB : ∀ s ≤ T, A s = B s) (t : ℝ) (ht : t ≤ T) :
      updR y A t = updR z B t := by
    unfold updR
    exact eq_rsup (fun s hs => by rw [h s (hs.trans ht), hAB s (hs.trans ht)])
  induction n with
  | zero => intro t ht; exact ⟨rfl, l (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) t ht⟩
  | succ n ih =>
    intro t ht
    have hu := u _ _ (fun s hs => (ih s hs).2)
    exact ⟨hu t ht, l _ _ hu t ht⟩

theorem solution (y z : ℝ → ℝ) (a T : ℝ)
    (h : ∀ s ≤ T, y s = z s) :
    Lst y a T = Lst z a T ∧ Rst y a T = Rst z a T := by
  exact ⟨iSup_congr (fun n => (iter_eq y z a T h n T le_rfl).1),
    iSup_congr (fun n => (iter_eq y z a T h n T le_rfl).2)⟩
