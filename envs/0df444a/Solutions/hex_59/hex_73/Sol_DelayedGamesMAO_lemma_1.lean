-- Prove2me | solution 1 for DelayedGamesMAO.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:40:44.907859+00:00
-- url     : https://prove2.me/submissions/c670ae5e-6996-4b2d-8e92-16a0a4701970

import Mathlib
import Definitions.hex_75.hex_64.Def_DelayedGamesMAO_newObs

set_option autoImplicit false

open DelayedGamesMAO

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Set E) (hWne : W.Nonempty) (hWc : IsCompact W) (hWcv : Convex ℝ W)
    (T : ℕ) (hT : 1 ≤ T) (d : ℕ → ℕ) (hd : ∀ t ∈ Finset.Icc 1 T, t + d t ≤ T)
    (g h : ℕ → E →L[ℝ] ℝ) (w : ℕ → E) (hw : ∀ t ∈ Finset.Icc 1 (T + 1), w t ∈ W)
    (hh1 : h 1 = 0) (hhT : h (T + 1) = 0) :
    ∀ u ∈ W, ∑ t ∈ Finset.Icc 1 T, g t (w t - u) =
      ∑ t ∈ Finset.Icc 1 T, (h (t + 1) + ∑ s ∈ newObs d t, (g s - h s)) (w (t + 1) - u) +
        ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ newObs d t, (g s - h s) (w s - w (t + 1)) := by
  intro u hu
  have key : ∀ F : ℕ → ℝ, ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ newObs d t, F s =
      ∑ s ∈ Finset.Icc 1 T, F s := by
    intro F
    have e : ∀ t ∈ Finset.Icc 1 T, ∑ s ∈ newObs d t, F s =
        ∑ s ∈ Finset.Icc 1 T, if s + d s = t then F s else 0 := by
      intro t ht
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext s
      simp only [newObs, Finset.mem_filter, Finset.mem_Icc]
      rw [Finset.mem_Icc] at ht
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_ite_eq, if_pos]
    have := hd s hs
    rw [Finset.mem_Icc] at hs ⊢
    omega
  have tele : ∀ a : ℕ → ℝ, ∀ n, ∑ t ∈ Finset.Icc 1 n, a (t + 1) + a 1 =
      ∑ t ∈ Finset.Icc 1 n, a t + a (n + 1) := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      linarith
  have h1 : ∀ t, (h (t + 1) + ∑ s ∈ newObs d t, (g s - h s)) (w (t + 1) - u) =
      h (t + 1) (w (t + 1) - u) + ∑ s ∈ newObs d t, (g s - h s) (w (t + 1) - u) := by
    intro t
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, add_assoc, ← Finset.sum_add_distrib]
  have h2 : ∀ t, ∑ s ∈ newObs d t, (g s - h s) (w (t + 1) - u) +
      ∑ s ∈ newObs d t, (g s - h s) (w s - w (t + 1)) =
      ∑ s ∈ newObs d t, (g s - h s) (w s - u) := by
    intro t
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [← map_add]
    congr 1
    abel
  simp_rw [h2]
  rw [key (fun s => (g s - h s) (w s - u))]
  have h3 := tele (fun t => h t (w t - u)) T
  simp only [hh1, hhT, ContinuousLinearMap.zero_apply, add_zero] at h3
  rw [h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [ContinuousLinearMap.sub_apply]
  ring
