-- Prove2me | solution 1 for SchedSurvey.OPmtn.partial_schedule_valid
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:37:13.638462+00:00
-- url     : https://prove2.me/submissions/9805b98a-7884-4336-9c05-5e334a6caa1e

import Mathlib
import Definitions.hex_db.hex_34.Def_SchedSurvey_OPmtn_Model

open SchedSurvey.OPmtn

theorem solution {m n : ℕ} (P : Fin m → Fin n → ℝ) (C : ℝ)
    (S : Finset (Fin m × Fin n)) (hS : IsDecrementingSet P C S) (δ : ℝ) (hδ : 0 < δ)
    (t₀ : ℝ) :
    (partialSchedule P S δ t₀).Pairwise (fun q q' => q.mach ≠ q'.mach ∧ q.job ≠ q'.job) ∧
    (∀ q ∈ partialSchedule P S δ t₀, (q.mach, q.job) ∈ S ∧ q.start = t₀ ∧
      q.stop = t₀ + min (P q.mach q.job) δ ∧ t₀ < q.stop ∧ q.stop ≤ t₀ + δ) ∧
    (∀ x ∈ S, ((partialSchedule P S δ t₀).filter
      (fun q => decide (q.mach = x.1 ∧ q.job = x.2))).length = 1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · unfold partialSchedule
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (S.nodup_toList)
    intro x y hx hy hxy
    rw [Finset.mem_toList] at hx hy
    refine ⟨fun h => hxy ?_, fun h => hxy ?_⟩
    · have hc := (hS.2.1 x.1).1
      exact Finset.card_le_one.mp hc x (by simp [hx]) y (by simp only [Finset.mem_filter]; exact ⟨hy, h.symm⟩)
    · have hc := (hS.2.2 x.2).1
      exact Finset.card_le_one.mp hc x (by simp [hx]) y (by simp only [Finset.mem_filter]; exact ⟨hy, h.symm⟩)
  · intro q hq
    unfold partialSchedule at hq
    rw [List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    rw [Finset.mem_toList] at hx
    have hpos := hS.1 x hx
    refine ⟨hx, rfl, rfl, ?_, ?_⟩
    · have : 0 < min (P x.1 x.2) δ := lt_min hpos hδ
      show t₀ < t₀ + min (P x.1 x.2) δ
      linarith
    · show t₀ + min (P x.1 x.2) δ ≤ t₀ + δ
      linarith [min_le_right (P x.1 x.2) δ]
  · intro x hx
    unfold partialSchedule
    rw [List.filter_map]
    rw [List.length_map]
    have : List.filter ((fun q : Piece m n => decide (q.mach = x.1 ∧ q.job = x.2)) ∘
        (fun y : Fin m × Fin n => (⟨y.1, y.2, t₀, t₀ + min (P y.1 y.2) δ⟩ : Piece m n)))
        S.toList = List.filter (fun y => y == x) S.toList := by
      congr 1
      funext y
      simp only [Function.comp_apply]
      by_cases h : y = x
      · subst h; simp
      · have : ¬ (y.1 = x.1 ∧ y.2 = x.2) := fun hh => h (Prod.ext hh.1 hh.2)
        simp [this, h]
    rw [this, ← List.count_eq_length_filter]
    exact List.count_eq_one_of_mem S.nodup_toList (by simpa using hx)

