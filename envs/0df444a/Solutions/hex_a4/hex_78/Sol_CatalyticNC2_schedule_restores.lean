-- Prove2me | solution 1 for CatalyticNC2.schedule_restores
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:00:18.60398+00:00
-- url     : https://prove2.me/submissions/9956f16c-77c6-48aa-ae83-94459f8ce595

import Mathlib
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
open CatalyticNC2

namespace CatalyticNC2.Sol_schedule_restores

theorem add_self2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (y : M) : y + y = 0 := by
  have h0 : (2 : ZMod 2) • y = 0 := by
    rw [show (2 : ZMod 2) = 0 from by decide, zero_smul]
  rwa [two_smul] at h0

theorem add_add_self2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x + y + y = x := by
  rw [add_assoc, add_self2, add_zero]

variable {V β : Type*} [AddCommGroup V] [AddCommGroup β]

theorem step_eq (A : ℕ → β → V → β)
    (haff : ∀ (j : ℕ) (Y : β) (r v : V), A j Y v = A j Y 0 + A j Y r + A j Y (r + v))
    (h : V) (j : ℕ) (s : SchedState V β) :
    schedStep A h j s =
      ⟨s.buf + h, Function.update s.bank j (s.bank j + A j (s.bank (j - 1)) h)⟩ := by
  unfold schedStep
  rw [haff j (s.bank (j - 1)) s.buf h]
  simp only [add_assoc]

theorem passLevels_one : passLevels 1 = [1] := by decide

theorem passLevels_succ (k : ℕ) :
    passLevels (k + 2) = (k + 2) :: passLevels (k + 1) ++ [k + 2] := by
  unfold passLevels
  rw [List.range_succ_eq_map (n := k + 1)]
  rw [show k + 2 - 1 = k + 1 from rfl, show k + 1 - 1 = k from rfl, List.range_succ (n := k)]
  simp [Function.comp_def]

theorem runLevels_cons (A : ℕ → β → V → β) (h : V) (j : ℕ) (l : List ℕ) (s : SchedState V β) :
    runLevels A h (j :: l) s = runLevels A h l (schedStep A h j s) := rfl

theorem runLevels_nil (A : ℕ → β → V → β) (h : V) (s : SchedState V β) :
    runLevels A h [] s = s := rfl

theorem runLevels_append (A : ℕ → β → V → β) (h : V) (l₁ l₂ : List ℕ) (s : SchedState V β) :
    runLevels A h (l₁ ++ l₂) s = runLevels A h l₂ (runLevels A h l₁ s) := by
  simp [runLevels, List.foldl_append]

theorem pass [Module (ZMod 2) V] [Module (ZMod 2) β]
    (A : ℕ → β → V → β) (T : ℕ → V → β)
    (hbase : ∀ (Y : β) (v : V), A 1 Y v = T 1 v)
    (haff : ∀ (j : ℕ) (Y : β) (r v : V), A j Y v = A j Y 0 + A j Y r + A j Y (r + v))
    (hpivot : ∀ j, 2 ≤ j → ∀ (Y : β) (v : V), A j Y v + A j (Y + T (j - 1) v) v = T j v)
    (h : V) : ∀ (k : ℕ) (s : SchedState V β),
      (runLevels A h (passLevels (k + 1)) s).buf = s.buf + h ∧
      ∀ j, (runLevels A h (passLevels (k + 1)) s).bank j =
        if 1 ≤ j ∧ j ≤ k + 1 then s.bank j + T j h else s.bank j := by
  intro k
  induction k with
  | zero =>
    intro s
    rw [passLevels_one, runLevels_cons, runLevels_nil, step_eq A haff]
    refine ⟨rfl, fun j => ?_⟩
    by_cases hj : j = 1
    · subst hj
      simp [hbase]
    · have : ¬ (1 ≤ j ∧ j ≤ 0 + 1) := by omega
      simp [Function.update_of_ne hj, this]
  | succ k ih =>
    intro s
    rw [passLevels_succ, runLevels_append, runLevels_cons, runLevels_cons, runLevels_nil]
    obtain ⟨hb, hk⟩ := ih (schedStep A h (k + 2) s)
    rw [step_eq A haff h (k + 2) (runLevels A h (passLevels (k + 1)) (schedStep A h (k + 2) s))]
    rw [step_eq A haff h (k + 2) s] at hb hk ⊢
    simp only [show k + 2 - 1 = k + 1 from rfl] at hb hk ⊢
    refine ⟨?_, fun j => ?_⟩
    · show _ + h = _
      rw [hb]
      show s.buf + h + h + h = s.buf + h
      rw [add_add_self2]
    · by_cases hj : j = k + 2
      · subst hj
        have c1 : ¬ (1 ≤ k + 2 ∧ k + 2 ≤ k + 1) := by omega
        have c2 : (1 ≤ k + 1 ∧ k + 1 ≤ k + 1) := by omega
        have c3 : (1 ≤ k + 2 ∧ k + 2 ≤ k + 1 + 1) := by omega
        have c4 : k + 1 ≠ k + 2 := by omega
        have e : k + 2 - 1 = k + 1 := rfl
        rw [Function.update_self, hk (k + 2), hk (k + 1)]
        simp only [Function.update_self, if_neg c1, if_pos c2, if_pos c3,
          Function.update_of_ne c4]
        rw [add_assoc, ← hpivot (k + 2) (by omega) (s.bank (k + 1)) h]
        rfl
      · simp only [Function.update_of_ne hj, hk]
        by_cases c : 1 ≤ j ∧ j ≤ k + 1
        · have c' : 1 ≤ j ∧ j ≤ k + 1 + 1 := by omega
          rw [if_pos c, if_pos c']
        · have c' : ¬ (1 ≤ j ∧ j ≤ k + 1 + 1) := by omega
          rw [if_neg c, if_neg c']

end CatalyticNC2.Sol_schedule_restores

open CatalyticNC2.Sol_schedule_restores in
theorem solution {V β : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup β] [Module (ZMod 2) β]
    (A : ℕ → β → V → β) (T : ℕ → V → β) (d : ℕ) (hd : 2 ≤ d)
    (hbase : ∀ (Y : β) (v : V), A 1 Y v = T 1 v)
    (haff : ∀ (j : ℕ) (Y : β) (r v : V), A j Y v = A j Y 0 + A j Y r + A j Y (r + v))
    (hpivot : ∀ j, 2 ≤ j → ∀ (Y : β) (v : V), A j Y v + A j (Y + T (j - 1) v) v = T j v)
    (h : V) (s : SchedState V β) :
    (runLevels A h (fullSchedule d) s).buf = s.buf ∧
      (∀ j, j ≠ d → (runLevels A h (fullSchedule d) s).bank j = s.bank j) ∧
      (runLevels A h (fullSchedule d) s).bank d = s.bank d + T d h ∧
      (fullSchedule d).length = 4 * d - 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hfull : runLevels A h (fullSchedule (k + 2)) s =
      runLevels A h (passLevels (k + 1)) (runLevels A h (passLevels (k + 1 + 1)) s) := by
    rw [fullSchedule, runLevels_append]
    rfl
  obtain ⟨b1, k1⟩ := pass A T hbase haff hpivot h (k + 1) s
  obtain ⟨b2, k2⟩ := pass A T hbase haff hpivot h k
    (runLevels A h (passLevels (k + 1 + 1)) s)
  rw [hfull]
  refine ⟨?_, fun j hj => ?_, ?_, ?_⟩
  · rw [b2, b1, add_add_self2]
  · rw [k2, k1]
    by_cases c : 1 ≤ j ∧ j ≤ k + 1
    · have c' : 1 ≤ j ∧ j ≤ k + 1 + 1 := by omega
      rw [if_pos c, if_pos c', add_add_self2]
    · have c' : ¬ (1 ≤ j ∧ j ≤ k + 1 + 1) := by omega
      rw [if_neg c, if_neg c']
  · rw [k2, k1]
    have c : ¬ (1 ≤ k + 2 ∧ k + 2 ≤ k + 1) := by omega
    have c' : 1 ≤ k + 2 ∧ k + 2 ≤ k + 1 + 1 := by omega
    rw [if_neg c, if_pos c']
  · simp [fullSchedule, passLevels]
    omega
