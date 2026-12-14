-- Prove2me | solution 1 for CatalyticNC2.slab_recursion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:39:19.523382+00:00
-- url     : https://prove2.me/submissions/8a12e030-f1ec-40f6-b576-051fb7941c2e

import Mathlib
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Theorems.hex_a4.hex_78.Thm_CatalyticNC2_schedule_restores
open CatalyticNC2

namespace CatalyticNC2.Sol_slab_recursion

variable {U : Type*} [AddCommGroup U]

omit [AddCommGroup U] in
theorem mem_ext {m m' : SlabMem U} (h1 : ∀ i, m.buf i = m'.buf i)
    (h2 : ∀ s j, m.bank s j = m'.bank s j) (h3 : m.calls = m'.calls) : m = m' := by
  cases m; cases m'
  simp only at h1 h2 h3
  congr
  · funext i; exact h1 i
  · funext s j; exact h2 s j

/-- Write a schedule state `s` into slab `L` of the memory `m0`. -/
def embed (d L : ℕ) (m0 : SlabMem U) (s : SchedState U U) (n : ℕ) : SlabMem U where
  buf := Function.update (Function.update m0.buf L s.buf) (L + 1) (s.bank d)
  bank := Function.update m0.bank L (fun j => if j = d then m0.bank L d else s.bank j)
  calls := m0.calls + n

/-- One fold step of the slab-`L` translator, with inner translator `tr`. -/
def stepF (d L : ℕ) (A' : ℕ → U → U → U) (tr : SlabMem U → SlabMem U)
    (m : SlabMem U) (j : ℕ) : SlabMem U :=
  let Y := m.readBank d L (j - 1)
  let m₁ := m.addBank d L j (A' j Y 0 + A' j Y (m.buf L))
  let m₂ := tr m₁
  m₂.addBank d L j (A' j Y (m₂.buf L))

theorem step_embed (d : ℕ) (hd : 2 ≤ d) (L : ℕ) (A' : ℕ → U → U → U) (hv : U) (c : ℕ)
    (tr : SlabMem U → SlabMem U)
    (htr : ∀ m, tr m = { buf := Function.update m.buf L (m.buf L + hv), bank := m.bank,
                         calls := m.calls + c })
    (m0 : SlabMem U) (s : SchedState U U) (n j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    stepF d L A' tr (embed d L m0 s n) j = embed d L m0 (schedStep A' hv j s) (n + c) := by
  have hL : L + 1 ≠ L := by omega
  have hL' : L ≠ L + 1 := by omega
  by_cases hj : j = d
  · subst hj
    have h1 : j - 1 ≠ j := by omega
    apply mem_ext
    · intro i
      by_cases hi : i = L
      · subst hi
        simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL']
      · by_cases hi' : i = L + 1
        · subst hi'
          simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
            add_assoc]
        · simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
            hi, hi']
    · intro s' j'
      by_cases hs : s' = L
      · subst hs
        by_cases hjj : j' = j
        · subst hjj
          simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL']
        · simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
            hjj]
      · simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL', hs]
    · simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
        add_assoc]
  · have h1 : j - 1 ≠ d := by omega
    have hj' : d ≠ j := fun h => hj h.symm
    apply mem_ext
    · intro i
      by_cases hi : i = L
      · subst hi
        simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL', hj,
          hj']
      · by_cases hi' : i = L + 1
        · subst hi'
          simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
            hj, hj']
        · simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
            hi, hi', hj, hj']
    · intro s' j'
      by_cases hs : s' = L
      · subst hs
        by_cases hjj : j' = j
        · subst hjj
          simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
            hj, hj', add_assoc]
        · by_cases hjd' : j' = d
          · subst hjd'
            simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
              hj, hj', hjj]
          · simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
              hj, hj', hjj, hjd']
      · simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
          hj, hj', hs]
    · simp [stepF, embed, SlabMem.readBank, SlabMem.addBank, htr, schedStep, h1, hL, hL',
        hj, hj', add_assoc]

theorem fold_embed (d : ℕ) (hd : 2 ≤ d) (L : ℕ) (A' : ℕ → U → U → U) (hv : U) (c : ℕ)
    (tr : SlabMem U → SlabMem U)
    (htr : ∀ m, tr m = { buf := Function.update m.buf L (m.buf L + hv), bank := m.bank,
                         calls := m.calls + c })
    (m0 : SlabMem U) :
    ∀ (levels : List ℕ), (∀ j ∈ levels, 1 ≤ j ∧ j ≤ d) → ∀ (s : SchedState U U) (n : ℕ),
      levels.foldl (stepF d L A' tr) (embed d L m0 s n) =
        embed d L m0 (runLevels A' hv levels s) (n + levels.length * c) := by
  intro levels
  induction levels with
  | nil => intro _ s n; simp [runLevels]
  | cons j l ih =>
    intro hl s n
    rw [List.foldl_cons,
      step_embed d hd L A' hv c tr htr m0 s n j (hl j (by simp)).1 (hl j (by simp)).2,
      ih (fun k hk => hl k (by simp [hk]))]
    have e : n + c + l.length * c = n + (j :: l).length * c := by
      simp only [List.length_cons]; ring
    rw [e]; rfl

theorem mem_levels (d j : ℕ) (hj : j ∈ fullSchedule d) : 1 ≤ j ∧ j ≤ d := by
  simp only [fullSchedule, passLevels, List.mem_append, List.mem_map, List.mem_range] at hj
  rcases hj with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega

end CatalyticNC2.Sol_slab_recursion

open CatalyticNC2.Sol_slab_recursion in
theorem solution {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    (d : ℕ) (hd : 2 ≤ d) (A : ℕ → ℕ → U → U → U) (T : ℕ → ℕ → U → U) (h0 : U)
    (hbase : ∀ ℓ, 1 ≤ ℓ → ∀ (Y v : U), A ℓ 1 Y v = T ℓ 1 v)
    (haff : ∀ ℓ, 1 ≤ ℓ → ∀ (j : ℕ) (Y r v : U),
      A ℓ j Y v = A ℓ j Y 0 + A ℓ j Y r + A ℓ j Y (r + v))
    (hpivot : ∀ ℓ, 1 ≤ ℓ → ∀ j, 2 ≤ j → ∀ (Y v : U),
      A ℓ j Y v + A ℓ j (Y + T ℓ (j - 1) v) v = T ℓ j v)
    (ℓ : ℕ) (m : SlabMem U) :
    translate d A h0 ℓ m =
      { buf := Function.update m.buf (ℓ + 1) (m.buf (ℓ + 1) + slabVector d T h0 ℓ)
        bank := m.bank
        calls := m.calls + (4 * d - 4) ^ ℓ } := by
  induction ℓ generalizing m with
  | zero => simp [CatalyticNC2.translate, slabVector]
  | succ ℓ ih =>
    have hunf : translate d A h0 (ℓ + 1) m =
        (fullSchedule d).foldl (stepF d (ℓ + 1) (A (ℓ + 1)) (translate d A h0 ℓ)) m := by
      rw [CatalyticNC2.translate]; rfl
    obtain ⟨r1, r2, r3, r4⟩ := schedule_restores (A (ℓ + 1)) (T (ℓ + 1)) d hd
      (hbase (ℓ + 1) (by omega)) (haff (ℓ + 1) (by omega)) (hpivot (ℓ + 1) (by omega))
      (slabVector d T h0 ℓ)
      ⟨m.buf (ℓ + 1), fun j => if j = d then m.buf (ℓ + 1 + 1) else m.bank (ℓ + 1) j⟩
    have hm : m = embed d (ℓ + 1) m
        ⟨m.buf (ℓ + 1), fun j => if j = d then m.buf (ℓ + 1 + 1) else m.bank (ℓ + 1) j⟩ 0 := by
      apply mem_ext
      · intro i
        simp [embed]
      · intro s j
        by_cases hs : s = ℓ + 1
        · subst hs
          by_cases hj : j = d <;> simp [embed, hj]
        · simp [embed, hs]
      · simp [embed]
    have key := fold_embed d hd (ℓ + 1) (A (ℓ + 1)) (slabVector d T h0 ℓ) ((4 * d - 4) ^ ℓ)
      (translate d A h0 ℓ) ih m (fullSchedule d) (mem_levels d)
      ⟨m.buf (ℓ + 1), fun j => if j = d then m.buf (ℓ + 1 + 1) else m.bank (ℓ + 1) j⟩ 0
    rw [← hm] at key
    rw [hunf, key]
    apply mem_ext
    · intro i
      simp only [embed, r1, r3]
      by_cases hi : i = ℓ + 1 + 1
      · subst hi; simp [slabVector]
      · by_cases hi' : i = ℓ + 1
        · subst hi'; simp
        · simp [hi, hi']
    · intro s j
      by_cases hs : s = ℓ + 1
      · subst hs
        by_cases hj : j = d
        · simp [embed, hj]
        · simp [embed, hj, r2 j hj]
      · simp [embed, hs]
    · simp only [embed, r4, pow_succ]
      ring
