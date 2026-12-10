-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_5_2_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:23.636522+00:00
-- url     : https://prove2.me/submissions/69c4b037-3a6e-4b4c-915b-071905918f91

import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_8d.hex_37.Def_RamanujanLostNotebook_PartI_ch05_ch05EulerSets
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_5_2_1_b`

Title: Euler–Minding formula for Q.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Lemma 5.2.1, p. 127, eq. (ii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
private noncomputable def qSets (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Icc 2 n).powerset.filter ch05Separated

private theorem mem_qSets (n : ℕ) (s : Finset ℕ) :
    s ∈ qSets n ↔ (∀ i ∈ s, 2 ≤ i ∧ i ≤ n) ∧ ch05Separated s := by
  classical
  simp [qSets, Finset.subset_iff]

private noncomputable def qSum (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ s ∈ qSets n, ∏ j ∈ s, a j

private theorem qSum_step (a : ℕ → ℂ) (n : ℕ) :
    qSum a (n+2) = qSum a (n+1) + a (n+2) * qSum a n := by
  classical
  let f : Finset ℕ → Finset ℕ := fun s => insert (n+2) s
  have hf (s : Finset ℕ) (hs : s ∈ qSets n) : n+2 ∉ s := by
    intro hm
    have := ((mem_qSets n s).mp hs).1 _ hm
    omega
  have hsplit : qSets (n+2) = qSets (n+1) ∪ (qSets n).image f := by
    ext s
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hs
      obtain ⟨hb, hsep⟩ := (mem_qSets _ _).mp hs
      by_cases hm : n+2 ∈ s
      · right
        refine ⟨s.erase (n+2), (mem_qSets _ _).mpr ⟨?_, ?_⟩, ?_⟩
        · intro i hi
          have hi' := Finset.mem_erase.mp hi
          have hh := hb i hi'.2
          have hh' := hsep i hi'.2 (n+2) hm (by omega)
          omega
        · intro i hi j hj hij
          exact hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
        · exact Finset.insert_erase hm
      · left
        refine (mem_qSets _ _).mpr ⟨?_, hsep⟩
        intro i hi
        have hh := hb i hi
        have hne : i ≠ n+2 := fun he => hm (he ▸ hi)
        omega
    · rintro (hs | ⟨u, hu, rfl⟩)
      · obtain ⟨hb, hsep⟩ := (mem_qSets _ _).mp hs
        refine (mem_qSets _ _).mpr ⟨?_, hsep⟩
        intro i hi
        have := hb i hi
        omega
      · obtain ⟨hb, hsep⟩ := (mem_qSets _ _).mp hu
        refine (mem_qSets _ _).mpr ⟨?_, ?_⟩
        · intro i hi
          change i ∈ insert (n+2) u at hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · omega
          · have := hb i hi
            omega
        · intro i hi j hj hij
          change i ∈ insert (n+2) u at hi
          change j ∈ insert (n+2) u at hj
          rcases Finset.mem_insert.mp hi with rfl | hi
          · rcases Finset.mem_insert.mp hj with rfl | hj
            · omega
            · have := hb j hj
              omega
          · rcases Finset.mem_insert.mp hj with rfl | hj
            · have := hb i hi
              omega
            · exact hsep i hi j hj hij
  have hd : Disjoint (qSets (n+1)) ((qSets n).image f) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    have hh := ((mem_qSets _ _).mp hs).1 (n+2) (by simp [f])
    omega
  unfold qSum
  rw [hsplit, Finset.sum_union hd, Finset.mul_sum]
  congr 1
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro s hs
    exact Finset.prod_insert (hf s hs)
  · intro s hs t ht he
    have hh := congrArg (fun u : Finset ℕ => u.erase (n+2)) he
    simpa [f, hf s hs, hf t ht] using hh

private theorem qSets_small (n : ℕ) (hn : n ≤ 1) : qSets n = {∅} := by
  classical
  ext s
  rw [mem_qSets, Finset.mem_singleton]
  constructor
  · rintro ⟨hb, _⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := hb i hi
    omega
  · rintro rfl
    simp [ch05Separated]

private theorem qSum_eq (a : ℕ → ℂ) (n : ℕ) :
    ch05Q 0 a (fun _ => 1) n = qSum a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ch05Q, ch05Continuants, qSum, qSets_small 0 (by decide)]
  | one => simp [ch05Q, ch05Continuants, qSum, qSets_small 1 (by decide)]
  | more n ih ih' =>
    rw [qSum_step, ← ih, ← ih']
    simp [ch05Q, ch05Continuants, Nat.add_assoc]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a : ℕ → ℂ) (n : ℕ) (hn : 0 < n) :
    ch05Q 0 a (fun _ => 1) n = 1 + ∑ s ∈ ch05EulerSets n false, ∏ j ∈ s, a j := by
  classical
  rw [qSum_eq]
  have he : qSets n = insert ∅ (ch05EulerSets n false) := by
    ext s
    rw [mem_qSets, Finset.mem_insert]
    simp only [ch05EulerSets, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_Icc, Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨hb, hsep⟩
      by_cases hs : s = ∅
      · exact Or.inl hs
      · right
        refine ⟨?_, Finset.nonempty_iff_ne_empty.mpr hs, hsep, ?_⟩
        · intro i hi
          have := hb i hi
          omega
        · intro hi
          have := hb 1 hi
          omega
    · rintro (rfl | ⟨hb, _, hsep, hnot⟩)
      · simp [ch05Separated]
      · refine ⟨?_, hsep⟩
        intro i hi
        have := hb hi
        have hne : i ≠ 1 := fun hh => hnot (hh ▸ hi)
        omega
  unfold qSum
  rw [he, Finset.sum_insert]
  · simp
  · simp [ch05EulerSets]
