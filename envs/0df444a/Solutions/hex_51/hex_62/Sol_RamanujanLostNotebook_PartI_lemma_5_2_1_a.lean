-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_5_2_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:21.208016+00:00
-- url     : https://prove2.me/submissions/e1b7871b-be5c-4297-bc4c-916718b0d1e4

import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_8d.hex_37.Def_RamanujanLostNotebook_PartI_ch05_ch05EulerSets
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d9.hex_ff.Def_RamanujanLostNotebook_PartI_ch05_ch05Separated
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_5_2_1_a`

Title: Euler–Minding formula for P.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Lemma 5.2.1, p. 127, eq. (i).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a : ℕ → ℂ) (n : ℕ) (hn : 0 < n) :
    ch05P 0 a (fun _ => 1) n = ∑ s ∈ ch05EulerSets n true, ∏ j ∈ s, a j := by
  classical
  let S (k : ℕ) := ch05EulerSets k true
  let W (s : Finset ℕ) := ∏ j ∈ s, a j
  have memS (k : ℕ) (s : Finset ℕ) :
      s ∈ S k ↔ s ⊆ Finset.Icc 1 k ∧ ch05Separated s ∧ 1 ∈ s := by
    simp only [S, ch05EulerSets, Finset.mem_filter, Finset.mem_powerset, if_pos rfl]
    constructor
    · rintro ⟨h, _, hs, h1⟩
      exact ⟨h, hs, h1⟩
    · rintro ⟨h, hs, h1⟩
      exact ⟨h, ⟨1, h1⟩, hs, h1⟩
  have recS (k : ℕ) :
      S (k+2) = S (k+1) ∪ (S k).image (insert (k+2)) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_image, memS]
    constructor
    · rintro ⟨hs, hsep, h1⟩
      by_cases htop : k+2 ∈ s
      · right
        refine ⟨s.erase (k+2), ⟨?_, ?_, ?_⟩, Finset.insert_erase htop⟩
        · intro i hi
          have hi' := (Finset.mem_erase.mp hi).2
          have hb := Finset.mem_Icc.mp (hs hi')
          have hlt : i < k+2 := by
            have := (Finset.mem_erase.mp hi).1
            omega
          have hh := hsep i hi' (k+2) htop hlt
          exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
        · intro i hi j hj hij
          exact hsep i (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2 hij
        · exact Finset.mem_erase.mpr ⟨by omega, h1⟩
      · left
        refine ⟨?_, hsep, h1⟩
        intro i hi
        have hb := Finset.mem_Icc.mp (hs hi)
        have hne : i ≠ k+2 := fun he => htop (he ▸ hi)
        exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
    · rintro (⟨hs, hsep, h1⟩ | ⟨u, ⟨hu, hsep, h1⟩, rfl⟩)
      · refine ⟨?_, hsep, h1⟩
        intro i hi
        have hb := Finset.mem_Icc.mp (hs hi)
        exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
      · refine ⟨?_, ?_, Finset.mem_insert_of_mem h1⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
          · have hb := Finset.mem_Icc.mp (hu hi)
            exact Finset.mem_Icc.mpr ⟨hb.1, by omega⟩
        · intro i hi j hj hij
          rcases Finset.mem_insert.mp hi with rfl | hi <;>
            rcases Finset.mem_insert.mp hj with rfl | hj
          · omega
          · have hb := Finset.mem_Icc.mp (hu hj)
            omega
          · have hb := Finset.mem_Icc.mp (hu hi)
            omega
          · exact hsep i hi j hj hij
  have absent (k l : ℕ) (hkl : k < l) (s : Finset ℕ) (hs : s ∈ S k) : l ∉ s := by
    intro hl
    have hb := Finset.mem_Icc.mp (((memS k s).mp hs).1 hl)
    omega
  have recW (k : ℕ) :
      (∑ s ∈ S (k+2), W s) =
        (∑ s ∈ S (k+1), W s) + a (k+2) * (∑ s ∈ S k, W s) := by
    rw [recS, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        exact Finset.prod_insert (absent k (k+2) (by omega) s hs)
      · intro s hs u hu he
        have hh := congrArg (fun v : Finset ℕ => v.erase (k+2)) he
        simpa [Finset.erase_insert, absent k (k+2) (by omega) s hs,
          absent k (k+2) (by omega) u hu] using hh
    · apply Finset.disjoint_left.mpr
      intro s hs ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      exact absent (k+1) (k+2) (by omega) _ hs (Finset.mem_insert_self _ _)
  have base0 : S 0 = ∅ := by
    ext s
    simp only [memS, Finset.notMem_empty, iff_false]
    rintro ⟨hs, _, h1⟩
    have := Finset.mem_Icc.mp (hs h1)
    omega
  have base1 : S 1 = {{1}} := by
    ext s
    rw [memS, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, _, h1⟩
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro hi
        have := Finset.mem_Icc.mp (hs hi)
        omega
      · rintro rfl
        exact h1
    · rintro rfl
      simp [ch05Separated]
  have recP (k : ℕ) :
      ch05P 0 a (fun _ => 1) (k+2) =
        ch05P 0 a (fun _ => 1) (k+1) + a (k+2) * ch05P 0 a (fun _ => 1) k := by
    simp [ch05P, ch05Continuants]
  have all (k : ℕ) : ch05P 0 a (fun _ => 1) k = ∑ s ∈ S k, W s := by
    induction k using Nat.twoStepInduction with
    | zero => simp [ch05P, ch05Continuants, base0]
    | one => simp [ch05P, ch05Continuants, base1, W]
    | more k ih ih' => rw [recP, recW, ih, ih']
  exact all n
