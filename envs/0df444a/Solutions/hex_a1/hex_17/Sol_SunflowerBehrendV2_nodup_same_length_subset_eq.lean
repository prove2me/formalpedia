-- Prove2me | solution 1 for SunflowerBehrendV2.nodup_same_length_subset_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:55:08.451076+00:00
-- url     : https://prove2.me/submissions/fbc94537-3409-4e4a-aea8-ad17f5f4c696

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE
import Theorems.hex_05.hex_c0.Thm_SunflowerBehrendV2_nodup_subset_length_le

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {A B : List Nat} (hA : NoDup A) (_hB : NoDup B)
    (hlen : A.length = B.length) (hsub : ∀ x ∈ A, x ∈ B) : setEq A B := by
  intro x
  constructor
  · exact hsub x
  · intro hxB
    by_cases hxA : x ∈ A
    · exact hxA
    · have hA' : NoDup (x :: A) := ⟨hxA, hA⟩
      have hsub' : ∀ y ∈ x :: A, y ∈ B := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hA_mem
        · exact hxB
        · exact hsub y hA_mem
      have hle := nodup_subset_length_le hA' hsub'
      simp only [List.length_cons] at hle
      omega
