-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:00:21.503447+00:00
-- url     : https://prove2.me/submissions/e92f63cc-8949-41b3-81c2-d8c20722ce8a

import Mathlib
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Theorems.hex_3d.hex_c3.Thm_SeymourMFMC_Binary_claim_5_18
import Theorems.hex_f8.hex_94.Thm_SeymourMFMC_Binary_zblock_spec
import Theorems.hex_a6.hex_aa.Thm_SeymourMFMC_Binary_exists_initial_member

namespace SeymourMFMC.Binary

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi : Finset α) (hZi : Zi ∈ Zblocks L) :
    ∀ B ∈ blocker L, (B ∩ (Zset L ∪ Ustar L Zi)).Nonempty := by
  obtain ⟨-, -, hcl, hbin1, hMen, hcrit, hinit⟩ := claim_5_18 L hL Zi hZi
  have hZi' := hZi
  unfold Zblocks at hZi'
  obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp hZi'
  intro B hB
  by_cases hd : Disjoint B (Zblock L z)
  · have hB1 : B ∈ blocker (contraction L (Zblock L z)) :=
      mem_blocker_contraction.mpr ⟨hB, hd⟩
    have hnt : IsNontrivial (contraction L (Zblock L z)) := by
      refine ⟨?_, ?_⟩
      · intro h0
        rw [h0] at hB1
        have hBe : B = ∅ := by
          have := blocker_subset_ground hB1
          simp only [ground, Finset.sup_empty] at this
          exact Finset.subset_empty.mp this
        have hzG : z ∈ ground L := Finset.filter_subset _ _ hzZ
        obtain ⟨A, hA, -⟩ := mem_ground.mp hzG
        have := blocker_meets hB hA
        rw [hBe, Finset.inter_empty] at this
        exact Finset.not_nonempty_empty this
      · intro h1
        have hemp := (blocker_eq_empty_iff hcl).mpr h1
        rw [hemp] at hB1
        exact Finset.notMem_empty _ hB1
    obtain ⟨A, hA, hAinit⟩ := exists_initial_member _ hcl hbin1 hMen hcrit hnt
    obtain ⟨u, hu⟩ := blocker_meets hB1 hA
    rw [Finset.mem_inter] at hu
    have hui := hAinit u hu.1
    refine ⟨u, Finset.mem_inter.mpr ⟨hu.2, ?_⟩⟩
    rcases Finset.mem_union.mp (hinit u hui) with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hui⟩)
  · obtain ⟨u, huB, huZ⟩ := Finset.not_disjoint_iff.mp hd
    exact ⟨u, Finset.mem_inter.mpr ⟨huB, Finset.mem_union_left _
      ((zblock_spec L hL z hzZ).2.1 huZ)⟩⟩

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi : Finset α) (hZi : Zi ∈ Zblocks L) :
    ∀ B ∈ blocker L, (B ∩ (Zset L ∪ Ustar L Zi)).Nonempty := by
  exact SeymourMFMC.Binary.solution_inner L hL Zi hZi
