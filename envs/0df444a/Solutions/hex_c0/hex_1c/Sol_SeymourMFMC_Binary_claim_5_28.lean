-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:43:42.533841+00:00
-- url     : https://prove2.me/submissions/db95cfb2-ce0a-4349-a48d-40d04a91b027

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit
import Theorems.hex_3d.hex_c3.Thm_SeymourMFMC_Binary_claim_5_18
import Theorems.hex_f8.hex_94.Thm_SeymourMFMC_Binary_zblock_spec
import Theorems.hex_ca.hex_da.Thm_SeymourMFMC_Binary_noninitial_circuit

namespace SeymourMFMC.Binary

private lemma c528_zblocks_sub {α : Type*} [DecidableEq α] {L : Finset (Finset α)}
    (hL : MinCE L) {Zj : Finset α} (hZj : Zj ∈ Zblocks L) : Zj ⊆ Zset L := by
  unfold Zblocks at hZj
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hZj
  exact (zblock_spec L hL z hz).2.1

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u : α) (hu : u ∈ Ustar L Zi) (B : Finset α) (hB : B ∈ blocker L) (huB : u ∈ B)
    (hBZ : Disjoint B (Zset L)) :
    ∃ v ∈ B ∩ Ustar L Zj, Imp L Zj v u := by
  obtain ⟨hgr, htau, hcl, hbin, hM, hcrit, hinit⟩ := claim_5_18 L hL Zj hZj
  have hZjZ := c528_zblocks_sub hL hZj
  have huU : u ∈ Ublock L Zi := (Finset.mem_filter.mp hu).1
  have huU' := Finset.mem_filter.mp huU
  have hu_g : u ∈ ground L := (Finset.mem_sdiff.mp huU'.1).1
  have hu_nZ : u ∉ Zset L := (Finset.mem_sdiff.mp huU'.1).2
  have hu_gj : u ∈ ground (contraction L Zj) := by
    rw [hgr]; exact Finset.mem_sdiff.mpr ⟨hu_g, fun h => hu_nZ (hZjZ h)⟩
  have hu_ni : ¬ IsInitial (contraction L Zj) u := by
    intro hi
    rcases Finset.mem_union.mp (hinit u hi) with h | h
    · exact hu_nZ h
    · exact hij (huU'.2.symm.trans (Finset.mem_filter.mp h).2)
  obtain ⟨C, hC, huC, hCinit, _, _, hCmb⟩ :=
    noninitial_circuit (contraction L Zj) hcl hbin hM hcrit u hu_gj hu_ni
  have hBdj : Disjoint B Zj :=
    Finset.disjoint_of_subset_right hZjZ hBZ
  have hBj : B ∈ blocker (contraction L Zj) := mem_blocker_contraction.mpr ⟨hB, hBdj⟩
  have hev := hC.2.1.2 B hBj
  have hcard_pos : 0 < (C ∩ B).card := Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨huC, huB⟩⟩
  have hcard2 : 1 < (C ∩ B).card := by
    rcases hev with ⟨k, hk⟩; omega
  obtain ⟨v, hvCB, hvu⟩ := Finset.exists_mem_ne hcard2 u
  have hvC := (Finset.mem_inter.mp hvCB).1
  have hvB := (Finset.mem_inter.mp hvCB).2
  have hvinit : IsInitial (contraction L Zj) v := hCinit v (Finset.mem_erase.mpr ⟨hvu, hvC⟩)
  have hvU : v ∈ Ublock L Zj := by
    rcases Finset.mem_union.mp (hinit v hvinit) with h | h
    · exact absurd h (Finset.disjoint_left.mp hBZ hvB)
    · exact h
  have hvS : v ∈ Ustar L Zj := Finset.mem_filter.mpr ⟨hvU, hvinit⟩
  refine ⟨v, Finset.mem_inter.mpr ⟨hvB, hvS⟩, ?_⟩
  rintro ⟨B', hB'mb, hvB', huB', hB'dj⟩
  have hB'm := mem_mb.mp hB'mb
  have hB'j : B' ∈ blocker (contraction L Zj) := mem_blocker_contraction.mpr ⟨hB'm.1, hB'dj⟩
  have hB'mbj : B' ∈ mb (contraction L Zj) := mem_mb.mpr ⟨hB'j, by rw [htau]; exact hB'm.2⟩
  have hle := hCmb B' hB'mbj
  have hev' := hC.2.1.2 B' hB'j
  have hsub : C ∩ B' ⊆ B' ∩ C.erase u := by
    intro a ha
    have ha' := Finset.mem_inter.mp ha
    refine Finset.mem_inter.mpr ⟨ha'.2, Finset.mem_erase.mpr ⟨?_, ha'.1⟩⟩
    rintro rfl; exact huB' ha'.2
  have hle2 := le_trans (Finset.card_le_card hsub) hle
  have hpos : 0 < (C ∩ B').card := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvC, hvB'⟩⟩
  rcases hev' with ⟨k, hk⟩; omega

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u : α) (hu : u ∈ Ustar L Zi) (B : Finset α) (hB : B ∈ blocker L) (huB : u ∈ B)
    (hBZ : Disjoint B (Zset L)) :
    ∃ v ∈ B ∩ Ustar L Zj, Imp L Zj v u := by
  exact SeymourMFMC.Binary.solution_inner L hL Zi Zj hZi hZj hij u hu B hB huB hBZ
