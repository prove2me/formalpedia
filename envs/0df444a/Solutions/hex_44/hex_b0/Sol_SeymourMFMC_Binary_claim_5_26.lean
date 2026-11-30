-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:46:19.004718+00:00
-- url     : https://prove2.me/submissions/bda6211c-9cbe-4bb1-b1af-d851cba3d899

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit
import Theorems.hex_f8.hex_94.Thm_SeymourMFMC_Binary_zblock_spec
import Theorems.hex_3f.hex_b7.Thm_SeymourMFMC_Binary_claim_5_15
import Theorems.hex_cc.hex_dd.Thm_SeymourMFMC_Binary_claim_5_24
import Theorems.hex_d6.hex_f6.Thm_SeymourMFMC_Binary_claim_5_25

namespace SeymourMFMC.Binary

section c526
variable {α : Type*} [DecidableEq α]

private lemma c526_card_insert (a : α) (s B : Finset α) (ha : a ∉ s) :
    ((insert a s) ∩ B).card = (s ∩ B).card + (if a ∈ B then 1 else 0) := by
  by_cases h : a ∈ B
  · rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem]
    · simp [h]
    · intro h'; exact ha (Finset.mem_inter.mp h').1
  · rw [Finset.insert_inter_of_notMem h]; simp [h]

private lemma c526_card4 (a b c d : α) (B : Finset α) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (({a, b, c, d} : Finset α) ∩ B).card =
      (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) + (if c ∈ B then 1 else 0) +
        (if d ∈ B then 1 else 0) := by
  rw [c526_card_insert a _ B (by simp [hab, hac, had]),
    c526_card_insert b _ B (by simp [hbc, hbd]),
    c526_card_insert c _ B (by simp [hcd])]
  by_cases h : d ∈ B
  · rw [Finset.singleton_inter_of_mem h]; simp [h]; omega
  · rw [Finset.singleton_inter_of_notMem h]; simp [h]; omega

private lemma c526_blocks_sub {L : Finset (Finset α)} (hL : MinCE L) {Zj : Finset α}
    (hZj : Zj ∈ Zblocks L) : Zj ⊆ Zset L := by
  unfold Zblocks at hZj
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hZj
  exact (zblock_spec L hL z hz).2.1

private lemma c526_zblock_eq {L : Finset (Finset α)} (hL : MinCE L) {Zj : Finset α}
    (hZj : Zj ∈ Zblocks L) {x : α} (hx : x ∈ Zj) : Zblock L x = Zj := by
  unfold Zblocks at hZj
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hZj
  exact (zblock_spec L hL z hz).2.2.1 x hx

private lemma c526_blocks_eq {L : Finset (Finset α)} (hL : MinCE L) {Zi Zk : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZk : Zk ∈ Zblocks L) {x : α} (hxi : x ∈ Zi) (hxk : x ∈ Zk) :
    Zi = Zk := (c526_zblock_eq hL hZi hxi).symm.trans (c526_zblock_eq hL hZk hxk)

private lemma c526_point_sub_zset {L : Finset (Finset α)} (hL : MinCE L) {a : α}
    (ha : a ∈ Zset L) : point L a ⊆ Zset L := by
  intro b hb
  exact (zblock_spec L hL a ha).2.1 (Finset.mem_union_left _ hb)

private lemma c526_point_sub_block {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) {a : α} (ha : a ∈ Zi) : point L a ⊆ Zi := by
  intro b hb
  rw [← c526_zblock_eq hL hZi ha]
  exact Finset.mem_union_left _ hb

private lemma c526_zset_ground {L : Finset (Finset α)} {a : α} (ha : a ∈ Zset L) :
    a ∈ ground L := (Finset.mem_filter.mp ha).1

private lemma c526_ublock_ground {L : Finset (Finset α)} {Zi : Finset α} {a : α}
    (ha : a ∈ Ublock L Zi) : a ∈ ground L ∧ a ∉ Zset L :=
  Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1

/-- NP1: an element of `Z` and an element outside `Z` are not parallel. -/
private lemma c526_np1 {L : Finset (Finset α)} (hL : MinCE L) {a b : α} (ha : a ∈ Zset L)
    (hb : b ∉ Zset L) : b ∉ point L a :=
  fun h => hb (c526_point_sub_zset hL ha h)

private lemma c526_np1' {L : Finset (Finset α)} (hL : MinCE L) {a b : α} (ha : a ∈ ground L)
    (ha' : a ∉ Zset L) (hb : b ∈ Zset L) : b ∉ point L a := fun h =>
  ha' (c526_point_sub_zset hL hb (mem_point_comm hL.clutter hL.binary ha h))

private lemma c526_np2 {L : Finset (Finset α)} (hL : MinCE L) {Zi Zk : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZk : Zk ∈ Zblocks L) (hik : Zi ≠ Zk) {a b : α} (ha : a ∈ Zi)
    (hb : b ∈ Zk) : b ∉ point L a := fun h =>
  hik (c526_blocks_eq hL hZi hZk (c526_point_sub_block hL hZi ha h) hb)

/-- Parallel elements outside `Z` lie in the same `Uᵢ`. -/
private lemma c526_ublock_point {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    {a b : α} (ha : a ∈ Ublock L Zi) (hb : b ∈ point L a) : b ∈ Ublock L Zi := by
  obtain ⟨hag, haZ⟩ := c526_ublock_ground ha
  obtain ⟨hbg, hiff⟩ := (mem_point_iff hL.clutter hL.binary hag).mp hb
  have hbZ : b ∉ Zset L := fun hbZ =>
    haZ (c526_point_sub_zset hL hbZ (mem_point_comm hL.clutter hL.binary hag hb))
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbg, hbZ⟩, ?_⟩
  rw [← (Finset.mem_filter.mp ha).2]
  apply Finset.filter_congr
  intro z hz
  have hzpa : a ∉ point L z := c526_np1 hL hz haZ
  have hzpb : b ∉ point L z := c526_np1 hL hz hbZ
  constructor
  · rintro ⟨h1, _, h3, _⟩
    exact ⟨h1, hag, fun B hB hzB => (hiff B (mem_mb.mp hB).1).mpr (h3 B hB hzB), hzpa⟩
  · rintro ⟨h1, _, h3, _⟩
    exact ⟨h1, hbg, fun B hB hzB => (hiff B (mem_mb.mp hB).1).mp (h3 B hB hzB), hzpb⟩

private lemma c526_np3 {L : Finset (Finset α)} (hL : MinCE L) {Zi Zk : Finset α}
    (hik : Zi ≠ Zk) {a b : α} (ha : a ∈ Ublock L Zi) (hb : b ∈ Ublock L Zk) :
    b ∉ point L a := fun h => by
  have h1 := (Finset.mem_filter.mp (c526_ublock_point hL ha h)).2
  have h2 := (Finset.mem_filter.mp hb).2
  exact hik (h1.symm.trans h2)

end c526

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj Zk : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hZk : Zk ∈ Zblocks L)
    (hij : Zi ≠ Zj) (hjk : Zj ≠ Zk) (hik : Zi ≠ Zk)
    (u v w : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (hw : w ∈ Ustar L Zk)
    (huv : Imp L Zi u v) (hvu : Imp L Zj v u) (hvw : Imp L Zj v w) (hwv : Imp L Zk w v) :
    Imp L Zi u w ∧ Imp L Zk w u := by
  have hcl := hL.clutter
  have hbin := hL.binary
  have huU : u ∈ Ublock L Zi := (Finset.mem_filter.mp hu).1
  have hvU : v ∈ Ublock L Zj := (Finset.mem_filter.mp hv).1
  have hwU : w ∈ Ublock L Zk := (Finset.mem_filter.mp hw).1
  obtain ⟨hug, huZ⟩ := c526_ublock_ground huU
  obtain ⟨hvg, hvZ⟩ := c526_ublock_ground hvU
  obtain ⟨hwg, hwZ⟩ := c526_ublock_ground hwU
  have sI := c526_blocks_sub hL hZi
  have sJ := c526_blocks_sub hL hZj
  have sK := c526_blocks_sub hL hZk
  -- distinctness helper from non-parallelism
  have ne_of_np : ∀ a b : α, b ∉ point L a → a ≠ b := by
    rintro a b h rfl; exact h (mem_point_self L a)
  -- membership indicator
  obtain ⟨xi, hxi, xj, hxj, hC1⟩ := claim_5_24 L hL Zi Zj hZi hZj hij u v hu hv huv hvu
  obtain ⟨xj', hxj', xk, hxk, hC2⟩ := claim_5_24 L hL Zj Zk hZj hZk hjk v w hv hw hvw hwv
  -- distinctness facts for C1 = {xi,u,xj,v}
  have d1 : xi ≠ u := ne_of_np _ _ (c526_np1 hL (sI hxi) huZ)
  have d2 : xi ≠ xj := ne_of_np _ _ (c526_np2 hL hZi hZj hij hxi hxj)
  have d3 : xi ≠ v := ne_of_np _ _ (c526_np1 hL (sI hxi) hvZ)
  have d4 : u ≠ xj := ne_of_np _ _ (c526_np1' hL hug huZ (sJ hxj))
  have d5 : u ≠ v := ne_of_np _ _ (c526_np3 hL hij huU hvU)
  have d6 : xj ≠ v := ne_of_np _ _ (c526_np1 hL (sJ hxj) hvZ)
  -- for C2 = {xj',v,xk,w}
  have e1 : xj' ≠ v := ne_of_np _ _ (c526_np1 hL (sJ hxj') hvZ)
  have e2 : xj' ≠ xk := ne_of_np _ _ (c526_np2 hL hZj hZk hjk hxj' hxk)
  have e3 : xj' ≠ w := ne_of_np _ _ (c526_np1 hL (sJ hxj') hwZ)
  have e4 : v ≠ xk := ne_of_np _ _ (c526_np1' hL hvg hvZ (sK hxk))
  have e5 : v ≠ w := ne_of_np _ _ (c526_np3 hL hjk hvU hwU)
  have e6 : xk ≠ w := ne_of_np _ _ (c526_np1 hL (sK hxk) hwZ)
  -- Find x' ∈ Zk such that {xi,u,x',w} is a cycle.
  have hfind : ∃ x' ∈ Zk, ∀ B ∈ blocker L,
      ((if xi ∈ B then 1 else 0) + (if u ∈ B then 1 else 0) + (if x' ∈ B then 1 else 0) +
        (if w ∈ B then 1 else 0)) % 2 = 0 := by
    have hev1 : ∀ B ∈ blocker L, ((if xi ∈ B then 1 else 0) + (if u ∈ B then 1 else 0) +
        (if xj ∈ B then 1 else 0) + (if v ∈ B then 1 else 0)) % 2 = 0 := by
      intro B hB
      have h := hC1.2.1.2 B hB
      rw [c526_card4 _ _ _ _ B d1 d2 d3 d4 d5 d6] at h
      exact Nat.even_iff.mp h
    have hev2 : ∀ B ∈ blocker L, ((if xj' ∈ B then 1 else 0) + (if v ∈ B then 1 else 0) +
        (if xk ∈ B then 1 else 0) + (if w ∈ B then 1 else 0)) % 2 = 0 := by
      intro B hB
      have h := hC2.2.1.2 B hB
      rw [c526_card4 _ _ _ _ B e1 e2 e3 e4 e5 e6] at h
      exact Nat.even_iff.mp h
    by_cases hpj : xj' ∈ point L xj
    · refine ⟨xk, hxk, fun B hB => ?_⟩
      have hiff := ((mem_point_iff hcl hbin (c526_zset_ground (sJ hxj))).mp hpj).2 B hB
      have h1 := hev1 B hB
      have h2 := hev2 B hB
      have hf : (if xj ∈ B then 1 else 0 : ℕ) = if xj' ∈ B then 1 else 0 := by
        by_cases h : xj ∈ B
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
      omega
    · -- choose yk ∈ Zk in the other point of Zk
      have hZk' := hZk
      unfold Zblocks at hZk'
      obtain ⟨z, hz, hzk⟩ := Finset.mem_image.mp hZk'
      obtain ⟨⟨y, _, _, _, hblk, hdisj, _⟩, _⟩ := zblock_spec L hL z hz
      have hxk' : xk ∈ point L z ∪ point L y := by rw [← hblk, hzk]; exact hxk
      have hzg : z ∈ ground L := c526_zset_ground hz
      have hyk : ∃ yk ∈ Zk, yk ∉ point L xk := by
        rcases Finset.mem_union.mp hxk' with h | h
        · refine ⟨y, ?_, ?_⟩
          · rw [← hzk, hblk]; exact Finset.mem_union_right _ (mem_point_self L y)
          · rw [point_eq_of_mem hcl hbin hzg h]
            exact Finset.disjoint_right.mp hdisj (mem_point_self L y)
        · refine ⟨z, ?_, ?_⟩
          · rw [← hzk, hblk]; exact Finset.mem_union_left _ (mem_point_self L z)
          · have hyg : y ∈ ground L := by
              have : y ∈ Zblock L z := by rw [hblk]; exact Finset.mem_union_right _ (mem_point_self L y)
              rw [hzk] at this; exact c526_zset_ground (sK this)
            rw [point_eq_of_mem hcl hbin hyg h]
            exact Finset.disjoint_left.mp hdisj (mem_point_self L z)
      obtain ⟨yk, hykZ, hykp⟩ := hyk
      have hC3 := claim_5_15 L hL Zj Zk hZj hZk hjk xj xj' xk yk hxj hxj' hpj hxk hykZ hykp
      have f1 : xj ≠ xj' := ne_of_np _ _ hpj
      have f2 : xj ≠ xk := ne_of_np _ _ (c526_np2 hL hZj hZk hjk hxj hxk)
      have f3 : xj ≠ yk := ne_of_np _ _ (c526_np2 hL hZj hZk hjk hxj hykZ)
      have f4 : xj' ≠ xk := e2
      have f5 : xj' ≠ yk := ne_of_np _ _ (c526_np2 hL hZj hZk hjk hxj' hykZ)
      have f6 : xk ≠ yk := ne_of_np _ _ hykp
      refine ⟨yk, hykZ, fun B hB => ?_⟩
      have h1 := hev1 B hB
      have h2 := hev2 B hB
      have h3 := hC3.2.1.2 B hB
      rw [c526_card4 _ _ _ _ B f1 f2 f3 f4 f5 f6] at h3
      have h3' := Nat.even_iff.mp h3
      omega
  obtain ⟨x', hx'Z, hpar⟩ := hfind
  -- {xi, u, x', w} is a circuit
  have g1 : x' ∉ point L xi := c526_np2 hL hZi hZk hik hxi hx'Z
  have g2 : u ∉ point L xi := c526_np1 hL (sI hxi) huZ
  have g3 : w ∉ point L xi := c526_np1 hL (sI hxi) hwZ
  have g4 : u ∉ point L x' := c526_np1 hL (sK hx'Z) huZ
  have g5 : w ∉ point L x' := c526_np1 hL (sK hx'Z) hwZ
  have g6 : w ∉ point L u := c526_np3 hL hik huU hwU
  have g1' : xi ∉ point L x' := c526_np2 hL hZk hZi (Ne.symm hik) hx'Z hxi
  have g2' : xi ∉ point L u := c526_np1' hL hug huZ (sI hxi)
  have g3' : xi ∉ point L w := c526_np1' hL hwg hwZ (sI hxi)
  have g4' : x' ∉ point L u := c526_np1' hL hug huZ (sK hx'Z)
  have g5' : x' ∉ point L w := c526_np1' hL hwg hwZ (sK hx'Z)
  have g6' : u ∉ point L w := c526_np3 hL (Ne.symm hik) hwU huU
  have h1 : xi ≠ u := ne_of_np _ _ g2
  have h2 : xi ≠ x' := ne_of_np _ _ g1
  have h3 : xi ≠ w := ne_of_np _ _ g3
  have h4 : u ≠ x' := ne_of_np _ _ g4'
  have h5 : u ≠ w := ne_of_np _ _ g6
  have h6 : x' ≠ w := ne_of_np _ _ g5
  have hcyc : IsCycle L {xi, u, x', w} := by
    refine ⟨?_, fun B hB => ?_⟩
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact c526_zset_ground (sI hxi)
      · exact hug
      · exact c526_zset_ground (sK hx'Z)
      · exact hwg
    · rw [c526_card4 _ _ _ _ B h1 h2 h3 h4 h5 h6]
      exact Nat.even_iff.mpr (hpar B hB)
  have hcirc : IsCircuit L {xi, u, x', w} := by
    refine isCircuit_of_isCycle_small hcl hbin hcyc ⟨xi, by simp⟩ ?_ ?_
    · exact le_trans (Finset.card_le_four) (by norm_num)
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hab | assumption
  have := claim_5_25 L hL Zi Zk hZi hZk hik u w xi x' hu hw hxi hx'Z
  -- reorder {xi,u,x',w}
  exact this hcirc

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj Zk : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hZk : Zk ∈ Zblocks L)
    (hij : Zi ≠ Zj) (hjk : Zj ≠ Zk) (hik : Zi ≠ Zk)
    (u v w : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (hw : w ∈ Ustar L Zk)
    (huv : Imp L Zi u v) (hvu : Imp L Zj v u) (hvw : Imp L Zj v w) (hwv : Imp L Zk w v) :
    Imp L Zi u w ∧ Imp L Zk w u := by
  exact SeymourMFMC.Binary.solution_inner L hL Zi Zj Zk hZi hZj hZk hij hjk hik u v w hu hv hw huv hvu hvw hwv
