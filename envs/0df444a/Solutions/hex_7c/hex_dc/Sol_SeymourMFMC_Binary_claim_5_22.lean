-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:34:57.136424+00:00
-- url     : https://prove2.me/submissions/82073bb1-f9a7-4630-8cd3-08cf1f4b6300

import Mathlib
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Theorems.hex_f8.hex_94.Thm_SeymourMFMC_Binary_zblock_spec
import Theorems.hex_d5.hex_b5.Thm_SeymourMFMC_Binary_claim_5_11
import Theorems.hex_88.hex_76.Thm_SeymourMFMC_Binary_claim_5_12
import Theorems.hex_b3.hex_d4.Thm_SeymourMFMC_Binary_claim_5_13
import Theorems.hex_3d.hex_c3.Thm_SeymourMFMC_Binary_claim_5_18

namespace SeymourMFMC.Binary

variable {α : Type*} [DecidableEq α]

private lemma sE_zset_ground {L : Finset (Finset α)} {z : α} (hz : z ∈ Zset L) :
    z ∈ ground L := (Finset.mem_filter.mp hz).1

private lemma sE_blk_of_mem {L : Finset (Finset α)} {Zi : Finset α} (hZi : Zi ∈ Zblocks L) :
    ∃ z ∈ Zset L, Zblock L z = Zi := by
  unfold Zblocks at hZi
  exact Finset.mem_image.mp hZi

private lemma sE_blk_sub {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) : Zi ⊆ Zset L := by
  obtain ⟨z, hz, rfl⟩ := sE_blk_of_mem hZi
  exact (zblock_spec L hL z hz).2.1

private lemma sE_blk_eq {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) {x : α} (hx : x ∈ Zi) : Zblock L x = Zi := by
  obtain ⟨z, hz, rfl⟩ := sE_blk_of_mem hZi
  exact (zblock_spec L hL z hz).2.2.1 x hx

private lemma sE_blk_disj {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) : Disjoint Zi Zj := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact hij ((sE_blk_eq hL hZi hxi).symm.trans (sE_blk_eq hL hZj hxj))

private lemma sE_blk_mb {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) {B : Finset α} (hB : B ∈ mb L) {x : α} (hx : x ∈ Zi)
    (hxB : x ∈ B) : Zi ⊆ B := by
  obtain ⟨z, hz, rfl⟩ := sE_blk_of_mem hZi
  exact (zblock_spec L hL z hz).2.2.2.2 B hB ⟨x, Finset.mem_inter.mpr ⟨hxB, hx⟩⟩

private lemma sE_blk_nonempty {L : Finset (Finset α)} {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) : Zi.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := sE_blk_of_mem hZi
  exact ⟨z, Finset.mem_union_left _ (mem_point_self L z)⟩

private lemma sE_partner {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) {x : α} (hx : x ∈ Zi) :
    ∃ y ∈ Zi, y ∈ Zset L ∧ Arrow L y x ∧ Arrow L x y := by
  have hxZ := sE_blk_sub hL hZi hx
  obtain ⟨⟨y, hyZ, hyx, hxy, hblk, -, -⟩, -⟩ := zblock_spec L hL x hxZ
  refine ⟨y, ?_, hyZ, hyx, hxy⟩
  rw [← sE_blk_eq hL hZi hx, hblk]
  exact Finset.mem_union_right _ (mem_point_self L y)

private lemma sE_point_sub_zset {L : Finset (Finset α)} (hL : MinCE L) {a : α}
    (ha : a ∈ Zset L) : point L a ⊆ Zset L := by
  intro b hb
  exact (zblock_spec L hL a ha).2.1 (Finset.mem_union_left _ hb)

private lemma sE_notpt {L : Finset (Finset α)} (hL : MinCE L) {a b : α}
    (ha : a ∈ Zset L) (hb : b ∉ Zset L) : b ∉ point L a :=
  fun h => hb (sE_point_sub_zset hL ha h)

private lemma sE_U {L : Finset (Finset α)} {Zi : Finset α} {u : α} (hu : u ∈ Ustar L Zi) :
    u ∈ ground L ∧ u ∉ Zset L ∧ (Zset L).filter (fun z => Arrow L z u) = Zi ∧
      IsInitial (contraction L Zi) u := by
  unfold Ustar Ublock at hu
  simp only [Finset.mem_filter, Finset.mem_sdiff] at hu
  exact ⟨hu.1.1.1, hu.1.1.2, hu.1.2, hu.2⟩

private lemma sE_arrow_U {L : Finset (Finset α)} {Zi : Finset α} {u : α}
    (hu : u ∈ Ustar L Zi) {z : α} (hz : z ∈ Zset L) : Arrow L z u ↔ z ∈ Zi := by
  rw [← (sE_U hu).2.2.1, Finset.mem_filter]
  exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩

/-- From `¬ Arrow a b` with `b ∉ ⟨a⟩` obtain a separating member of `mb(L)`. -/
private lemma sE_sep {L : Finset (Finset α)} {a b : α} (ha : a ∈ ground L) (hb : b ∈ ground L)
    (hnb : b ∉ point L a) (hn : ¬ Arrow L a b) : ∃ B ∈ mb L, a ∈ B ∧ b ∉ B := by
  by_contra hcon
  push Not at hcon
  exact hn ⟨ha, hb, hcon, hnb⟩

private lemma sE_U_ne {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) {u v : α}
    (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) : v ∉ point L u := by
  intro hvu
  have hug := (sE_U hu).1
  have hpar := (mem_point_iff hL.clutter hL.binary hug).mp hvu
  apply hij
  ext z
  constructor
  · intro hz
    have hzZ := sE_blk_sub hL hZi hz
    rw [← sE_arrow_U hv hzZ]
    obtain ⟨hzg, -, hmb, -⟩ := (sE_arrow_U hu hzZ).mpr hz
    refine ⟨hzg, hpar.1, fun B hB hzB => ?_, sE_notpt hL hzZ (sE_U hv).2.1⟩
    exact (hpar.2 B (mem_mb.mp hB).1).mp (hmb B hB hzB)
  · intro hz
    have hzZ := sE_blk_sub hL hZj hz
    rw [← sE_arrow_U hu hzZ]
    obtain ⟨hzg, -, hmb, -⟩ := (sE_arrow_U hv hzZ).mpr hz
    refine ⟨hzg, hug, fun B hB hzB => ?_, sE_notpt hL hzZ (sE_U hu).2.1⟩
    exact (hpar.2 B (mem_mb.mp hB).1).mpr (hmb B hB hzB)

omit [DecidableEq α] in
private lemma sE_sum_aux (B : Finset α) (w f g : α → ℕ) (h : ∀ a ∈ B, w a + f a = 1 + g a) :
    ∑ a ∈ B, w a + ∑ a ∈ B, f a = B.card + ∑ a ∈ B, g a := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h, Finset.sum_add_distrib]
  simp

private lemma sE_ind (B : Finset α) (c : α) :
    ∑ a ∈ B, (if a = c then 1 else 0) = if c ∈ B then 1 else 0 :=
  Finset.sum_ite_eq' B c (fun _ => 1)

/-- The weight of (5.20): delete `u`, replicate `xi` and `v`. -/
private def sE_w (u xi v : α) : α → ℕ := fun a => if a = u then 0 else if a = xi ∨ a = v then 2 else 1

private lemma sE_w_sum (B : Finset α) {u xi v : α} (h1 : u ≠ xi) (h2 : u ≠ v) (h3 : xi ≠ v) :
    ∑ a ∈ B, sE_w u xi v a + (if u ∈ B then 1 else 0) =
      B.card + ((if xi ∈ B then 1 else 0) + (if v ∈ B then 1 else 0)) := by
  have h := sE_sum_aux B (sE_w u xi v) (fun a => if a = u then 1 else 0)
    (fun a => (if a = xi then 1 else 0) + (if a = v then 1 else 0)) (by
      intro a _
      unfold sE_w
      by_cases ha : a = u
      · simp [ha, h1, h2]
      · by_cases hb : a = xi
        · simp [hb, h3, h1.symm]
        · by_cases hc : a = v
          · simp [hc, h2.symm, h3.symm]
          · simp [ha, hb, hc])
  rw [Finset.sum_add_distrib, sE_ind, sE_ind, sE_ind] at h
  exact h

/-- (5.20), lower bound: every member of `b(L)` has `w`-weight at least `τ`. -/
private lemma sE_w_ge {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) {u v xi : α}
    (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v) (hxi : xi ∈ Zi) :
    ∀ B ∈ blocker L, tau L ≤ ∑ a ∈ B, sE_w u xi v a := by
  have hxiZ := sE_blk_sub hL hZi hxi
  have h1 : u ≠ xi := fun h => (sE_U hu).2.1 (h ▸ hxiZ)
  have h2 : u ≠ v := fun h => sE_U_ne hL hZi hZj hij hu hv (h ▸ mem_point_self L u)
  have h3 : xi ≠ v := fun h => (sE_U hv).2.1 (h ▸ hxiZ)
  intro B hB
  have hs := sE_w_sum B h1 h2 h3
  have ht := tau_le_card hB
  by_cases huB : u ∈ B
  · rw [if_pos huB] at hs
    by_cases hcard : B.card = tau L
    · have hBmb : B ∈ mb L := mem_mb.mpr ⟨hB, hcard⟩
      by_cases hd : Disjoint B Zi
      · have hvB : v ∈ B := by
          by_contra hvB
          exact huv ⟨B, hBmb, huB, hvB, hd⟩
        rw [if_pos hvB] at hs
        split_ifs at hs <;> omega
      · obtain ⟨z, hzB, hzi⟩ := Finset.not_disjoint_iff.mp hd
        have hxiB : xi ∈ B := sE_blk_mb hL hZi hBmb hzi hzB hxi
        rw [if_pos hxiB] at hs
        split_ifs at hs <;> omega
    · split_ifs at hs <;> omega
  · rw [if_neg huB] at hs
    split_ifs at hs <;> omega

/-- (5.20): the member `B₀`. -/
private lemma sE_B0 {L : Finset (Finset α)} (hL : MinCE L) {Zi : Finset α}
    (hZi : Zi ∈ Zblocks L) {u v xi : α}
    (hu : u ∈ Ustar L Zi) (huv : Imp L Zi u v) (hxi : xi ∈ Zi) :
    ∃ B₀ ∈ mb L, u ∈ B₀ ∧ xi ∉ B₀ ∧ v ∈ B₀ ∧ Disjoint B₀ Zi := by
  have hxiZ := sE_blk_sub hL hZi hxi
  have hug := (sE_U hu).1
  have hnarr : ¬ Arrow L u xi := fun h => (sE_U hu).2.1 (claim_5_12 L hL xi u hxiZ h)
  have hnpt : xi ∉ point L u := by
    intro h
    exact (sE_U hu).2.1 (sE_point_sub_zset hL hxiZ
      (mem_point_comm hL.clutter hL.binary hug h))
  obtain ⟨B₀, hB₀, huB, hxiB⟩ := sE_sep hug (sE_zset_ground hxiZ) hnpt hnarr
  have hd : Disjoint B₀ Zi := by
    rw [Finset.disjoint_left]
    intro z hzB hzi
    exact hxiB (sE_blk_mb hL hZi hB₀ hzi hzB hxi)
  have hvB : v ∈ B₀ := by
    by_contra hvB
    exact huv ⟨B₀, hB₀, huB, hvB, hd⟩
  exact ⟨B₀, hB₀, huB, hxiB, hvB, hd⟩

private lemma sE_tauW {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) {u v xi : α}
    (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v) (hxi : xi ∈ Zi) :
    tauW L (sE_w u xi v) = tau L := by
  have hxiZ := sE_blk_sub hL hZi hxi
  have h1 : u ≠ xi := fun h => (sE_U hu).2.1 (h ▸ hxiZ)
  have h2 : u ≠ v := fun h => sE_U_ne hL hZi hZj hij hu hv (h ▸ mem_point_self L u)
  have h3 : xi ≠ v := fun h => (sE_U hv).2.1 (h ▸ hxiZ)
  obtain ⟨B₀, hB₀, huB, hxiB, hvB, -⟩ := sE_B0 hL hZi hu huv hxi
  obtain ⟨hB₀b, hB₀c⟩ := mem_mb.mp hB₀
  have hs := sE_w_sum B₀ h1 h2 h3
  rw [if_pos huB, if_neg hxiB, if_pos hvB] at hs
  apply le_antisymm
  · have := tauW_le (sE_w u xi v) hB₀b
    omega
  · obtain ⟨B, hB, hBeq⟩ := exists_tauW (sE_w u xi v) ⟨B₀, hB₀b⟩
    rw [← hBeq]
    exact sE_w_ge hL hZi hZj hij hu hv huv hxi B hB

/-- (5.20): every element outside `Zⱼ ∪ {u}` lies in a member of `b(L)` of weight `τ`. -/
private lemma sE_cover {L : Finset (Finset α)} (hL : MinCE L) {Zi Zj : Finset α}
    (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj) {u v xi : α}
    (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v) (hxi : xi ∈ Zi)
    (a : α) (ha : a ∈ ground L) (haj : a ∉ Zj) :
    ∃ B ∈ blocker L, a ∈ B ∧ ∑ x ∈ B, sE_w u xi v x = tau L := by
  have hxiZ := sE_blk_sub hL hZi hxi
  have h1 : u ≠ xi := fun h => (sE_U hu).2.1 (h ▸ hxiZ)
  have h2 : u ≠ v := fun h => sE_U_ne hL hZi hZj hij hu hv (h ▸ mem_point_self L u)
  have h3 : xi ≠ v := fun h => (sE_U hv).2.1 (h ▸ hxiZ)
  have hvg := (sE_U hv).1
  obtain ⟨B₀, hB₀, huB, hxiB, hvB, hd0⟩ := sE_B0 hL hZi hu huv hxi
  obtain ⟨hB₀b, hB₀c⟩ := mem_mb.mp hB₀
  by_cases haB : a ∈ B₀
  · refine ⟨B₀, hB₀b, haB, ?_⟩
    have hs := sE_w_sum B₀ h1 h2 h3
    rw [if_pos huB, if_neg hxiB, if_pos hvB] at hs
    omega
  -- a ∉ B₀ : show ¬ Arrow a v
  have hnpt : v ∉ point L a := by
    intro h
    exact haB (point_subset_of_mem_blocker hL.clutter hL.binary hB₀b hvB
      (mem_point_comm hL.clutter hL.binary ha h))
  have hnarr : ¬ Arrow L a v := by
    intro hav
    by_cases hj : (B₀ ∩ Zj).Nonempty
    · obtain ⟨z0, hz0⟩ := hj
      rw [Finset.mem_inter] at hz0
      have hZjB : Zj ⊆ B₀ := sE_blk_mb hL hZj hB₀ hz0.2 hz0.1
      -- find z ∈ Z \ Zj with z = a or z → a
      have hex : ∃ z ∈ Zset L, z ∉ Zj ∧ (∀ B ∈ mb L, z ∈ B → a ∈ B) := by
        by_cases haZ : a ∈ Zset L
        · exact ⟨a, haZ, haj, fun _ _ h => h⟩
        · obtain ⟨z, hzZ, hza⟩ := claim_5_11 L hL a ha haZ
          refine ⟨z, hzZ, fun hzj => haB (hza.2.2.1 B₀ hB₀ (hZjB hzj)), hza.2.2.1⟩
      obtain ⟨z, hzZ, hzj, hza⟩ := hex
      have hzv : Arrow L z v :=
        ⟨sE_zset_ground hzZ, hvg, fun B hB hzB => hav.2.2.1 B hB (hza B hB hzB),
          sE_notpt hL hzZ (sE_U hv).2.1⟩
      exact hzj ((sE_arrow_U hv hzZ).mp hzv)
    · have hd : Disjoint B₀ Zj := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hj
      obtain ⟨hgr, htau, hcl, hbin, -, -, -⟩ := claim_5_18 L hL Zj hZj
      have hB₀j : B₀ ∈ blocker (contraction L Zj) := mem_blocker_contraction.mpr ⟨hB₀b, hd⟩
      have hvZj : v ∉ Zj := fun h => (sE_U hv).2.1 (sE_blk_sub hL hZj h)
      have hagj : a ∈ ground (contraction L Zj) := by
        rw [hgr]; exact Finset.mem_sdiff.mpr ⟨ha, haj⟩
      have hvgj : v ∈ ground (contraction L Zj) := by
        rw [hgr]; exact Finset.mem_sdiff.mpr ⟨hvg, hvZj⟩
      have hinit := (sE_U hv).2.2.2
      apply hinit.2 a hagj
      refine ⟨hagj, hvgj, fun B hB haB' => ?_, ?_⟩
      · obtain ⟨hBb, hBc⟩ := mem_mb.mp hB
        obtain ⟨hBL, -⟩ := mem_blocker_contraction.mp hBb
        exact hav.2.2.1 B (mem_mb.mpr ⟨hBL, hBc.trans htau⟩) haB'
      · intro hpt
        have := ((mem_point_iff hcl hbin hagj).mp hpt).2 B₀ hB₀j
        exact haB (this.mpr hvB)
  obtain ⟨B₁, hB₁, haB₁, hvB₁⟩ := sE_sep ha hvg hnpt hnarr
  obtain ⟨hB₁b, hB₁c⟩ := mem_mb.mp hB₁
  refine ⟨B₁, hB₁b, haB₁, ?_⟩
  have hs := sE_w_sum B₁ h1 h2 h3
  rw [if_neg hvB₁] at hs
  -- xi ∈ B₁ ↔ u ∈ B₁
  have hiff : xi ∈ B₁ ↔ u ∈ B₁ := by
    constructor
    · intro hx
      exact ((sE_arrow_U hu hxiZ).mpr hxi).2.2.1 B₁ hB₁ hx
    · intro huB₁
      by_contra hx
      have hd : Disjoint B₁ Zi := by
        rw [Finset.disjoint_left]
        intro z hzB hzi
        exact hx (sE_blk_mb hL hZi hB₁ hzi hzB hxi)
      exact huv ⟨B₁, hB₁, huB₁, hvB₁, hd⟩
  by_cases hx : xi ∈ B₁
  · rw [if_pos (hiff.mp hx), if_pos hx] at hs; omega
  · rw [if_neg (fun h => hx (hiff.mpr h)), if_neg hx] at hs; omega

private lemma sE_main22 {L : Finset (Finset α)} (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v xi : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (hxi : xi ∈ Zi) :
    tauW L (sE_w u xi v) = tau L ∧
      ∃ y ∈ Zj, ∀ B ∈ blocker L, y ∈ B → ∑ a ∈ B, sE_w u xi v a ≠ tau L := by
  have htw := sE_tauW hL hZi hZj hij hu hv huv hxi
  refine ⟨htw, ?_⟩
  have hxiZ := sE_blk_sub hL hZi hxi
  have h1 : u ≠ xi := fun h => (sE_U hu).2.1 (h ▸ hxiZ)
  have h2 : u ≠ v := fun h => sE_U_ne hL hZi hZj hij hu hv (h ▸ mem_point_self L u)
  have h3 : xi ≠ v := fun h => (sE_U hv).2.1 (h ▸ hxiZ)
  have hug := (sE_U hu).1
  have hvg := (sE_U hv).1
  have hxig := sE_zset_ground hxiZ
  by_contra hcon
  push Not at hcon
  have hcrit : CritW L (sE_w u xi v) := by
    intro a ha hpos
    rw [htw]
    by_cases haj : a ∈ Zj
    · exact hcon a haj
    · exact sE_cover hL hZi hZj hij hu hv huv hxi a ha haj
  have hsum : (ground L).card < ∑ a ∈ ground L, sE_w u xi v a := by
    have hs := sE_w_sum (ground L) h1 h2 h3
    rw [if_pos hug, if_pos hxig, if_pos hvg] at hs
    omega
  have hp := hL.ground_max _ htw hcrit hsum
  have hpar := parity_of_packsW hL.binary hp hcrit
  rw [htw] at hpar
  obtain ⟨yi, hyi, hyiZ, hyixi, -⟩ := sE_partner hL hZi hxi
  have h13 := claim_5_13 L hL yi xi hyiZ hxiZ hyixi
  obtain ⟨z, hz⟩ := sE_blk_nonempty hZj
  have hzZ := sE_blk_sub hL hZj hz
  have hzi : z ∉ Zi := fun h => Finset.disjoint_left.mp (sE_blk_disj hL hZi hZj hij) h hz
  have hnzu : ¬ Arrow L z u := fun h => hzi ((sE_arrow_U hu hzZ).mp h)
  obtain ⟨B, hB, hzB, huB⟩ :=
    sE_sep (sE_zset_ground hzZ) hug (sE_notpt hL hzZ (sE_U hu).2.1) hnzu
  have hBb := (mem_mb.mp hB).1
  have hvB : v ∈ B := ((sE_arrow_U hv hzZ).mpr hz).2.2.1 B hB hzB
  have hyiB : yi ∉ B := fun h => huB (((sE_arrow_U hu hyiZ).mpr hyi).2.2.1 B hB h)
  have wu : sE_w u xi v u = 0 := by simp [sE_w]
  have wx : sE_w u xi v xi = 2 := by simp [sE_w, h1.symm]
  have wv : sE_w u xi v v = 2 := by simp [sE_w, h2.symm]
  have wo : ∀ a, a ≠ u → a ≠ xi → a ≠ v → sE_w u xi v a = 1 := by
    intro a ha hb hc; simp [sE_w, ha, hb, hc]
  have e1 : B.filter (fun a => Odd (sE_w u xi v a)) = (B.erase xi).erase v := by
    ext a
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase]
    by_cases ha : a = u
    · rw [ha, wu]; simp [huB]
    · by_cases hb : a = xi
      · rw [hb, wx]; simp
      · by_cases hc : a = v
        · rw [hc, wv]; simp
        · rw [wo a ha hb hc]; simp [hb, hc]
  have e2 : B \ {yi, xi} = B.erase xi := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨haB, hne⟩; exact ⟨fun h => hne (Or.inr h), haB⟩
    · rintro ⟨hne, haB⟩
      refine ⟨haB, ?_⟩
      rintro (h | h)
      · exact hyiB (h ▸ haB)
      · exact hne h
  have hA := hpar B hBb
  have hB2 := h13 B hBb
  rw [e1] at hA
  rw [e2] at hB2
  have hvE : v ∈ B.erase xi := Finset.mem_erase.mpr ⟨h3.symm, hvB⟩
  have hc := Finset.card_erase_of_mem hvE
  have hpos : 0 < (B.erase xi).card := Finset.card_pos.mpr ⟨v, hvE⟩
  omega

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v xi : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (hxi : xi ∈ Zi) :
    tauW L (fun a => if a = u then 0 else if a = xi ∨ a = v then 2 else 1) = tau L ∧
      ∃ y ∈ Zj, ∀ B ∈ blocker L, y ∈ B →
        ∑ a ∈ B, (fun a => if a = u then 0 else if a = xi ∨ a = v then 2 else 1) a ≠ tau L :=
  sE_main22 hL Zi Zj hZi hZj hij u v xi hu hv huv hxi

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (u v xi : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (huv : Imp L Zi u v)
    (hxi : xi ∈ Zi) :
    tauW L (fun a => if a = u then 0 else if a = xi ∨ a = v then 2 else 1) = tau L ∧
      ∃ y ∈ Zj, ∀ B ∈ blocker L, y ∈ B →
        ∑ a ∈ B, (fun a => if a = u then 0 else if a = xi ∨ a = v then 2 else 1) a ≠ tau L := by
  exact SeymourMFMC.Binary.solution_inner L hL Zi Zj hZi hZj hij u v xi hu hv huv hxi
