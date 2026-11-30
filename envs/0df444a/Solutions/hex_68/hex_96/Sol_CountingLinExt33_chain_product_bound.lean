-- Prove2me | solution 1 for CountingLinExt33.chain_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T07:06:29.963678+00:00
-- url     : https://prove2.me/submissions/0f07ea67-ea17-4800-b58b-c9ea2e4b0d69

import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main
open CountingLinExt33

theorem solution (n : ℕ) (P : PartialOrder (Fin n))
    (chains : Finset (Finset (Fin n)))
    (hchain : ∀ c ∈ chains, IsChainSet P c)
    (hdisj : ∀ c ∈ chains, ∀ c' ∈ chains, c ≠ c' → Disjoint c c')
    (hcover : chains.biUnion id = Finset.univ) :
    idealCount P Finset.univ ≤ ∏ c ∈ chains, (c.card + 1) := by
  classical
  let ideals := (Finset.univ : Finset (Fin n)).powerset.filter (IdealOn P Finset.univ)
  let sizes (I : ideals) (c : chains) : Fin (c.val.card + 1) :=
    ⟨(I.val ∩ c.val).card, Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)⟩
  have subset_of_sizes_le (I J : ideals) (hle : ∀ c, sizes I c ≤ sizes J c) :
      I.val ⊆ J.val := by
    intro x hx
    by_contra hxJ
    have hmem : x ∈ chains.biUnion id := hcover.symm ▸ Finset.mem_univ x
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.1 hmem
    have hI : IdealOn P Finset.univ I.val := (Finset.mem_filter.1 I.property).2
    have hJ : IdealOn P Finset.univ J.val := (Finset.mem_filter.1 J.property).2
    have hs : J.val ∩ c ⊆ I.val ∩ c := by
      intro y hy
      obtain ⟨hyJ, hyc⟩ := Finset.mem_inter.1 hy
      have hyx : y ≠ x := fun h => hxJ (h ▸ hyJ)
      rcases hchain c hc y hyc x hxc hyx with hylt | hxlt
      · exact Finset.mem_inter.2 ⟨hI.2 x hx y (Finset.mem_univ y) hylt, hyc⟩
      · exact (hxJ (hJ.2 y hyJ x (Finset.mem_univ x) hxlt)).elim
    have hns : ¬ I.val ∩ c ⊆ J.val ∩ c :=
      fun h => hxJ (Finset.mem_inter.1 (h (Finset.mem_inter.2 ⟨hx, hxc⟩))).1
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨hs, fun he => hns (he ▸ Finset.Subset.rfl)⟩)
    exact (not_lt_of_ge (hle ⟨c, hc⟩)) hlt
  have hinj : Function.Injective sizes := by
    intro I J h
    apply Subtype.ext
    exact Finset.Subset.antisymm
      (subset_of_sizes_le I J (fun c => le_of_eq (congrFun h c)))
      (subset_of_sizes_le J I (fun c => le_of_eq (congrFun h.symm c)))
  have hcard := Fintype.card_le_of_injective sizes hinj
  rw [Fintype.card_coe, Fintype.card_pi] at hcard
  change ideals.card ≤ _
  calc
    ideals.card ≤ ∏ c : chains, (c.val.card + 1) := by
      simpa only [Fintype.card_fin] using hcard
    _ = ∏ c ∈ chains, (c.card + 1) :=
      Finset.prod_coe_sort (s := chains) (f := fun c => c.card + 1)
