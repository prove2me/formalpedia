-- Prove2me | solution 1 for RandTreeUniv.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T16:35:54.066367+00:00
-- url     : https://prove2.me/submissions/669d0534-094e-447d-8afe-1eb9465b91bd

import Definitions.hex_80.hex_07.Def_RandTreeUniv_bipNbr
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin


set_option autoImplicit false

open scoped Classical
namespace RandTreeUniv

/-- **Lemma 2.3** (Cohen Antonir, Lichev, Zhukovskii, *Universality in random graphs via optimal linking systems: trees and beyond*, arXiv:2608.06358 (held revision, sha256 33e85b21…), p.10 (PDF 11)). Fix a bipartite graph `G` with equal parts `A` and `B`
and a positive integer `t` such that:
(i) for all sets `U` of size at most `t` with `U ⊆ A` or `U ⊆ B`, `|N(U)| ≥ |U|`;
(ii) for all sets `U ⊆ A` and `W ⊆ B` of size `t`, `e(U, W) ≥ 1`.
Then `G` contains a perfect matching from `A` to `B`.

**Formalization Note** The bipartite graph is `r : A → B → Prop` on finite parts with
`|A| = |B|`; `N(U)` is `bipNbr r U` (resp. `bipNbr (flip r) U`). A perfect matching from `A` to
`B` is a bijection `e : A ≃ B` with `r a (e a)` for every `a`. -/
theorem _root_.solution {A B : Type*} [Fintype A] [Fintype B] (r : A → B → Prop)
    (hAB : Fintype.card A = Fintype.card B) (t : ℕ) (ht : 0 < t)
    (hA : ∀ U : Finset A, U.card ≤ t → U.card ≤ (bipNbr r U).card)
    (hB : ∀ U : Finset B, U.card ≤ t → U.card ≤ (bipNbr (flip r) U).card)
    (hjoin : ∀ (U : Finset A) (W : Finset B), U.card = t → W.card = t → ∃ a ∈ U, ∃ b ∈ W, r a b) :
    ∃ e : A ≃ B, ∀ a, r a (e a) := by
  classical
  let N (a : A) : Finset B := Finset.univ.filter (r a)
  have hcond (U : Finset A) : U.card ≤ (U.biUnion N).card := by
    have hNbr : U.biUnion N = bipNbr r U := by
      ext b
      simp [N, bipNbr]
    rw [hNbr]
    by_contra hn
    have hU : t < U.card := by
      by_contra h
      exact hn (hA U (Nat.le_of_not_gt h))
    let W : Finset B := (bipNbr r U)ᶜ
    have hno (a : A) (ha : a ∈ U) (b : B) (hb : b ∈ W) : ¬ r a b := by
      intro hr
      exact (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hr⟩)
    have hW : t < W.card := by
      by_contra hw
      have hsize := hB W (Nat.le_of_not_gt hw)
      have hsub : bipNbr (flip r) W ⊆ Uᶜ := by
        intro a ha
        obtain ⟨_, b, hb, hba⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_compl.mpr (fun hu => hno a hu b hb hba)
      have hc := hsize.trans (Finset.card_le_card hsub)
      have hu := Finset.card_le_univ U
      have hb := Finset.card_le_univ (bipNbr r U)
      dsimp [W] at hc
      rw [Finset.card_compl, Finset.card_compl] at hc
      omega
    obtain ⟨u, hu, hut⟩ := Finset.exists_subset_card_eq hU.le
    obtain ⟨w, hw, hwt⟩ := Finset.exists_subset_card_eq hW.le
    obtain ⟨a, ha, b, hb, hab⟩ := hjoin u w hut hwt
    exact hno a (hu ha) b (hw hb) hab
  obtain ⟨g, hgi, hgm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hcond
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi, hAB⟩)
  exact ⟨e, fun a => (Finset.mem_filter.mp (hgm a)).2⟩


end RandTreeUniv
