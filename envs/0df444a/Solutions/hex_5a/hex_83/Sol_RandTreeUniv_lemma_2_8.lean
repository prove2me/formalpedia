-- Prove2me | solution 1 for RandTreeUniv.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T16:45:45.76347+00:00
-- url     : https://prove2.me/submissions/9bb92d74-5f40-442c-9fee-ce0374644494

import Definitions.hex_fa.hex_d9.Def_RandTreeUniv_IsExpander
import Definitions.hex_3c.hex_2f.Def_RandTreeUniv_IsFMatching
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Theorems.hex_7d.hex_8c.Thm_RandTreeUniv_theorem_2_6


set_option autoImplicit false

open scoped Classical
namespace RandTreeUniv

/-- **Lemma 2.8** (Cohen Antonir, Lichev, Zhukovskii, *Universality in random graphs via optimal linking systems: trees and beyond*, arXiv:2608.06358 (held revision, sha256 33e85b21…), p.11 (PDF 12)). If a bipartite graph `(A, B)` is an
`(f, A₁, B₁, η, t)`-expander, then there is an `(f, A₁, B₁)`-matching from `A` to `B`: an
`f`-matching from `A` to `B` in which the neighbourhood of `A₁` lies entirely inside `B₁`.

**Formalization Note** The bipartite graph is `r : A → B → Prop` on finite parts. The expander
predicate carries every condition of Definition 2.7, including `1 ≤ η ≤ t`, `|A₁| ≤ η`,
`f(A) = |B|` and `f ≥ 1`. The star at `v` has leaf set `S v`; "the neighbourhood of `A₁` in the
`f`-matching lies inside `B₁`" is `S v ⊆ B₁` for `v ∈ A₁`. -/
theorem _root_.solution {A B : Type*} [Fintype A] [Fintype B] (r : A → B → Prop) (f : A → ℕ)
    (A₁ : Finset A) (B₁ : Finset B) (η t : ℕ) (hexp : IsExpander r f A₁ B₁ η t) :
    ∃ S : A → Finset B, IsFMatching r f S ∧ ∀ v ∈ A₁, S v ⊆ B₁ := by
  classical
  obtain ⟨_, _, _, hf, htot, hin, hout, hmid, hright, hjoin⟩ := hexp
  let r' (a : A) (b : B) := r a b ∧ (a ∈ A₁ → b ∈ B₁)
  have memN (R : A → B → Prop) (U : Finset A) (b : B) :
      b ∈ bipNbr R U ↔ ∃ a ∈ U, R a b := by simp [bipNbr]
  have hh (U : Finset A) : (∑ a ∈ U, f a) ≤ (bipNbr r' U).card := by
    let O := U \ A₁
    have hOU : O ⊆ U := Finset.sdiff_subset
    have hOA : Disjoint O A₁ := Finset.sdiff_disjoint
    have hN : bipNbr r O ⊆ bipNbr r' U := by
      intro b hb
      obtain ⟨a, ha, hab⟩ := (memN r O b).mp hb
      exact (memN r' U b).mpr ⟨a, hOU ha, hab, fun h => ((Finset.mem_sdiff.mp ha).2 h).elim⟩
    by_cases hsmall : O.card ≤ η
    · let C := U ∩ A₁
      let N₀ := bipNbr r O \ B₁
      let N₁ := bipNbr r C ∩ B₁
      have h₀ : (∑ a ∈ O, f a) ≤ N₀.card := hout O hOA hsmall
      have h₁ : (∑ a ∈ C, f a) ≤ N₁.card := hin C Finset.inter_subset_right
      have hDN : Disjoint N₀ N₁ := by
        rw [Finset.disjoint_left]
        intro b hb hc
        exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp hc).2
      have hUN : N₀ ∪ N₁ ⊆ bipNbr r' U := by
        intro b hb
        rcases Finset.mem_union.mp hb with hb | hb
        · exact hN (Finset.mem_sdiff.mp hb).1
        · have ⟨hnb, hb₁⟩ := Finset.mem_inter.mp hb
          obtain ⟨a, ha, hab⟩ := (memN r C b).mp hnb
          exact (memN r' U b).mpr ⟨a, (Finset.mem_inter.mp ha).1, hab, fun _ => hb₁⟩
      have hDU : Disjoint O C := by
        rw [Finset.disjoint_left]
        intro a ha hc
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hc).2
      have hUU : O ∪ C = U := by
        ext a
        by_cases h : a ∈ A₁ <;> simp [O, C, h]
      calc
        (∑ a ∈ U, f a) = (∑ a ∈ O, f a) + ∑ a ∈ C, f a := by
          rw [← Finset.sum_union hDU, hUU]
        _ ≤ N₀.card + N₁.card := Nat.add_le_add h₀ h₁
        _ = (N₀ ∪ N₁).card := (Finset.card_union_of_disjoint hDN).symm
        _ ≤ _ := Finset.card_le_card hUN
    by_cases hmed : O.card ≤ t
    · have hUO : U ⊆ O ∪ A₁ := by
        intro a ha
        by_cases h : a ∈ A₁
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,h⟩)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hUO (fun _ _ _ => Nat.zero_le _)).trans
        ((hmid O (by omega) hmed).trans (Finset.card_le_card hN))
    let W := (bipNbr r' U)ᶜ
    have hNW (a : A) (ha : a ∈ O) (b : B) (hb : b ∈ W) : ¬ r a b := by
      intro hab
      exact (Finset.mem_compl.mp hb) (hN ((memN r O b).mpr ⟨a,ha,hab⟩))
    have hW : W.card ≤ t := by
      by_contra hw
      obtain ⟨o, ho, hot⟩ := Finset.exists_subset_card_eq (s := O) (n := t) (by omega)
      obtain ⟨w, hws, hwt⟩ := Finset.exists_subset_card_eq (s := W) (n := t) (by omega)
      obtain ⟨a, ha, b, hb, hab⟩ := hjoin o w hot hwt
      exact hNW a (ho ha) b (hws hb) hab
    have hsub : bipNbr (flip r) W \ A₁ ⊆ Uᶜ := by
      intro a ha
      obtain ⟨hm, hna⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨_, b, hb, hab⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_compl.mpr (fun hu => hNW a (Finset.mem_sdiff.mpr ⟨hu,hna⟩) b hb hab)
    have hcard := (hright W hW).trans (Finset.card_le_card hsub)
    have hfu : (Uᶜ : Finset A).card ≤ ∑ a ∈ Uᶜ, f a := by
      calc
        (Uᶜ : Finset A).card = ∑ a ∈ Uᶜ, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun a _ => hf a)
    have hu := hcard.trans hfu
    have happ := (Finset.sum_add_sum_compl U f).trans htot
    change ((bipNbr r' U)ᶜ).card ≤ _ at hu
    rw [Finset.card_compl] at hu
    omega
  obtain ⟨S, hS⟩ := RandTreeUniv.theorem_2_6 r' f hf hh
  exact ⟨S, ⟨hS.1, fun v w hw => (hS.2.1 v w hw).1, hS.2.2⟩,
    fun v hv w hw => (hS.2.1 v w hw).2 hv⟩


end RandTreeUniv
