-- Prove2me | solution 1 for RandTreeUniv.theorem_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T16:31:37.457849+00:00
-- url     : https://prove2.me/submissions/c218a0cd-d513-46f8-8388-23d6463e2f20

import Definitions.hex_3c.hex_2f.Def_RandTreeUniv_IsFMatching
import Definitions.hex_80.hex_07.Def_RandTreeUniv_bipNbr
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sigma


set_option autoImplicit false

open scoped Classical
namespace RandTreeUniv

/-- **Theorem 2.6** (Cohen Antonir, Lichev, Zhukovskii, *Universality in random graphs via optimal linking systems: trees and beyond*, arXiv:2608.06358 (held revision, sha256 33e85b21…), p.11 (PDF 12); Theorem 3.31 in Montgomery 2019). Fix a bipartite
graph with parts `A`, `B` and a function `f : A → ℕ` (positive integers). Suppose that, for every
subset `U ⊆ A`, `|N(U)| ≥ f(U) = ∑_{v ∈ U} f(v)`. Then there is an `f`-matching from `A` to `B`.

**Formalization Note** The bipartite graph is `r : A → B → Prop` on finite parts; `ℕ` in the
paper is the positive integers (§2.1), so `f ≥ 1` is a hypothesis. -/
theorem _root_.solution {A B : Type*} [Fintype A] [Fintype B] (r : A → B → Prop) (f : A → ℕ)
    (hf : ∀ v, 1 ≤ f v) (hHall : ∀ U : Finset A, ∑ v ∈ U, f v ≤ (bipNbr r U).card) :
    ∃ S : A → Finset B, IsFMatching r f S := by
  classical
  let Copies := Σ a : A, Fin (f a)
  let nbr (x : Copies) : Finset B := Finset.univ.filter (r x.1)
  have hcond (T : Finset Copies) : T.card ≤ (T.biUnion nbr).card := by
    let U := T.image (fun x : Copies => x.1)
    let W := U.sigma (fun a => (Finset.univ : Finset (Fin (f a))))
    have hsub : T ⊆ W := by
      intro x hx
      exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_univ _⟩
    have hcard : W.card = ∑ a ∈ U, f a := by
      simp [W, Finset.card_sigma]
    have hNbr : bipNbr r U = T.biUnion nbr := by
      ext y
      simp only [bipNbr, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, nbr, U, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨x, hx, rfl⟩, har⟩
        exact ⟨x, hx, har⟩
      · rintro ⟨x, hx, har⟩
        exact ⟨x.1, ⟨x, hx, rfl⟩, har⟩
    exact (Finset.card_le_card hsub).trans (hcard.trans_le ((hNbr ▸ hHall U)))
  obtain ⟨g, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hcond
  let S (a : A) := (Finset.univ : Finset (Fin (f a))).image (fun j => g ⟨a, j⟩)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro a
    have hi : Function.Injective (fun j : Fin (f a) => g ⟨a, j⟩) := by
      intro j k hjk
      exact Fin.ext (congrArg (fun p : Copies => p.2.val) (hinj hjk))
    simp [S, Finset.card_image_of_injective _ hi]
  · intro a y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (hmem ⟨a, j⟩)).2
  · intro a z haz
    rw [Finset.disjoint_left]
    intro y hy hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hz
    exact haz (congrArg Sigma.fst (hinj heq.symm))


end RandTreeUniv
