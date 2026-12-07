-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.unique_neighbor_round
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T08:30:39.60544+00:00
-- url     : https://prove2.me/submissions/69594385-17c4-42a4-bbf9-966ab835d299

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
open scoped BigOperators


theorem solution (r : ℕ)
    (nbr : Fin (6*r) → Fin 13 → Fin r) (S : Finset (Fin (6*r)))
    (hexp : 11 * S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card) :
    ∃ (G : Finset (Fin (6*r))) (choosePort : Fin (6*r) → Fin 13),
      G ⊆ S ∧ S.card ≤ 2 * G.card ∧
      ∀ i ∈ G, ∀ j ∈ S, ∀ p : Fin 13,
        nbr i (choosePort i) = nbr j p → j = i ∧ p = choosePort i := by
  classical
  let E := S ×ˢ (Finset.univ : Finset (Fin 13))
  let f : Fin (6*r) × Fin 13 → Fin r := fun e => nbr e.1 e.2
  let Y := E.image f
  have hY : Y = S.biUnion (fun i => Finset.univ.image (nbr i)) := by
    ext y
    simp only [Y, E, mem_image, mem_product, mem_univ, and_true, true_and, mem_biUnion, f]
    constructor
    · rintro ⟨⟨i,p⟩,hi,rfl⟩
      exact ⟨i,hi,p,rfl⟩
    · rintro ⟨i,hi,p,rfl⟩
      exact ⟨(i,p),hi,rfl⟩
  let F (y : Fin r) := E.filter (fun e => f e = y)
  let U := Y.filter (fun y => (F y).card = 1)
  have hE : E.card = 13*S.card := by simp [E, Nat.mul_comm]
  have hsum : E.card = ∑ y ∈ Y, (F y).card := Finset.card_eq_sum_card_image f E
  have hpos (y : Fin r) (hy : y ∈ Y) : 0 < (F y).card := by
    obtain ⟨e,he,hy⟩ := Finset.mem_image.mp hy
    exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hy⟩⟩
  have hbound : 2 * Y.card ≤ E.card + U.card := by
    calc
      2 * Y.card = ∑ y ∈ Y, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ Y, ((F y).card + if (F y).card = 1 then 1 else 0) := by
        apply Finset.sum_le_sum
        intro y hy
        have hp := hpos y hy
        split_ifs <;> omega
      _ = E.card + U.card := by
        rw [Finset.sum_add_distrib, ← hsum]
        congr 1
        rw [← Finset.sum_filter]
        simp [U]
  have hU : 9*S.card ≤ U.card := by rw [hY] at hbound; omega
  let G := S.filter fun i => ∃ p : Fin 13, nbr i p ∈ U
  have hs : G ⊆ S := Finset.filter_subset _ _
  have hcover : U ⊆ (G ×ˢ (Finset.univ : Finset (Fin 13))).image f := by
    intro y hy
    have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hyY
    refine Finset.mem_image.mpr ⟨e,?_,heq⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp he).1,?_⟩,Finset.mem_univ _⟩
    refine ⟨e.2,?_⟩
    change f e ∈ U
    rw [heq]
    exact hy
  have hG : U.card ≤ 13*G.card := by
    calc
      U.card ≤ ((G ×ˢ (Finset.univ : Finset (Fin 13))).image f).card := Finset.card_le_card hcover
      _ ≤ (G ×ˢ (Finset.univ : Finset (Fin 13))).card := Finset.card_image_le
      _ = 13*G.card := by simp [Nat.mul_comm]
  have hp (i : Fin (6*r)) (hi : i ∈ G) : ∃ p : Fin 13, nbr i p ∈ U :=
    (Finset.mem_filter.mp hi).2
  let choosePort (i : Fin (6*r)) : Fin 13 := if hi : i ∈ G then Classical.choose (hp i hi) else 0
  refine ⟨G,choosePort,hs,by omega,?_⟩
  intro i hi j hj p heq
  have hu : nbr i (choosePort i) ∈ U := by
    simp only [choosePort,dif_pos hi]
    exact Classical.choose_spec (hp i hi)
  have hc : (F (nbr i (choosePort i))).card = 1 := (Finset.mem_filter.mp hu).2
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hc
  have h1 : (i,choosePort i) ∈ F (nbr i (choosePort i)) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hs hi,Finset.mem_univ _⟩,rfl⟩
  have h2 : (j,p) ∈ F (nbr i (choosePort i)) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,heq.symm⟩
  rw [he,Finset.mem_singleton] at h1 h2
  exact Prod.mk.inj (h2.trans h1.symm)

