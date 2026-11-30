-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.weighted_good_pair_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:08:19.959566+00:00
-- url     : https://prove2.me/submissions/df867ce6-8672-4e38-ae68-c91f03b73f6f

import Theorems.hex_86.hex_50.Thm_StudentTeacher976_Adaptivity_good_pair_incidence_identity
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

section
set_option autoImplicit false
open scoped BigOperators Classical
namespace StudentTeacher976.Adaptivity.WeightedGoodPairDegree

/-- Weighted form of the averaging step following Claim3.1. Credits may count all
omitted vertices of an actual teacher run, instead of only one selected good vertex. -/
theorem bound {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0<k) (hku : k≤U.card) (G : Finset α→α→Prop)
    (credit : Finset α→ℕ)
    (hc : ∀V⊆U,V.card=k → credit V≤(V.filter fun x=>G (V.erase x) x).card) :
    ∃S⊆U,S.card=k-1 ∧
      (∑V∈U.powersetCard k,credit V)≤
        U.card.choose (k-1)*(U.filter fun x=>x∉S ∧ G S x).card := by
  classical
  let A := U.powersetCard (k-1)
  let degree := fun S=> (U.filter fun x=>x∉S ∧ G S x).card
  have hA : A.Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
  obtain ⟨S,hS,hmax⟩ := A.exists_max_image degree hA
  obtain ⟨hSU,hcard⟩ := Finset.mem_powersetCard.mp hS
  refine ⟨S,hSU,hcard,?_⟩
  calc
    (∑V∈U.powersetCard k,credit V)≤
        ∑V∈U.powersetCard k,(V.filter fun x=>G (V.erase x) x).card := by
      apply Finset.sum_le_sum
      intro V hV
      obtain ⟨hVU,hVk⟩ := Finset.mem_powersetCard.mp hV
      exact hc V hVU hVk
    _=∑T∈A,degree T := good_pair_incidence_identity U k hk G
    _≤∑_T∈A,degree S := Finset.sum_le_sum fun T hT=>hmax T hT
    _=A.card*degree S := by simp
    _=_ := by rw [Finset.card_powersetCard]
end StudentTeacher976.Adaptivity.WeightedGoodPairDegree
end

section
open scoped BigOperators Classical
theorem solution {α : Type*} [DecidableEq α] (U : Finset α)
    (k : ℕ) (hk : 0<k) (hku : k≤U.card) (G : Finset α→α→Prop)
    (credit : Finset α→ℕ)
    (hc : ∀V⊆U,V.card=k → credit V≤(V.filter fun x=>G (V.erase x) x).card) :
    ∃S⊆U,S.card=k-1 ∧
      (∑V∈U.powersetCard k,credit V)≤
        U.card.choose (k-1)*(U.filter fun x=>x∉S ∧ G S x).card := StudentTeacher976.Adaptivity.WeightedGoodPairDegree.bound U k hk hku G credit hc
end
