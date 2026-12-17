-- Prove2me | solution 1 for ConstrainedTrading.theorem_2_2_mnat_intersection_hull
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:44:57.57349+00:00
-- url     : https://prove2.me/submissions/6208aa5d-1498-4ffc-83f3-007fb2a91f45

import Theorems.hex_df.hex_80.Thm_DiscreteConvex_MConvexFunctions_mnat_convex_iff_exchange_axiom
import Theorems.hex_22.hex_b2.Thm_DiscreteConvex_MConvexSetsB_mconvex_intersection_hull
import Definitions.hex_0b.hex_15.Def_ConstrainedTrading_MNatConvexSet
open DiscreteConvex.MConvexSetsB ConstrainedTrading
open DiscreteConvex.MConvexFunctions (DomZ MNatExchangeAxiom LiftedFunction)
private def liftedSet {V : Type*} [Fintype V] (B : Set (V → ℤ)) :
    Set (Option V → ℤ) :=
  {x | x none = -∑ i, x (some i) ∧ (fun i => x (some i)) ∈ B}

private theorem lift_exchange {V : Type*} [Fintype V] [DecidableEq V] (B : Set (V → ℤ))
    (hne : B.Nonempty) (hb : MNatConvexSet B) : ExchangeAxiomB (liftedSet B) := by
  classical
  let f (x : V → ℤ) : WithTop ℝ := if x ∈ B then 0 else ⊤
  have dom : DomZ f = B := by ext t; by_cases h : t ∈ B <;> simp [DomZ, f, h]
  have ex : MNatExchangeAxiom f := by
    intro x hx y hy u hu
    rw [dom] at hx hy
    have chr (a b : V) : DiscreteConvex.MConvexFunctions.CharVec a b = CharVec a b := rfl
    have hxpos : y u < x u := (Finset.mem_filter.mp hu).2
    obtain h | ⟨v,hv,h₁,h₂⟩ := hb x hx y hy u hxpos
    · apply le_trans (min_le_left ..)
      simp only [chr, f, if_pos hx, if_pos hy, if_pos h.1, if_pos h.2, le_refl]
    · apply le_trans (min_le_right ..)
      have hv' : v ∈ DiscreteConvex.MConvexFunctions.SuppNeg x y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      apply (Finset.inf_le hv').trans
      simp only [chr, f, if_pos hx, if_pos hy, if_pos h₁, if_pos h₂, le_refl]
  have hm := (DiscreteConvex.MConvexFunctions.mnat_convex_iff_exchange_axiom f (dom ▸ hne)).2 ex
  have he (x) : x ∈ liftedSet B ↔ LiftedFunction f x ≠ ⊤ := by
    by_cases h : x none = -∑ i, x (some i) <;>
      by_cases hh : (fun i => x (some i)) ∈ B <;> simp [liftedSet, LiftedFunction, f, h, hh]
  intro x hx y hy u hu
  obtain ⟨v,hv,h⟩ := hm x ((he x).mp hx) y ((he y).mp hy) u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
  refine ⟨v, (Finset.mem_filter.mp hv).2, (he _).mpr ?_, (he _).mpr ?_⟩
  all_goals
    intro H
    change _ ≤ LiftedFunction f x + LiftedFunction f y at h
    simp only [DiscreteConvex.MConvexFunctions.CharVec, CharVec] at H h
    rw [H] at h
    simpa [(he x).mp hx, (he y).mp hy] using h

private def liftMap (V : Type*) [Fintype V] : (V → ℝ) →ₗ[ℝ] (Option V → ℝ) where
  toFun x := Option.elim' (-∑ i, x i) x
  map_add' x y := by ext k; cases k <;> simp [Option.elim',Finset.sum_add_distrib, add_comm]
  map_smul' a x := by ext k; cases k <;> simp [Option.elim',Finset.mul_sum]

private theorem embed_lift {V : Type*} [Fintype V] (B : Set (V → ℤ)) :
    IntEmbed (liftedSet B) = liftMap V '' IntEmbed B := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨fun i => (x (some i) : ℝ), ⟨_,hx.2,rfl⟩,?_⟩
    ext k
    cases k with
    | none => simpa [liftMap,Option.elim'] using (congrArg (fun n : ℤ => (n : ℝ)) hx.1).symm
    | some i => rfl
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨Option.elim' (-∑ i, x i) x, ⟨rfl,hx⟩,?_⟩
    ext k
    cases k <;> simp [liftMap,Option.elim']

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (B1 B2 : Set (V → ℤ)) (h1 : MNatConvexSet B1) (h2 : MNatConvexSet B2) :
    convexHull ℝ (IntEmbed (B1 ∩ B2)) = convexHull ℝ (IntEmbed B1) ∩ convexHull ℝ (IntEmbed B2) := by
  classical
  by_cases hn : B1.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hn,IntEmbed]
  by_cases hn' : B2.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hn',IntEmbed]
  have ne {B : Set (V → ℤ)} (h : B.Nonempty) : (liftedSet B).Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨Option.elim' (-∑ i, x i) x, rfl,hx⟩
  have eq := mconvex_intersection_hull _ _ (lift_exchange _ hn h1)
    (lift_exchange _ hn' h2) (ne hn) (ne hn')
  have cap : liftedSet (B1 ∩ B2) = liftedSet B1 ∩ liftedSet B2 := by ext; simp [liftedSet]; tauto
  rw [← cap, embed_lift, embed_lift, embed_lift, ← LinearMap.image_convexHull,
    ← LinearMap.image_convexHull, ← LinearMap.image_convexHull] at eq
  have inj : Function.Injective (liftMap V) := fun x y h => funext fun i => congrFun h (some i)
  rw [← Set.image_inter inj] at eq
  exact Set.image_injective.mpr inj eq
