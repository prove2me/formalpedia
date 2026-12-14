-- Prove2me | solution 1 for ChainMapHierarchy.theorem_V_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:32:09.216257+00:00
-- url     : https://prove2.me/submissions/777d90ad-d2f6-4797-82c6-c6e1bdece42b

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace P2M_5730f654

theorem ihom_bd (X Y : F2Complex) (q p : X.ι × Y.ι) :
    (ihom X Y).bd q p = (if q.1 = p.1 then Y.bd q.2 p.2 else 0) +
      (if q.2 = p.2 then X.bd p.1 q.1 else 0) := by
  simp only [ihom, homBd, elemMap, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · by_cases h : q.1 = p.1 <;> simp [h, mul_ite]
  · by_cases h : q.2 = p.2 <;> simp [h, ite_mul]

theorem bdMap_apply (X Y : F2Complex) (Δ : X.ι × Y.ι → ZMod 2) (q1 : X.ι) (q2 : Y.ι) :
    (ihom X Y).bdMap Δ (q1, q2) =
      (∑ y, Y.bd q2 y * Δ (q1, y)) + ∑ x, X.bd x q1 * Δ (x, q2) := by
  show ∑ p : X.ι × Y.ι, (ihom X Y).bd (q1, q2) p * Δ p = _
  simp only [ihom_bd, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp [ite_mul]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [ite_mul]

end P2M_5730f654

open P2M_5730f654 in
theorem solution (C : F2Complex) (hC : C.IsChainComplex) (P : CupProduct C) :
    ∃ Δ ∈ (ihom (tensor C.dual C.dual) C.dual).cycles 0, ∀ a b, P.mul a b = cupDelta C Δ a b := by
  let e : C.ι → C.ι → ZMod 2 := fun x j => if x = j then 1 else 0
  let F : C.ι → C.ι → C.ι → ZMod 2 := fun x1 x2 => P.mul (e x1) (e x2)
  let Δ : (C.ι × C.ι) × C.ι → ZMod 2 := fun p => F p.1.1 p.1.2 p.2
  -- bilinear expansion
  have hexp : ∀ a b : C.ι → ZMod 2, P.mul a b = ∑ x2, b x2 • ∑ x1, a x1 • F x1 x2 := by
    intro a b
    rw [LinearMap.pi_apply_eq_sum_univ (P.mul a) b]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    congr 1
    rw [LinearMap.pi_apply_eq_sum_univ P.mul a]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, F, e]
  -- e-vectors are homogeneous
  have he : ∀ x, e x ∈ C.degSubmodule (C.deg x) := by
    intro x z hz
    simp only [e]
    rw [if_neg]
    rintro rfl; exact hz rfl
  -- coboundary of e
  have hcobd : ∀ u, C.cobdMap (e u) = ∑ x, C.bd u x • e x := by
    intro u; funext z
    show ∑ k, C.bdᵀ z k * e u k = _
    simp [e, Finset.sum_apply]
  refine ⟨Δ, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨⟨x1, x2⟩, y⟩ := p
    have hdeg : C.deg y ≠ C.deg x1 + C.deg x2 := by
      intro h; apply hp
      show -C.deg y - (-C.deg x1 + -C.deg x2) = 0
      omega
    exact P.deg_mul _ _ _ _ (he x1) (he x2) y hdeg
  · show (ihom (tensor C.dual C.dual) C.dual).bdMap Δ = 0
    have key : ∀ u1 u2 w : C.ι, (ihom (tensor C.dual C.dual) C.dual).bdMap Δ ((u1, u2), w) = 0 := by
      intro u1 u2 w
      rw [bdMap_apply (tensor C.dual C.dual) C.dual Δ (u1, u2) w]
      show (∑ y : C.ι, C.bd y w * F u1 u2 y) + ∑ x : C.ι × C.ι,
        ((if x.2 = u2 then C.bd u1 x.1 else 0) + (if x.1 = u1 then C.bd u2 x.2 else 0)) *
          F x.1 x.2 w = 0
      have h2 : ∑ x : C.ι × C.ι,
          ((if x.2 = u2 then C.bd u1 x.1 else 0) + (if x.1 = u1 then C.bd u2 x.2 else 0)) *
            F x.1 x.2 w = ∑ x1, C.bd u1 x1 * F x1 u2 w + ∑ x2, C.bd u2 x2 * F u1 x2 w := by
        simp only [add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Fintype.sum_prod_type]
          simp [ite_mul]
        · rw [Fintype.sum_prod_type]
          simp [ite_mul]
      rw [h2]
      have hL := congrFun (P.leibniz (e u1) (e u2)) w
      rw [hcobd u1, hcobd u2] at hL
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hL
      have hL2 : C.cobdMap (P.mul (e u1) (e u2)) w = ∑ y, C.bd y w * F u1 u2 y := rfl
      rw [hL2] at hL
      rw [hL]
      exact CharTwo.add_self_eq_zero _
    funext q
    exact key q.1.1 q.1.2 q.2
  · intro a b
    funext y
    show P.mul a b y = ∑ x : C.ι × C.ι, F x.1 x.2 y * (a x.1 * b x.2)
    rw [hexp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x1 _ => by ring
