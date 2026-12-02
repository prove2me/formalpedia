-- Prove2me | solution 1 for QSampVerif.lemma_3_15
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T17:17:56.853151+00:00
-- url     : https://prove2.me/submissions/ee6373d1-935a-4423-b8e4-8e47c30b35be

import Definitions.hex_a7.hex_9d.Def_QSampVerif_mggGraph
import Theorems.hex_74.hex_c6.Thm_DetANN_mgg_quadratic_form_bound

set_option autoImplicit false

namespace QSampVerif
namespace Multigraph

variable {V : Type*} (G : Multigraph V)

private def edgeEnergy (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (f u - f v) ^ 2, fun u v => by ring⟩

/-- Sum of the squared endpoint differences, counted once per edge with multiplicity.
A loop contributes zero. -/
private noncomputable def dirichletEnergy (f : V → ℝ) : ℝ :=
  (G.edges.map (edgeEnergy f)).sum

variable [DecidableEq V]

private def indicator (A : Finset V) (v : V) : ℝ := if v ∈ A then 1 else 0

/-- Centering the indicator leaves each edge difference unchanged. Crossing edges contribute
one to the energy and all other edges contribute zero. -/
private theorem dirichletEnergy_indicator_sub_const (A : Finset V) (c : ℝ) :
    G.dirichletEnergy (fun v => indicator A v - c) = (G.boundary A : ℝ) := by
  have hEdge (e : Sym2 V) :
      edgeEnergy (fun v => indicator A v - c) e = if crosses A e then 1 else 0 := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;>
        simp [edgeEnergy, crosses, indicator, hu, hv]
  unfold dirichletEnergy boundary
  simp_rw [hEdge]
  induction G.edges using Multiset.induction_on with
  | empty => simp
  | cons e edges ih =>
    by_cases h : crosses A e = true <;> simp [h, ih, add_comm]

/-- An energy lower bound on zero-mean functions implies edge expansion with half the
same constant, by applying it to the centered indicator of a set of at most half the vertices.
This is the cut estimate used in the proof of Lemma 3.15. -/
private theorem hasEdgeExpansion_of_poincare [Fintype V] {γ : ℝ} (hγ : 0 ≤ γ)
    (hGap : ∀ f : V → ℝ, ∑ v, f v = 0 → γ * (∑ v, f v ^ 2) ≤ G.dirichletEnergy f) :
    G.HasEdgeExpansion (γ / 2) := by
  intro A hA
  by_cases hEmpty : A = ∅
  · subst A
    simp
  have hApos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
  have hN : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast hApos.trans_le A.card_le_univ
  let p : ℝ := A.card / (Fintype.card V : ℝ)
  let f : V → ℝ := fun v => indicator A v - p
  have hp : (Fintype.card V : ℝ) * p = A.card := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hN.ne'
  have hpHalf : p ≤ 1 / 2 := by
    apply (div_le_iff₀ hN).mpr
    linarith
  have hIndicator : ∑ v, indicator A v = (A.card : ℝ) := by
    simp [indicator, Finset.sum_ite_mem]
  have hfZero : ∑ v, f v = 0 := by
    simp [f, Finset.sum_sub_distrib, hIndicator, nsmul_eq_mul, hp]
  have hfSq : (∑ v, f v ^ 2) = (A.card : ℝ) * (1 - p) := by
    have hSq (v : V) : f v ^ 2 = (1 - 2 * p) * indicator A v + p * p := by
      by_cases hv : v ∈ A <;> simp [f, indicator, hv] <;> ring
    simp_rw [hSq, Finset.sum_add_distrib, ← Finset.mul_sum, hIndicator,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hp]
    ring
  have hVariance : (A.card : ℝ) / 2 ≤ ∑ v, f v ^ 2 := by
    rw [hfSq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hBound := (mul_le_mul_of_nonneg_left hVariance hγ).trans (hGap f hfZero)
  change γ * ((A.card : ℝ) / 2) ≤ G.dirichletEnergy (fun v => indicator A v - p) at hBound
  rw [show γ * ((A.card : ℝ) / 2) = γ / 2 * A.card by ring,
    dirichletEnergy_indicator_sub_const] at hBound
  exact hBound

end Multigraph

private def shearX {r : ℕ} (c : ZMod r) : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun z := (z.1 + (2 * z.2 + c), z.2)
  invFun z := (z.1 - (2 * z.2 + c), z.2)
  left_inv z := by simp
  right_inv z := by simp

private def shearY {r : ℕ} (c : ZMod r) : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun z := (z.1, z.2 + (2 * z.1 + c))
  invFun z := (z.1, z.2 - (2 * z.1 + c))
  left_inv z := by simp
  right_inv z := by simp

private theorem mggGraph_dirichletEnergy (r : ℕ) [NeZero r] (f : ZMod r × ZMod r → ℝ) :
    (mggGraph r).dirichletEnergy f = 8 * (∑ z, f z ^ 2) - 2 * (∑ z, f z *
      (f (z.1 + 2 * z.2, z.2) + f (z.1 + (2 * z.2 + 1), z.2) +
        f (z.1, z.2 + 2 * z.1) + f (z.1, z.2 + (2 * z.1 + 1)))) := by
  have hExpand (z : ZMod r × ZMod r) :
      (f z - f (shearX 0 z)) ^ 2 + ((f z - f (shearX 1 z)) ^ 2 +
        ((f z - f (shearY 0 z)) ^ 2 + (f z - f (shearY 1 z)) ^ 2)) =
      4 * f z ^ 2 + (f (shearX 0 z) ^ 2 + f (shearX 1 z) ^ 2 +
        f (shearY 0 z) ^ 2 + f (shearY 1 z) ^ 2) -
      2 * (f z * (f (shearX 0 z) + f (shearX 1 z) + f (shearY 0 z) + f (shearY 1 z))) := by
    ring
  have hPerm (e : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r)) :
      (∑ z, f (e z) ^ 2) = ∑ z, f z ^ 2 := e.sum_comp fun z => f z ^ 2
  simp only [Multigraph.dirichletEnergy, mggGraph, Multiset.map_bind, Multiset.sum_bind,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Multigraph.edgeEnergy, Sym2.lift_mk]
  simp only [show ∀ z : ZMod r × ZMod r, (z.1 + 2 * z.2, z.2) = shearX 0 z by
      intro z; simp [shearX],
    show ∀ z : ZMod r × ZMod r, (z.1 + (2 * z.2 + 1), z.2) = shearX 1 z by
      intro z; rfl,
    show ∀ z : ZMod r × ZMod r, (z.1, z.2 + 2 * z.1) = shearY 0 z by
      intro z; simp [shearY],
    show ∀ z : ZMod r × ZMod r, (z.1, z.2 + (2 * z.1 + 1)) = shearY 1 z by
      intro z; rfl]
  change (∑ z : ZMod r × ZMod r,
    ((f z - f (shearX 0 z)) ^ 2 + ((f z - f (shearX 1 z)) ^ 2 +
      ((f z - f (shearY 0 z)) ^ 2 + (f z - f (shearY 1 z)) ^ 2)))) = _
  simp_rw [hExpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hPerm]
  ring

end QSampVerif

open QSampVerif

theorem solution (r : ℕ) [NeZero r] (A : Finset (ZMod r × ZMod r))
    (hA : (A.card : ℝ) ≤ (r : ℝ) ^ 2 / 2) :
    (8 - 5 * Real.sqrt 2) / 2 * (A.card : ℝ) ≤ ((mggGraph r).boundary A : ℝ) := by
  have hSqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hγ : 0 ≤ 8 - 5 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hGap (f : ZMod r × ZMod r → ℝ) (hf : ∑ v, f v = 0) :
      (8 - 5 * Real.sqrt 2) * (∑ v, f v ^ 2) ≤ (mggGraph r).dirichletEnergy f := by
    rw [mggGraph_dirichletEnergy]
    have hQuad := (abs_le.mp (DetANN.mgg_quadratic_form_bound r f hf)).2
    linarith only [hQuad]
  apply (mggGraph r).hasEdgeExpansion_of_poincare hγ hGap A
  simpa [Fintype.card_prod, ZMod.card, pow_two] using hA
