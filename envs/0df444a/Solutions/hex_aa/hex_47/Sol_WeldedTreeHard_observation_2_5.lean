-- Prove2me | solution 1 for WeldedTreeHard.observation_2_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:05:35.797081+00:00
-- url     : https://prove2.me/submissions/fa968f64-0fb0-4117-9824-54dd4d7af09f

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic

set_option autoImplicit false

open WeldedPath

private lemma fresh_apply {N : ℕ} {I : InjDb N} {x y : Fin N}
    (hx : I x = none) (hy : I.symm y = none) (u : Fin N) :
    I.addPair x y u = if u = x then some y else I u := by
  rw [InjDb.addPair, dif_pos ⟨hx, hy⟩]
  rfl

private lemma fresh_unique {N : ℕ} {I J : InjDb N} {x y z : Fin N}
    (hx : I x = none) (hy : I.symm y = none) (hj : J x = none) (hz : J.symm z = none)
    (h : J.addPair x z = I.addPair x y) : J = I ∧ z = y := by
  have he (u : Fin N) := congrArg (fun K : InjDb N => K u) h
  simp only [fresh_apply hj hz, fresh_apply hx hy] at he
  constructor
  · apply PEquiv.ext
    intro u
    by_cases hu : u = x
    · rw [hu, hj, hx]
    · simpa only [if_neg hu] using he u
  · simpa using he x

private lemma ket_inner {N : ℕ} (J K : InjDb N) :
    inner ℂ (ket J) (ket K) = if J = K then 1 else 0 := by
  simp only [ket, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]

private lemma block_apply {N : ℕ} (u v w : Hil (InjDb N))
    (hv : inner ℂ v w = 0) :
    pCF u v w = w - inner ℂ u w • u + inner ℂ u w • v := by
  simp only [pCF, add_apply, sub_apply, one_apply_eq_self, ketBra,
    ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, hv, zero_smul, sub_zero, add_zero]

theorem solution (N : ℕ) (I : InjDb N) (x y : Fin N) (hx : I x = none)
    (hy : I.symm y = none) :
    pC N x (WeldedPath.ket (I.addPair x y)) =
      WeldedPath.ket (I.addPair x y) - ((Real.sqrt ((N - I.size : ℕ) : ℝ))⁻¹ : ℂ) • plusState I x +
        ((Real.sqrt ((N - I.size : ℕ) : ℝ))⁻¹ : ℂ) • WeldedPath.ket I := by
  have hbase (J : InjDb N) (hj : J x = none) :
      inner ℂ (ket J) (ket (I.addPair x y)) = 0 := by
    rw [ket_inner, if_neg]
    intro e
    rw [e, fresh_apply hx hy, if_pos rfl] at hj
    contradiction
  rw [pC, add_apply, one_apply_eq_self, sum_apply,
    Finset.sum_eq_single_of_mem I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)]
  · have hplus : inner ℂ (plusState I x) (ket (I.addPair x y)) =
        ((Real.sqrt ((N - I.size : ℕ) : ℝ))⁻¹ : ℂ) := by
      rw [plusState, inner_smul_left, sum_inner,
        Finset.sum_eq_single_of_mem y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)]
      · rw [ket_inner, if_pos rfl, mul_one]
        simp
      · intro z hz hne
        rw [ket_inner, if_neg]
        exact fun e => hne (fresh_unique hx hy hx (Finset.mem_filter.mp hz).2 e).2
    rw [sub_apply, one_apply_eq_self, block_apply _ _ _ (hbase I hx), hplus, add_sub_cancel]
  · intro J hJ hne
    have hj := (Finset.mem_filter.mp hJ).2
    have hplus : inner ℂ (plusState J x) (ket (I.addPair x y)) = 0 := by
      rw [plusState, inner_smul_left, sum_inner, Finset.sum_eq_zero, mul_zero]
      intro z hz
      rw [ket_inner, if_neg]
      exact fun e => hne (fresh_unique hx hy hj (Finset.mem_filter.mp hz).2 e).1
    rw [sub_apply, one_apply_eq_self, block_apply _ _ _ (hbase J hj), hplus,
      zero_smul, zero_smul, sub_zero, add_zero, sub_self]
