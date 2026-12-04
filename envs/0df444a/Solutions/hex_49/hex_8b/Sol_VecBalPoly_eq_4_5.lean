-- Prove2me | solution 1 for VecBalPoly.eq_4_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:34:48.117146+00:00
-- url     : https://prove2.me/submissions/158e7fb3-eb0e-4698-8d39-5798b2009d42

import Mathlib
import Definitions.hex_7f.hex_13.Def_VecBalPoly_IsClean
import Definitions.hex_64.hex_0a.Def_VecBalPoly_u
import Definitions.hex_62.hex_3a.Def_VecBalPoly_L

section
set_option autoImplicit false

namespace VecBalPoly.Dev.Static

open Matrix VecBalPoly

variable {m n : ℕ}

/-! ### Generic facts on quadratic forms restricted to a coordinate set -/

/-! ### The matrix `M` -/

/-! ### `L` as the largest Rayleigh value -/

/-! ### Facts at a clean state -/

lemma sum_p (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) :
    ∑ j, p A st i j = q A st i := by
  unfold p b q
  rw [← Finset.sum_subset (Finset.subset_univ (st.T i))]
  · exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
  · intro j _ hj; rw [if_neg hj]; ring

end VecBalPoly.Dev.Static

/-! ### Targets -/

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Classical

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

theorem VecBalPoly.chk_eq_4_5 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n), IsClean A st →
      ∀ i σ, IsMedium A st i →
        (∀ h : Fin n → ℝ, (∀ j, j ∉ st.V → h j = 0) →
          fderiv ℝ (fun y => u A { st with x := y } i σ) st.x h = gradU A st i σ ⬝ᵥ h) ∧
        (∀ h h' : Fin n → ℝ, (∀ j, j ∉ st.V → h j = 0) → (∀ j, j ∉ st.V → h' j = 0) →
          fderiv ℝ (fun y => fderiv ℝ (fun y' => u A { st with x := y' } i σ) y h) st.x h' =
            -(1 / st.r i ^ 2) * ∑ j, p A st i j * h j * h' j) ∧
        Real.sqrt (∑ j, gradU A st i σ j ^ 2) ≤ 2 ∧
        (∀ j, gradU A st i σ j ^ 2 ≤ 2 * p A st i j / st.r i ^ 2) ∧
        (∀ j, p A st i j / st.r i ^ 2 ≤ 1 / K) := by
  intro m n A st hcl i σ hmed
  obtain ⟨hx1', _, hT, hspread, hscale, _⟩ := hcl
  obtain ⟨hq1, _, _⟩ := hscale i hmed
  have hK : K = 16 := rfl
  have hr2 : 0 < st.r i ^ 2 := lt_of_lt_of_le hmed.1 hq1
  have hfd : ∀ y h : Fin n → ℝ, fderiv ℝ (fun y => u A { st with x := y } i σ) y h =
      sgn σ * (∑ j ∈ st.T i, A i j * h j) / st.r i
        - (∑ j ∈ st.T i, A i j ^ 2 * y j * h j) / st.r i ^ 2 := by
    intro y h
    have hx : ∀ j : Fin n, HasFDerivAt (fun y : Fin n → ℝ => y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) y :=
      fun j => hasFDerivAt_apply j y
    have hd := (HasFDerivAt.fun_sum (u := st.T i) fun j _ =>
      (hx j).const_mul (A i j)).const_add (st.c i)
    have hG := HasFDerivAt.fun_sum (u := st.T i) fun j _ =>
      (((hx j).pow 2).const_sub 1).const_mul (A i j ^ 2)
    have hu := ((((hd.const_mul (sgn σ)).sub_const (2 * K ^ 3)).mul_const (st.r i)⁻¹).add
      (hG.mul_const (2 * st.r i ^ 2)⁻¹)).add_const (12 * K)
    have e : (fun y => u A { st with x := y } i σ) = fun y : Fin n → ℝ =>
        (sgn σ * (st.c i + ∑ j ∈ st.T i, A i j * y j) - 2 * K ^ 3) * (st.r i)⁻¹
          + (∑ j ∈ st.T i, A i j ^ 2 * (1 - y j ^ 2)) * (2 * st.r i ^ 2)⁻¹ + 12 * K := by
      funext y
      simp only [u, VecBalPoly.d, VecBalPoly.G, div_eq_mul_inv]
    rw [e]
    erw [hu.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul]
    have : ∑ j ∈ st.T i, A i j ^ 2 * -(((2 : ℕ) : ℝ) * y j ^ (2 - 1) * h j)
        = -2 * ∑ j ∈ st.T i, A i j ^ 2 * y j * h j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [this]
    ring
  have hsumT : ∀ f : Fin n → ℝ, (∀ j, j ∉ st.T i → f j = 0) → ∑ j, f j = ∑ j ∈ st.T i, f j :=
    fun f hf => (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j hj).symm
  have hgj : ∀ j, gradU A st i σ j = if j ∈ st.T i then
      sgn σ * A i j / st.r i - A i j ^ 2 * st.x j / st.r i ^ 2 else 0 := by
    intro j
    by_cases hj : j ∈ st.T i
    · simp [gradU, hT i hj, p, VecBalPoly.b, hj]
    · simp [gradU, p, VecBalPoly.b, hj]
  have hpj : ∀ j, p A st i j = if j ∈ st.T i then A i j ^ 2 else 0 := by
    intro j; simp only [p, VecBalPoly.b]; split_ifs <;> simp
  have hbound : ∀ j, p A st i j / st.r i ^ 2 ≤ 1 / K := by
    intro j
    rw [hpj]
    split_ifs with hj
    · have h1 := hspread i j hj
      rw [div_le_iff₀ hr2]
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, one_mul, hK]
      exact div_le_div_of_nonneg_right hq1 (by norm_num)
    · rw [zero_div, hK]; norm_num
  have hsq : ∀ j, gradU A st i σ j ^ 2 ≤ 2 * p A st i j / st.r i ^ 2 := by
    intro j
    rw [hgj, hpj]
    split_ifs with hj
    · have hr : st.r i ≠ 0 := fun h => by simp [h] at hr2
      set t := A i j / st.r i with ht
      have ht2 : t ^ 2 ≤ 1 / 16 := by
        have := hbound j
        rw [hpj, if_pos hj, hK] at this
        rwa [ht, div_pow]
      have htx : (t * st.x j) ^ 2 ≤ 1 / 16 := by
        have hx1 : st.x j ^ 2 ≤ 1 := by
          exact (sq_le_one_iff_abs_le_one _).2 (hx1' j)
        rw [mul_pow]
        exact le_trans (mul_le_of_le_one_right (sq_nonneg _) hx1) ht2
      have e : sgn σ * A i j / st.r i - A i j ^ 2 * st.x j / st.r i ^ 2
          = t * (sgn σ - t * st.x j) := by
        rw [ht]; field_simp
      have e2 : 2 * A i j ^ 2 / st.r i ^ 2 = t ^ 2 * 2 := by rw [ht, div_pow]; ring
      rw [e, e2, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have habs : |t * st.x j| ≤ 1 / 4 :=
        abs_le_of_sq_le_sq (le_trans htx (by norm_num)) (by norm_num)
      obtain ⟨h1, h2⟩ := abs_le.1 habs
      cases σ <;> simp only [sgn] <;> nlinarith
    · simp
  refine ⟨?_, ?_, ?_, hsq, hbound⟩
  · intro h _
    rw [hfd]
    simp only [dotProduct]
    rw [hsumT (fun j => gradU A st i σ j * h j) (fun j hj => by simp [hgj, hj])]
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [hgj, if_pos hj]; ring
  · intro h h' _ _
    have e : (fun y => fderiv ℝ (fun y' => u A { st with x := y' } i σ) y h) =
        fun y : Fin n → ℝ => sgn σ * (∑ j ∈ st.T i, A i j * h j) / st.r i
          - (∑ j ∈ st.T i, A i j ^ 2 * y j * h j) * (st.r i ^ 2)⁻¹ := by
      funext y; rw [hfd, div_eq_mul_inv (∑ j ∈ st.T i, A i j ^ 2 * y j * h j)]
    rw [e]
    have hx : ∀ j : Fin n, HasFDerivAt (fun y : Fin n → ℝ => y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) st.x :=
      fun j => hasFDerivAt_apply j st.x
    have h2 := ((HasFDerivAt.fun_sum (u := st.T i) fun j _ =>
      ((hx j).const_mul (A i j ^ 2)).mul_const (h j)).mul_const (st.r i ^ 2)⁻¹).const_sub
        (sgn σ * (∑ j ∈ st.T i, A i j * h j) / st.r i)
    erw [h2.fderiv]
    simp only [_root_.neg_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [hsumT (fun j => p A st i j * h j * h' j) (fun j hj => by simp [hpj, hj])]
    have : ∑ j ∈ st.T i, h j * (A i j ^ 2 * h' j) = ∑ j ∈ st.T i, p A st i j * h j * h' j :=
      Finset.sum_congr rfl fun j hj => by rw [hpj, if_pos hj]; ring
    rw [this]; ring
  · rw [Real.sqrt_le_left (by norm_num)]
    calc ∑ j, gradU A st i σ j ^ 2 ≤ ∑ j, 2 * p A st i j / st.r i ^ 2 :=
          Finset.sum_le_sum fun j _ => hsq j
      _ = 2 * q A st i / st.r i ^ 2 := by rw [← Finset.sum_div, ← Finset.mul_sum, sum_p]
      _ ≤ 2 ^ 2 := by rw [div_le_iff₀ hr2]; linarith

end
end

theorem solution : type_of% @VecBalPoly.chk_eq_4_5 := @VecBalPoly.chk_eq_4_5
