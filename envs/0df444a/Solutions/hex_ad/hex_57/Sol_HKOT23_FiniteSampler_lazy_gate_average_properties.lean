-- Prove2me | solution 1 for HKOT23.FiniteSampler.lazy_gate_average_properties
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:45:57.830298+00:00
-- url     : https://prove2.me/submissions/f54f2ac4-276a-49b9-affb-edffb379f45d

import Mathlib

set_option autoImplicit false
set_option linter.all false

open ContinuousLinearMap InnerProductSpace

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Type*} [Fintype J] (N : ℕ) (hN : 0 < N)
    (emb : J ↪ Fin N) (V : Fin N → E →ₗᵢ[ℂ] E)
    (τ : Equiv.Perm (Fin N))
    (hInv : ∀ j x y, inner ℂ (V j x) y = inner ℂ x (V (τ j) y))
    (idle : ∀ j, j ∉ Set.range emb → ∀ x, V j x = x)
    (hHalf : 2*Fintype.card J ≤ N) :
    let T : E →L[ℂ] E := (N:ℂ)⁻¹ • ∑ j, (V j).toContinuousLinearMap
    T.IsSymmetric ∧ (∀ x, 0 ≤ (inner ℂ (T x) x).re) ∧
      ∀ x, (∑ j : J, ‖V (emb j) x-x‖^2) = ∑ j : Fin N, ‖V j x-x‖^2 := by
  classical
  intro T
  have hc : (starRingEnd ℂ) ((N:ℂ)⁻¹) = (N:ℂ)⁻¹ := by simp
  have app (x : E) : T x = (N:ℂ)⁻¹ • ∑ j, V j x := by
    simp [T,ContinuousLinearMap.sum_apply]
  refine ⟨?_,?_,?_⟩
  · intro x y
    change inner ℂ (T x) y = inner ℂ x (T y)
    rw [app,app,inner_smul_left,inner_smul_right,hc,sum_inner,inner_sum]
    congr 1
    simp_rw [hInv]
    exact Fintype.sum_equiv τ (fun j => inner ℂ x (V (τ j) y)) (fun j => inner ℂ x (V j y)) (by simp)
  · intro x
    have H (j : Fin N) : -(‖x‖^2) ≤ (inner ℂ (V j x) x).re := by
      calc
        _ = -(‖V j x‖ * ‖x‖) := by rw [LinearIsometry.norm_map]; ring
        _ ≤ -‖inner ℂ (V j x) x‖ := neg_le_neg (norm_inner_le_norm _ _)
        _ ≤ _ := (abs_le.mp (Complex.abs_re_le_norm _)).1
    let A : Finset (Fin N) := Finset.univ.map emb
    have hCard : A.card = Fintype.card J := by simp [A]
    have hCard' : Aᶜ.card = N - Fintype.card J := by simp [Finset.card_compl,hCard]
    have hRight :
        (∑ j ∈ Aᶜ, (inner ℂ (V j x) x).re) = ((N - Fintype.card J : ℕ):ℝ)*‖x‖^2 := by
      calc
        _ = ∑ _j ∈ Aᶜ, ‖x‖^2 := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          have h : j ∉ Set.range emb := by simpa [A] using hj
          rw [idle j h,norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re]
        _ = _ := by simp [hCard']
    have hLeft : -(Fintype.card J:ℝ)*‖x‖^2 ≤ ∑ j ∈ A, (inner ℂ (V j x) x).re := by
      calc
        _ = ∑ _j ∈ A, -‖x‖^2 := by simp [hCard]
        _ ≤ _ := Finset.sum_le_sum (fun j _ => H j)
    have hSum : 0 ≤ ∑ j : Fin N, (inner ℂ (V j x) x).re := by
      rw [← Finset.sum_add_sum_compl A, hRight]
      have hCardLe : (Fintype.card J:ℝ) ≤ ((N - Fintype.card J : ℕ):ℝ) := by
        exact_mod_cast (show Fintype.card J ≤ N - Fintype.card J by omega)
      have := mul_le_mul_of_nonneg_right hCardLe (sq_nonneg ‖x‖)
      linarith
    rw [app,inner_smul_left,hc,sum_inner]
    simp only [Complex.mul_re,Complex.inv_re,Complex.inv_im,Complex.natCast_re,Complex.natCast_im,
      neg_zero,zero_div,zero_mul,sub_zero]
    rw [Complex.re_sum]
    apply mul_nonneg _ hSum
    apply div_nonneg
    · exact Nat.cast_nonneg N
    · exact Complex.normSq_nonneg _
  · intro x
    let A : Finset (Fin N) := Finset.univ.map emb
    have hRight : (∑ j ∈ Aᶜ, ‖V j x-x‖^2) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have h : j ∉ Set.range emb := by simpa [A] using hj
      rw [idle j h,sub_self,norm_zero]
      norm_num
    rw [← Finset.sum_add_sum_compl A,hRight,add_zero]
    simp [A]
