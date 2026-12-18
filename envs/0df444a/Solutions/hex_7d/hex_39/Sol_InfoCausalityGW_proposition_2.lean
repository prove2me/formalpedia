-- Prove2me | solution 1 for InfoCausalityGW.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:01:56.254893+00:00
-- url     : https://prove2.me/submissions/d6e0c4bb-e0bf-4235-adfc-e46ee949fd3d

import Mathlib
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

open InfoCausalityGW
open scoped BigOperators InnerProductSpace
open Classical

namespace InfoCausalityGW.Prop2

/-- For `0 ≤ T` and `0 ≤ S` with `S + T = 1` (so `0 ≤ T ≤ 1`), `‖Tψ‖² ≤ re ⟨ψ, Tψ⟩`. -/
lemma norm_sq_le_of_pos {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T S : H →L[ℂ] H) (hT : T.IsPositive) (hS : S.IsPositive) (hTS : S + T = 1) (ψ : H) :
    ‖T ψ‖ ^ 2 ≤ RCLike.re ⟪ψ, T ψ⟫_ℂ := by
  have hS' : S (T ψ) = T ψ - T (T ψ) := by
    have := congrArg (fun F : H →L[ℂ] H => F (T ψ)) hTS
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at this
    rw [eq_sub_iff_add_eq]
    exact this
  have ha := hT.re_inner_nonneg_left (ψ - T ψ)
  have hb := hS.re_inner_nonneg_left (T ψ)
  rw [hS'] at hb
  simp only [map_sub, inner_sub_left, inner_sub_right] at ha hb
  have e1 : ⟪T (T ψ), ψ⟫_ℂ = ⟪T ψ, T ψ⟫_ℂ := hT.inner_left_eq_inner_right _ _
  have e2 : ⟪T ψ, ψ⟫_ℂ = ⟪ψ, T ψ⟫_ℂ := hT.inner_left_eq_inner_right _ _
  rw [e1, e2] at ha
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  linarith

lemma Pm10 (m : ℕ) (x y : Fin m) :
    Pm m 1 0 x y = if x.val + y.val = m then 1 / (m : ℝ) else 0 := by
  unfold Pm
  by_cases h : x.val + y.val = m
  · rw [if_pos (by omega), if_pos h]
    simp
  · rw [if_neg (by omega), if_neg h]
    simp

lemma PmA (m : ℕ) (x y : Fin m) : ∑ b, Pm m 1 b x y = 1 / (m : ℝ) := by
  rw [Fin.sum_univ_two]
  unfold Pm
  by_cases h : (x.val + 1) + (y.val + 1) = m + 2
  · simp [h]
  · simp [h]

lemma PmB (m : ℕ) (x y : Fin m) : ∑ a, Pm m a 0 x y = 1 / (m : ℝ) := by
  rw [Fin.sum_univ_two]
  unfold Pm
  by_cases h : (x.val + 1) + (y.val + 1) = m + 2
  · simp [h]
  · simp [h]

end InfoCausalityGW.Prop2

open InfoCausalityGW.Prop2

/-- **Proposition 2** (arXiv:2610.06604v1, p. 8). For every `m ≥ 2`, `P_m ∉ Q_c`. -/
theorem solution (m : ℕ) (hm : 2 ≤ m) : Pm m ∉ QuantumCommuting := by
  rintro ⟨H, _, _, _, ψ, A, B, hψ, hApos, hAsum, hBpos, hBsum, hcomm, hP⟩
  have hm0 : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set y0 : Fin m := ⟨0, by omega⟩ with hy0
  -- one-party expectations
  have hA1 : ∀ x : Fin m, RCLike.re ⟪ψ, A x 1 ψ⟫_ℂ = 1 / m := by
    intro x
    rw [← PmA m x y0]
    simp only [hP]
    calc RCLike.re ⟪ψ, A x 1 ψ⟫_ℂ = RCLike.re ⟪ψ, A x 1 ((∑ b, B y0 b) ψ)⟫_ℂ := by
          rw [hBsum y0, ContinuousLinearMap.one_apply]
      _ = ∑ b, RCLike.re ⟪ψ, A x 1 (B y0 b ψ)⟫_ℂ := by
          rw [ContinuousLinearMap.sum_apply, map_sum, inner_sum, map_sum]
  have hB0 : ∀ y : Fin m, RCLike.re ⟪ψ, B y 0 ψ⟫_ℂ = 1 / m := by
    intro y
    rw [← PmB m y0 y]
    simp only [hP]
    calc RCLike.re ⟪ψ, B y 0 ψ⟫_ℂ = RCLike.re ⟪ψ, (∑ a, A y0 a) (B y 0 ψ)⟫_ℂ := by
          rw [hAsum y0, ContinuousLinearMap.one_apply]
      _ = ∑ a, RCLike.re ⟪ψ, A y0 a (B y 0 ψ)⟫_ℂ := by
          rw [ContinuousLinearMap.sum_apply, inner_sum, map_sum]
  -- the vectors `u_x = A_{1|x} ψ` and `v_y = B_{0|y} ψ`
  have huv : ∀ x y : Fin m, RCLike.re ⟪A x 1 ψ, B y 0 ψ⟫_ℂ =
      if x.val + y.val = m then 1 / (m : ℝ) else 0 := by
    intro x y
    rw [(hApos x 1).inner_left_eq_inner_right, ← hP, Pm10]
  have hnu : ∀ x : Fin m, ‖A x 1 ψ‖ ^ 2 ≤ 1 / m := by
    intro x
    rw [← hA1 x]
    refine norm_sq_le_of_pos (A x 1) (A x 0) (hApos x 1) (hApos x 0) ?_ ψ
    have := hAsum x
    rwa [Fin.sum_univ_two] at this
  have hnv : ∀ y : Fin m, ‖B y 0 ψ‖ ^ 2 ≤ 1 / m := by
    intro y
    rw [← hB0 y]
    refine norm_sq_le_of_pos (B y 0) (B y 1) (hBpos y 0) (hBpos y 1) ?_ ψ
    have := hBsum y
    rw [Fin.sum_univ_two] at this
    rw [add_comm]
    exact this
  -- `u_x = v_y` when `x + y = m + 2` (labels), i.e. `x.val + y.val = m`
  have heq : ∀ x y : Fin m, x.val + y.val = m → A x 1 ψ = B y 0 ψ := by
    intro x y hxy
    have h1 := norm_sub_sq (𝕜 := ℂ) (A x 1 ψ) (B y 0 ψ)
    rw [huv x y, if_pos hxy] at h1
    have h2 : ‖A x 1 ψ - B y 0 ψ‖ ^ 2 ≤ 0 := by
      rw [h1]
      linarith [hnu x, hnv y]
    have h3 : ‖A x 1 ψ - B y 0 ψ‖ = 0 := by
      have := sq_nonneg ‖A x 1 ψ - B y 0 ψ‖
      nlinarith [norm_nonneg (A x 1 ψ - B y 0 ψ)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  -- orthogonality of the `u_x`
  have hortho_aux : ∀ x x' : Fin m, x ≠ x' → 1 ≤ x'.val →
      RCLike.re ⟪A x 1 ψ, A x' 1 ψ⟫_ℂ = 0 := by
    intro x x' hne h1
    have hlt : m - x'.val < m := by omega
    rw [heq x' ⟨m - x'.val, hlt⟩ (by simp only; omega), huv, if_neg]
    intro h
    apply hne
    apply Fin.ext
    simp only at h
    omega
  have hortho : ∀ x x' : Fin m, x ≠ x' → RCLike.re ⟪A x 1 ψ, A x' 1 ψ⟫_ℂ = 0 := by
    intro x x' hne
    by_cases h1 : 1 ≤ x'.val
    · exact hortho_aux x x' hne h1
    · have h2 : 1 ≤ x.val := by
        by_contra h2
        apply hne
        apply Fin.ext
        omega
      rw [inner_re_symm]
      exact hortho_aux x' x (Ne.symm hne) h2
  have hortho0 : ∀ x : Fin m, RCLike.re ⟪A x 1 ψ, B y0 0 ψ⟫_ℂ = 0 := by
    intro x
    rw [huv, if_neg]
    have := x.isLt
    simp only [hy0]
    omega
  -- the `m + 1` vectors
  let f : Option (Fin m) → H := fun o => match o with
    | none => B y0 0 ψ
    | some x => A x 1 ψ
  have hf_ortho : ∀ o o' : Option (Fin m), o ≠ o' → RCLike.re ⟪f o, f o'⟫_ℂ = 0 := by
    intro o o' hne
    rcases o with _ | x <;> rcases o' with _ | x'
    · exact absurd rfl hne
    · show RCLike.re ⟪B y0 0 ψ, A x' 1 ψ⟫_ℂ = 0
      rw [inner_re_symm]
      exact hortho0 x'
    · exact hortho0 x
    · exact hortho x x' (fun h => hne (by rw [h]))
  have hf_norm : ∀ o, ‖f o‖ ^ 2 ≤ 1 / m := by
    intro o
    rcases o with _ | x
    · exact hnv y0
    · exact hnu x
  have hf_psi : ∀ o, RCLike.re ⟪ψ, f o⟫_ℂ = 1 / m := by
    intro o
    rcases o with _ | x
    · exact hB0 y0
    · exact hA1 x
  -- Cauchy–Schwarz against `w = Σ_o f o`
  set w : H := ∑ o, f o with hw
  have hcard : (Fintype.card (Option (Fin m)) : ℝ) = m + 1 := by
    simp [Fintype.card_option]
  have hpsiw : RCLike.re ⟪ψ, w⟫_ℂ = (m + 1) * (1 / m) := by
    rw [hw, inner_sum, map_sum]
    simp only [hf_psi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hww : ‖w‖ ^ 2 ≤ (m + 1) * (1 / m) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hw, sum_inner, map_sum]
    have : ∀ o, RCLike.re ⟪f o, ∑ o', f o'⟫_ℂ = ‖f o‖ ^ 2 := by
      intro o
      rw [inner_sum, map_sum, Finset.sum_eq_single o]
      · exact inner_self_eq_norm_sq (𝕜 := ℂ) _
      · intro o' _ hne
        exact hf_ortho o o' (Ne.symm hne)
      · intro h
        exact absurd (Finset.mem_univ o) h
    simp only [this]
    calc ∑ o, ‖f o‖ ^ 2 ≤ ∑ _o : Option (Fin m), 1 / (m : ℝ) :=
          Finset.sum_le_sum fun o _ => hf_norm o
      _ = (m + 1) * (1 / m) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hcs : RCLike.re ⟪ψ, w⟫_ℂ ≤ ‖w‖ := by
    have := re_inner_le_norm (𝕜 := ℂ) ψ w
    rwa [hψ, one_mul] at this
  have hpos : 0 ≤ RCLike.re ⟪ψ, w⟫_ℂ := by
    rw [hpsiw]
    positivity
  have hsq : (RCLike.re ⟪ψ, w⟫_ℂ) ^ 2 ≤ ‖w‖ ^ 2 := by
    exact pow_le_pow_left₀ hpos hcs 2
  rw [hpsiw] at hsq
  have hgt : 1 < (m + 1) * (1 / (m : ℝ)) := by
    rw [mul_one_div, lt_div_iff₀ hm0]
    linarith
  nlinarith [hww, hsq, hgt]
