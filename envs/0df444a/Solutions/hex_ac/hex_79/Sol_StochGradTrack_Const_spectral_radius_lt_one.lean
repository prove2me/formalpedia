-- Prove2me | solution 1 for StochGradTrack.Const.spectral_radius_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T12:00:35.092235+00:00
-- url     : https://prove2.me/submissions/80c5a46c-ef97-4327-bb9c-d96b9e0309e7

import Mathlib
import Definitions.hex_5a.hex_76.Def_StochGradTrack_Const_Matrix

open Matrix

/-- A positive vector `y` with `A y ≤ c y` bounds every eigenvalue of a nonnegative matrix by `c`. -/
theorem sgt_eig_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) (c : ℝ) (hc : ∀ i, (A *ᵥ y) i ≤ c * y i)
    (μ : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) (h : (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) :
    ‖μ‖ ≤ c := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact ⟨j, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / y j) hne
  set t := ‖v i‖ / y i with ht
  have hle : ∀ j, ‖v j‖ ≤ t * y j := fun j => by
    have := hi j (Finset.mem_univ _)
    rwa [div_le_iff₀ (hy j)] at this
  have hvi : 0 < ‖v i‖ := by
    by_contra h0
    push Not at h0
    apply hv
    funext j
    have := hle j
    have ht0 : t = 0 := by rw [ht, le_antisymm h0 (norm_nonneg _), zero_div]
    rw [ht0, zero_mul] at this
    simpa using le_antisymm this (norm_nonneg _)
  have hrow := congrFun h i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_apply] at hrow
  have key : ‖μ‖ * ‖v i‖ ≤ c * ‖v i‖ := by
    calc ‖μ‖ * ‖v i‖ = ‖∑ j, (algebraMap ℝ ℂ) (A i j) * v j‖ := by rw [hrow, norm_mul]
      _ ≤ ∑ j, ‖(algebraMap ℝ ℂ) (A i j) * v j‖ := norm_sum_le _ _
      _ = ∑ j, A i j * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
      _ ≤ ∑ j, A i j * (t * y j) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (hA i j)
      _ = t * (A *ᵥ y) i := by
          simp only [mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ t * (c * y i) := by
          have : 0 ≤ t := div_nonneg (norm_nonneg _) (hy i).le
          exact mul_le_mul_of_nonneg_left (hc i) this
      _ = c * ‖v i‖ := by rw [ht]; field_simp [(hy i).ne']
  exact le_of_mul_le_mul_right key hvi

theorem sgt_specRad_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) (c : ℝ) (hc : ∀ i, (A *ᵥ y) i ≤ c * y i) :
    spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal c := by
  refine iSup₂_le fun μ hμ => ?_
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨v, hv, hmv⟩ := hμ
  have h : (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec,
      sub_eq_zero] at hmv
    exact hmv.symm
  have := sgt_eig_le A hA y hy c hc μ v hv h
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  exact ENNReal.ofReal_le_ofReal this

theorem solution (Γ α β μ L n ρ w : ℝ) (hΓ : 1 < Γ) (hα : 0 < α)
    (hαμ : α * μ < 1) (hμ : 0 < μ) (hL : 0 < L) (hn : 0 < n) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hw : 0 ≤ w) (hβ : 0 < β)
    (h23 : (StochGradTrack.Const.Agen α β μ L n ρ w) 2 2 = (1 + ρ ^ 2) / 2)
    (h24 : (StochGradTrack.Const.Agen α β μ L n ρ w) 1 2 * (StochGradTrack.Const.Agen α β μ L n ρ w) 2 1
      ≤ 1 / Γ * (1 - (StochGradTrack.Const.Agen α β μ L n ρ w) 1 1) * (1 - (StochGradTrack.Const.Agen α β μ L n ρ w) 2 2))
    (h25 : (StochGradTrack.Const.Agen α β μ L n ρ w) 0 1 * (StochGradTrack.Const.Agen α β μ L n ρ w) 1 2 * (StochGradTrack.Const.Agen α β μ L n ρ w) 2 0
      ≤ 1 / (Γ + 1) * (1 - (StochGradTrack.Const.Agen α β μ L n ρ w) 0 0)
        * ((1 - (StochGradTrack.Const.Agen α β μ L n ρ w) 1 1) * (1 - (StochGradTrack.Const.Agen α β μ L n ρ w) 2 2) - (StochGradTrack.Const.Agen α β μ L n ρ w) 1 2 * (StochGradTrack.Const.Agen α β μ L n ρ w) 2 1)) :
    (Γ - 1) / (Γ + 1) * (1 - (StochGradTrack.Const.Agen α β μ L n ρ w) 0 0) * (1 - (StochGradTrack.Const.Agen α β μ L n ρ w) 1 1) * (1 - (StochGradTrack.Const.Agen α β μ L n ρ w) 2 2)
        ≤ (1 - StochGradTrack.Const.Agen α β μ L n ρ w).det ∧
      0 < (1 - StochGradTrack.Const.Agen α β μ L n ρ w).det ∧
      spectralRadius ℂ ((StochGradTrack.Const.Agen α β μ L n ρ w).map (algebraMap ℝ ℂ)) < 1 := by
  set A := StochGradTrack.Const.Agen α β μ L n ρ w with hAdef
  have e00 : A 0 0 = 1 - α * μ := by simp [hAdef, StochGradTrack.Const.Agen]
  have e01 : A 0 1 = α * L ^ 2 / (μ * n) * (1 + α * μ) := by simp [hAdef, StochGradTrack.Const.Agen]
  have e02 : A 0 2 = 0 := by simp [hAdef, StochGradTrack.Const.Agen]
  have e10 : A 1 0 = 0 := by simp [hAdef, StochGradTrack.Const.Agen]
  have e11 : A 1 1 = (1 + ρ ^ 2) / 2 := by simp [hAdef, StochGradTrack.Const.Agen]
  have e12 : A 1 2 = α ^ 2 * ((1 + ρ ^ 2) * ρ ^ 2 / (1 - ρ ^ 2)) := by
    simp [hAdef, StochGradTrack.Const.Agen]
  have e20 : A 2 0 = 2 * α * n * L ^ 3 := by simp [hAdef, StochGradTrack.Const.Agen]
  have e21 : A 2 1 = (1 / β + 2) * w ^ 2 * L ^ 2 + 3 * α * L ^ 3 := by
    simp [hAdef, StochGradTrack.Const.Agen]
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have n00 : 0 ≤ A 0 0 := by rw [e00]; linarith
  have n01 : 0 ≤ A 0 1 := by rw [e01]; positivity
  have n11 : 0 ≤ A 1 1 := by rw [e11]; positivity
  have n12 : 0 ≤ A 1 2 := by
    rw [e12]; have : 0 < 1 - ρ ^ 2 := by linarith
    positivity
  have n20 : 0 ≤ A 2 0 := by rw [e20]; positivity
  have n21 : 0 ≤ A 2 1 := by rw [e21]; positivity
  have n22 : 0 ≤ A 2 2 := by rw [h23]; positivity
  have hnn : ∀ i j, 0 ≤ A i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | assumption | (rw [e02]) | (rw [e10])
  set p := 1 - A 0 0 with hp
  set q := 1 - A 1 1 with hq
  set s := 1 - A 2 2 with hs
  have pp : 0 < p := by rw [hp, e00]; nlinarith
  have qp : 0 < q := by rw [hq, e11]; linarith
  have sp : 0 < s := by rw [hs, h23]; linarith
  set D := q * s - A 1 2 * A 2 1 with hD
  have hdet : (1 - A).det = p * D - A 0 1 * A 1 2 * A 2 0 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.sub_apply, one_apply_eq, one_apply_ne (by decide : (0 : Fin 3) ≠ 1),
      one_apply_ne (by decide : (0 : Fin 3) ≠ 2), one_apply_ne (by decide : (1 : Fin 3) ≠ 0),
      one_apply_ne (by decide : (1 : Fin 3) ≠ 2), one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
      one_apply_ne (by decide : (2 : Fin 3) ≠ 1), e02, e10]
    rw [hD, hq, hs]; ring
  have hΓ0 : 0 < Γ := by linarith
  have hDlb : (Γ - 1) / Γ * (q * s) ≤ D := by
    have : (Γ - 1) / Γ * (q * s) = q * s - 1 / Γ * q * s := by field_simp
    rw [this, hD]; linarith
  have hDpos : 0 < D := lt_of_lt_of_le (by have : 0 < Γ - 1 := by linarith
                                           positivity) hDlb
  have hdetlb : Γ / (Γ + 1) * (p * D) ≤ (1 - A).det := by
    have : Γ / (Γ + 1) * (p * D) = p * D - 1 / (Γ + 1) * p * D := by field_simp; ring
    rw [this, hdet]; linarith
  have part1 : (Γ - 1) / (Γ + 1) * p * q * s ≤ (1 - A).det := by
    refine le_trans ?_ hdetlb
    have h1 : (Γ - 1) / (Γ + 1) * p * q * s = Γ / (Γ + 1) * (p * ((Γ - 1) / Γ * (q * s))) := by
      field_simp
    rw [h1]
    have : 0 ≤ Γ / (Γ + 1) := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDlb pp.le) this
  have dpos : 0 < (1 - A).det := lt_of_lt_of_le (by have : 0 < Γ - 1 := by linarith
                                                    positivity) part1
  refine ⟨part1, dpos, ?_⟩
  set d := (1 - A).det with hd
  let y : Fin 3 → ℝ := ![D + A 0 1 * s + A 0 1 * A 1 2, A 1 2 * A 2 0 + p * s + p * A 1 2,
    q * A 2 0 + p * A 2 1 + A 0 1 * A 2 0 + p * q]
  have y0 : 0 < y 0 := by simp only [y, Matrix.cons_val_zero]; positivity
  have y1 : 0 < y 1 := by simp only [y, Matrix.cons_val_one, Matrix.cons_val_zero]; positivity
  have y2 : 0 < y 2 := by simp [y]; positivity
  have hy : ∀ i, 0 < y i := by intro i; fin_cases i <;> assumption
  set Y := y 0 + y 1 + y 2 with hY
  have Ypos : 0 < Y := by positivity
  have hAy : ∀ i, (A *ᵥ y) i = y i - d := by
    have hA22 : A 2 2 = 1 - s := by rw [hs]; ring
    have hA11 : A 1 1 = 1 - q := by rw [hq]; ring
    have hA00 : A 0 0 = 1 - p := by rw [hp]; ring
    intro i
    rw [hdet]
    fin_cases i <;>
      simp [y, mulVec, dotProduct, Fin.sum_univ_three, e02, e10, hA00, hA11, hA22, hD] <;> ring
  have hc : ∀ i, (A *ᵥ y) i ≤ (1 - d / Y) * y i := by
    intro i
    rw [hAy]
    have hyi : y i ≤ Y := by
      fin_cases i <;> simp only [hY, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    have : d / Y * y i ≤ d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ Ypos]
      exact mul_le_mul_of_nonneg_left hyi dpos.le
    linarith
  refine lt_of_le_of_lt (sgt_specRad_le A hnn y hy _ hc) ?_
  rw [ENNReal.ofReal_lt_one]
  have : 0 < d / Y := div_pos dpos Ypos
  linarith
