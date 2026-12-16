-- Prove2me | solution 1 for NearestDSM.theorem_3_17_one_step
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-15T23:04:37.111795+00:00
-- url     : https://prove2.me/submissions/1f189247-7758-44bb-9cef-8bbab6009487

import Mathlib
import Definitions.hex_f3.hex_8e.Def_NearestDSM_solSet
import Definitions.hex_d5.hex_04.Def_NearestDSM_IsVertexSelector
import Definitions.hex_50.hex_74.Def_NearestDSM_newtonStep
import Theorems.hex_26.hex_84.Thm_NearestDSM_theorem_1_1
import Theorems.hex_38.hex_c2.Thm_NearestDSM_lemma_3_3
import Theorems.hex_53.hex_5b.Thm_NearestDSM_lemma_3_12
import Theorems.hex_0b.hex_3f.Thm_NearestDSM_lemma_3_16
import Theorems.hex_4c.hex_9d.Thm_NearestDSM_display_3_25
import Theorems.hex_68.hex_51.Thm_NearestDSM_corollary_3_11

open Matrix NearestDSM

private lemma fres_continuous {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Continuous (Fres Xh) := by
  unfold Fres Xmat Ymat
  simp only [Matrix.mulVec, dotProduct]
  refine (PiLp.continuous_toLp 2 _).comp (Continuous.sub (continuous_pi fun i => ?_) continuous_const)
  refine continuous_finsetSum _ fun p _ => continuous_const.mul (Continuous.max ?_ continuous_const)
  refine continuous_const.add (continuous_finsetSum _ fun j _ => continuous_const.mul ?_)
  exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)

private lemma mulVec_norm_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : EuclideanSpace ℝ β) :
    ‖WithLp.toLp 2 (M *ᵥ WithLp.ofLp v)‖ ≤ Real.sqrt (∑ i, ∑ j, M i j ^ 2) * ‖v‖ := by
  have hS : 0 ≤ ∑ i, ∑ j, M i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt hS, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  calc ∑ i, (WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) i) ^ 2
      = ∑ i, (∑ j, M i j * v j) ^ 2 := rfl
    _ ≤ ∑ i, (∑ j, M i j ^ 2) * (∑ j, v j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ i, ∑ j, M i j ^ 2) * ∑ j, v j ^ 2 := by rw [← Finset.sum_mul]

private lemma isMaximalM_Mmax {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : Dual n) :
    IsMaximalM Xh y (Mmax Xh y) := by
  refine ⟨fun a b => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun a b h => if_pos h⟩
  · simp [Mmax, h.le]
  · simp [Mmax, h]
  · simp [Mmax, not_le.mpr h]

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∃ ε > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ C < 1 ∧
      ∀ σ : Dual n → Dual n, IsVertexSelector Xh σ → ∀ y : Dual n,
        Metric.infDist y (solSet Xh) < ε →
          Metric.infDist (newtonStep Xh σ y) (solSet Xh) ≤
            C * Metric.infDist y (solSet Xh) ^ 2 := by
  classical
  obtain ⟨X, ⟨hX1, hX2⟩, _⟩ := (theorem_1_1 Xh).1
  obtain ⟨y0, _, hy0_F⟩ := ((theorem_1_1 Xh).2 X).mp ⟨hX1, hX2⟩
  obtain ⟨ys, hsol_eq⟩ := lemma_3_3 Xh
  have hy0_eq : Xmat Xh y0 = Xmat Xh ys :=
    show y0 ∈ equivClass Xh ys from hsol_eq ▸ show y0 ∈ solSet Xh from hy0_F
  have hys_F : Fres Xh ys = 0 := (by simp [Fres, hy0_eq] : Fres Xh ys = Fres Xh y0).trans hy0_F
  have hsol_ne : (solSet Xh).Nonempty := ⟨y0, hy0_F⟩
  have hext_ne : (Set.extremePoints ℝ (solSet Xh)).Nonempty := hsol_eq ▸ lemma_3_12 Xh ys
  have hsol_closed : IsClosed (solSet Xh) := isClosed_singleton.preimage (fres_continuous Xh)
  obtain ⟨ε₀, hε₀_pos, κ, hκ_pos, hlem⟩ := lemma_3_16 Xh ys hys_F
  let binMat : (Fin (n + 1) × Fin (n + 1) → Bool) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun b a c => if b (a, c) then 1 else 0
  let β : ℝ := 1 + ∑ b : Fin (n + 1) × Fin (n + 1) → Bool,
    Real.sqrt (∑ i, ∑ j, ((Vmat (binMat b))⁻¹ i j) ^ 2)
  have hβ_pos : 0 < β := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  let η : ℝ := 1 / (2 * β * (2 * κ) ^ 2)
  have hη_pos : 0 < η := by positivity
  obtain ⟨ε₁, hε₁_pos, hdisp⟩ := display_3_25 Xh η hη_pos
  refine ⟨min (ε₀ / 2) (ε₁ / (2 * κ)), lt_min (half_pos hε₀_pos) (div_pos hε₁_pos (by positivity)),
    1 / 2, by norm_num, by norm_num, fun σ hσ y hy_lt => ?_⟩
  by_cases hFy : Fres Xh y = 0
  · have hstep : newtonStep Xh σ y = y := if_pos hFy
    rw [hstep, Metric.infDist_zero_of_mem (show y ∈ solSet Xh from hFy)]
    positivity
  · set d := Metric.infDist y (solSet Xh)
    have hd_pos : 0 < d := (hsol_closed.notMem_iff_infDist_pos hsol_ne).mp hFy
    have hd_lt1 : d < ε₀ / 2 := hy_lt.trans_le (min_le_left _ _)
    have hd_lt2 : d < ε₁ / (2 * κ) := hy_lt.trans_le (min_le_right _ _)
    have h_ext_dist : Metric.infDist (σ y) (Set.extremePoints ℝ (solSet Xh)) < κ * (2 * d) := by
      rw [hsol_eq]
      exact (hlem (2 * d) (by linarith) (by linarith) y (by rw [← hsol_eq]; linarith)).2
        (σ y) (hσ y)
    obtain ⟨zs, hzs_ext, hzs_dist⟩ := (Metric.infDist_lt_iff hext_ne).mp h_ext_dist
    have hzs_sol : zs ∈ solSet Xh := hzs_ext.1
    have hzs_F : Fres Xh zs = 0 := hzs_sol
    have hnorm_lt : ‖σ y - zs‖ < ε₁ := by
      rw [← dist_eq_norm]
      have h1 : κ * (2 * d) < ε₁ := by
        calc κ * (2 * d) = (2 * κ) * d := by ring
          _ < (2 * κ) * (ε₁ / (2 * κ)) := mul_lt_mul_of_pos_left hd_lt2 (by positivity)
          _ = ε₁ := by field_simp
      exact hzs_dist.trans h1
    have hmax := isMaximalM_Mmax Xh (σ y)
    let V := Vmat (Mmax Xh (σ y))
    have herr := hdisp zs hzs_ext (σ y) hnorm_lt V ⟨Mmax Xh (σ y), hmax.1, rfl⟩
    have hV_det : V.det ≠ 0 := (corollary_3_11 Xh y (σ y) (hσ y)).2 (Mmax Xh (σ y)) hmax
    have hV_mul : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_det)
    let err : Dual n := Fres Xh zs - Fres Xh (σ y) - WithLp.toLp 2 (V *ᵥ WithLp.ofLp (zs - σ y))
    have hstep_eq : newtonStep Xh σ y - zs = WithLp.toLp 2 (V⁻¹ *ᵥ WithLp.ofLp err) := by
      have hns : newtonStep Xh σ y = σ y - WithLp.toLp 2 (V⁻¹ *ᵥ WithLp.ofLp (Fres Xh (σ y))) :=
        if_neg hFy
      apply WithLp.ofLp_injective
      rw [hns]
      change WithLp.ofLp (σ y) - V⁻¹ *ᵥ WithLp.ofLp (Fres Xh (σ y)) - WithLp.ofLp zs =
        V⁻¹ *ᵥ (WithLp.ofLp (Fres Xh zs) - WithLp.ofLp (Fres Xh (σ y)) -
          V *ᵥ (WithLp.ofLp zs - WithLp.ofLp (σ y)))
      rw [hzs_F, WithLp.ofLp_zero, zero_sub]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hV_mul,
        Matrix.one_mulVec]
      abel
    have hV_bound : Real.sqrt (∑ i, ∑ j, (V⁻¹ i j) ^ 2) ≤ β := by
      let b : Fin (n + 1) × Fin (n + 1) → Bool := fun p => decide (0 ≤ Ymat Xh (σ y) p.1 p.2)
      have hM_eq : Mmax Xh (σ y) = binMat b := by ext i j; simp [Mmax, binMat, b]
      have hle := Finset.single_le_sum
        (fun s _ => Real.sqrt_nonneg (∑ i, ∑ j, ((Vmat (binMat s))⁻¹ i j) ^ 2))
        (Finset.mem_univ b)
      dsimp only [β, V]
      rw [hM_eq]
      linarith
    have hnorm_step : ‖newtonStep Xh σ y - zs‖ ≤ β * ‖err‖ :=
      hstep_eq ▸ (mulVec_norm_le V⁻¹ err).trans
        (mul_le_mul_of_nonneg_right hV_bound (norm_nonneg err))
    have hdist_le : Metric.infDist (newtonStep Xh σ y) (solSet Xh) ≤ ‖newtonStep Xh σ y - zs‖ :=
      dist_eq_norm (newtonStep Xh σ y) zs ▸ Metric.infDist_le_dist_of_mem hzs_sol
    have hzs_symm : ‖zs - σ y‖ ≤ 2 * κ * d := by
      rw [norm_sub_rev, ← dist_eq_norm]; linarith
    calc Metric.infDist (newtonStep Xh σ y) (solSet Xh)
        ≤ ‖newtonStep Xh σ y - zs‖ := hdist_le
      _ ≤ β * ‖err‖ := hnorm_step
      _ ≤ β * (η * ‖zs - σ y‖ ^ 2) := mul_le_mul_of_nonneg_left herr hβ_pos.le
      _ ≤ β * (η * (2 * κ * d) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hzs_symm 2) hη_pos.le) hβ_pos.le
      _ = (1 / 2) * d ^ 2 := by
          dsimp only [η]
          have hκ_ne : κ ≠ 0 := hκ_pos.ne'
          have hβ_ne : β ≠ 0 := hβ_pos.ne'
          field_simp
