-- Prove2me | solution 1 for WassMMSE.Sandwich.theorem_4_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:19:39.361218+00:00
-- url     : https://prove2.me/submissions/7fad6acb-7bc1-411a-9fbb-08af1f22da8d

import Mathlib
import Definitions.hex_05.hex_7f.Def_WassMMSE_Sandwich_Setting

open MeasureTheory ProbabilityTheory
open WassMMSE.Sandwich

namespace WassMMSEDisproof

/-- If `𝕎₂(Q, P) ≤ ρ` then `‖id‖_{L²(Q)} ≤ ρ + ‖id‖_{L²(P)}` (Minkowski in `L²` of a coupling). -/
lemma wass_moment {d : ℕ} (Q P : Measure (E d)) (ρ : ℝ)
    (hW : WassersteinDRO.Gelbrich.wassersteinDistance 2 Q P ≤ ENNReal.ofReal ρ) :
    eLpNorm (fun x : E d => x) 2 Q ≤ ENNReal.ofReal ρ + eLpNorm (fun x : E d => x) 2 P := by
  unfold WassersteinDRO.Gelbrich.wassersteinDistance at hW
  set A := eLpNorm (fun x : E d => x) 2 Q
  set B := eLpNorm (fun x : E d => x) 2 P
  have key : ∀ π : Measure (E d × E d), π.map Prod.fst = Q ∧ π.map Prod.snd = P →
      (A - B) ^ (2:ℝ) ≤ ∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ (2:ℝ)) ∂π := by
    rintro π ⟨h1, h2⟩
    have hA : A = eLpNorm (fun z : E d × E d => z.1) 2 π := by
      simp only [A]
      rw [← h1, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
      rfl
    have hB : B = eLpNorm (fun z : E d × E d => z.2) 2 π := by
      simp only [B]
      rw [← h2, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
      rfl
    have htri : eLpNorm (fun z : E d × E d => z.1) 2 π ≤
        eLpNorm (fun z : E d × E d => z.1 - z.2) 2 π + eLpNorm (fun z : E d × E d => z.2) 2 π := by
      have := eLpNorm_add_le (μ := π) (p := 2) (f := fun z : E d × E d => z.1 - z.2)
        (g := fun z => z.2) (by fun_prop) (by fun_prop) (by norm_num)
      have he : ((fun z : E d × E d => z.1 - z.2) + fun z => z.2) = fun z => z.1 := by
        funext z; simp
      rwa [he] at this
    have hI : eLpNorm (fun z : E d × E d => z.1 - z.2) 2 π =
        (∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ (2:ℝ)) ∂π) ^ (1/2:ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      congr 1
      · apply lintegral_congr
        intro x
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ofReal_norm]
        norm_num
    have hle : A - B ≤ (∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ (2:ℝ)) ∂π) ^ (1/2:ℝ) := by
      rw [tsub_le_iff_right, hA, hB, ← hI]
      exact htri
    calc (A - B) ^ (2:ℝ)
        ≤ ((∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ (2:ℝ)) ∂π) ^ (1/2:ℝ)) ^ (2:ℝ) :=
          ENNReal.rpow_le_rpow hle (by norm_num)
      _ = ∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ (2:ℝ)) ∂π := by
          rw [← ENNReal.rpow_mul]; norm_num
  have h2 : (A - B) ^ (2:ℝ) ≤ ⨅ (π : Measure (E d × E d))
      (_ : π.map Prod.fst = Q ∧ π.map Prod.snd = P),
      ∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ (2:ℝ)) ∂π := le_iInf₂ key
  have h3 : A - B ≤ (⨅ (π : Measure (E d × E d))
      (_ : π.map Prod.fst = Q ∧ π.map Prod.snd = P),
      ∫⁻ x, ENNReal.ofReal (‖x.1 - x.2‖ ^ (2:ℝ)) ∂π) ^ (1/2:ℝ) := by
    calc A - B = ((A - B) ^ (2:ℝ)) ^ (1/2:ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow h2 (by norm_num)
  have h4 := h3.trans (by simpa using hW)
  calc A ≤ (A - B) + B := le_tsub_add
    _ ≤ ENNReal.ofReal ρ + B := by gcongr


lemma gauss_sq (S : Matrix (Fin 1) (Fin 1) ℝ) (hS : S.PosSemidef) :
    ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian (0 : E 1) S) = S 0 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : E 1)) hS (i := 0)
  have h1 : ∀ x : E 1, ‖x‖ ^ 2 = (x 0) ^ 2 := by
    intro x; rw [EuclideanSpace.real_norm_sq_eq]; simp
  simp_rw [h1]
  have key : ∫ y, y ^ 2 ∂(gaussianReal (WithLp.ofLp (0 : E 1) 0) (S 0 0).toNNReal) =
      ∫ x, (x 0) ^ 2 ∂(multivariateGaussian (0 : E 1) S) := by
    rw [← hmp.map_eq, integral_map (by fun_prop) (by fun_prop)]
  rw [← key]
  have hv := variance_eq_sub (μ := gaussianReal (WithLp.ofLp (0 : E 1) 0) (S 0 0).toNNReal) (X := id)
    (memLp_id_gaussianReal 2)
  rw [variance_id_gaussianReal] at hv
  have : WithLp.ofLp (0 : E 1) 0 = 0 := rfl
  rw [this] at hv ⊢
  have h0 : 0 ≤ S 0 0 := hS.diag_nonneg
  simp [Real.coe_toNNReal _ h0] at hv
  simpa [Pi.pow_apply] using hv.symm


lemma norm_sq_E1 (v : E 1) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

lemma coord_var_le (Q : Measure (E 1)) [IsProbabilityMeasure Q] :
    ∫ x, (x 0 - ∫ y, y 0 ∂Q) ^ 2 ∂Q ≤ ∫ x, ‖x‖ ^ 2 ∂Q := by
  rw [← variance_eq_integral (X := fun x : E 1 => x 0) (by fun_prop)]
  simp_rw [norm_sq_E1]
  exact variance_le_expectation_sq (by fun_prop)

lemma risk_bound (Qx Qw : Measure (E 1)) [IsProbabilityMeasure Qx] [IsProbabilityMeasure Qw]
    (hx : MemLp (fun x : E 1 => x) 2 Qx) (hw : MemLp (fun x : E 1 => x) 2 Qw) (a : ℝ) :
    ∃ ψ : E 1 → E 1, IsEstimator ψ ∧
      risk (1 : Matrix (Fin 1) (Fin 1) ℝ) ψ (Qx.prod Qw) ≤
        ENNReal.ofReal ((1 - a) ^ 2 * ∫ x, ‖x‖ ^ 2 ∂Qx + a ^ 2 * ∫ x, ‖x‖ ^ 2 ∂Qw) := by
  set mX := ∫ x, x 0 ∂Qx with hmX
  set mW := ∫ x, x 0 ∂Qw with hmW
  set c := (1 - a) * mX - a * mW
  refine ⟨fun y => a • y + EuclideanSpace.single 0 c, ⟨by fun_prop, ?_⟩, ?_⟩
  · refine ⟨|a| + |c| + 1, by positivity, fun y => ?_⟩
    calc ‖a • y + EuclideanSpace.single 0 c‖ ≤ ‖a • y‖ + ‖EuclideanSpace.single 0 c‖ :=
          norm_add_le _ _
      _ = |a| * ‖y‖ + |c| := by rw [norm_smul, PiLp.norm_single]; simp
      _ ≤ (|a| + |c| + 1) * (1 + ‖y‖) := by
          nlinarith [norm_nonneg y, abs_nonneg a, abs_nonneg c]
  · have hX0 : MemLp (fun x : E 1 => x 0) 2 Qx :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' hx
    have hW0 : MemLp (fun x : E 1 => x 0) 2 Qw :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' hw
    set U : E 1 → ℝ := fun x => x 0 - mX with hU
    set V : E 1 → ℝ := fun x => x 0 - mW with hV
    have hUm : MemLp U 2 Qx := hX0.sub (memLp_const _)
    have hVm : MemLp V 2 Qw := hW0.sub (memLp_const _)
    have hU1 : Integrable U Qx := hUm.integrable one_le_two
    have hV1 : Integrable V Qw := hVm.integrable one_le_two
    have hU2 : Integrable (fun x => U x ^ 2) Qx := hUm.integrable_sq
    have hV2 : Integrable (fun x => V x ^ 2) Qw := hVm.integrable_sq
    have hUint : ∫ x, U x ∂Qx = 0 := by
      simp only [hU]
      rw [integral_sub (hX0.integrable one_le_two) (integrable_const _)]
      simp [hmX]
    have hpt : ∀ p : E 1 × E 1,
        ‖p.1 - (fun y => a • y + EuclideanSpace.single 0 c)
          (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) p.1 + p.2)‖ ^ 2 =
        (1 - a) ^ 2 * (U p.1 ^ 2 * 1) + a ^ 2 * (1 * V p.2 ^ 2) -
          2 * (1 - a) * a * (U p.1 * V p.2) := by
      intro p
      rw [norm_sq_E1]
      simp [hU, hV, c]
      ring
    have i1 : Integrable (fun p : E 1 × E 1 => U p.1 ^ 2 * 1) (Qx.prod Qw) :=
      hU2.mul_prod (integrable_const _)
    have i2 : Integrable (fun p : E 1 × E 1 => 1 * V p.2 ^ 2) (Qx.prod Qw) :=
      (integrable_const _).mul_prod hV2
    have i3 : Integrable (fun p : E 1 × E 1 => U p.1 * V p.2) (Qx.prod Qw) :=
      hU1.mul_prod hV1
    have hint : Integrable (fun p : E 1 × E 1 => (1 - a) ^ 2 * (U p.1 ^ 2 * 1) +
        a ^ 2 * (1 * V p.2 ^ 2) - 2 * (1 - a) * a * (U p.1 * V p.2)) (Qx.prod Qw) :=
      ((i1.const_mul _).add (i2.const_mul _)).sub (i3.const_mul _)
    unfold risk
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fun p => by simp only [Pi.zero_apply]; rw [← hpt p]; positivity))]
    apply ENNReal.ofReal_le_ofReal
    have j1 : ∫ p : E 1 × E 1, (1 - a) ^ 2 * (U p.1 ^ 2 * 1) ∂(Qx.prod Qw) =
        (1 - a) ^ 2 * ∫ x, U x ^ 2 ∂Qx := by
      rw [integral_const_mul, integral_prod_mul (fun x => U x ^ 2) (fun _ => (1:ℝ))]; simp
    have j2 : ∫ p : E 1 × E 1, a ^ 2 * (1 * V p.2 ^ 2) ∂(Qx.prod Qw) =
        a ^ 2 * ∫ x, V x ^ 2 ∂Qw := by
      rw [integral_const_mul, integral_prod_mul (fun _ => (1:ℝ)) (fun x => V x ^ 2)]; simp
    have j3 : ∫ p : E 1 × E 1, 2 * (1 - a) * a * (U p.1 * V p.2) ∂(Qx.prod Qw) = 0 := by
      rw [integral_const_mul, integral_prod_mul U V, hUint]; simp
    have hadd : Integrable (fun p : E 1 × E 1 => (1 - a) ^ 2 * (U p.1 ^ 2 * 1) +
        a ^ 2 * (1 * V p.2 ^ 2)) (Qx.prod Qw) := (i1.const_mul _).add (i2.const_mul _)
    rw [integral_sub hadd (i3.const_mul _),
      integral_add (i1.const_mul _) (i2.const_mul _), j1, j2, j3, sub_zero]
    have e1 : ∫ x, U x ^ 2 ∂Qx ≤ ∫ x, ‖x‖ ^ 2 ∂Qx := coord_var_le Qx
    have e2 : ∫ x, V x ^ 2 ∂Qw ≤ ∫ x, ‖x‖ ^ 2 ∂Qw := coord_var_le Qw
    gcongr



lemma psdSqrt_zero {d : ℕ} :
    WassersteinDRO.Gelbrich.psdSqrt (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  unfold WassersteinDRO.Gelbrich.psdSqrt
  have h : ∃ B : Matrix (Fin d) (Fin d) ℝ, B.PosSemidef ∧ B * B = 0 :=
    ⟨0, Matrix.PosSemidef.zero, by simp⟩
  rw [dif_pos h]
  obtain ⟨hB, hBB⟩ := h.choose_spec
  have : h.choose.conjTranspose * h.choose = 0 := by rw [hB.isHermitian.eq]; exact hBB
  exact Matrix.conjTranspose_mul_self_eq_zero.mp this

lemma dirac_fsm {d : ℕ} (p : E d) : HasFiniteSecondMoment (Measure.dirac p) := by
  refine ⟨inferInstance, ?_⟩
  refine MemLp.of_bound (C := ‖p‖) aestronglyMeasurable_id ?_
  rw [Filter.Eventually, ae_dirac_eq]
  simp

lemma dirac_mem {d : ℕ} (μ p : E d) (S : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ)
    (h : ‖μ - p‖ ^ 2 + S.trace ≤ ρ ^ 2) :
    (WassersteinDRO.Gelbrich.meanVector (Measure.dirac p),
      WassersteinDRO.Gelbrich.covarianceMatrix (Measure.dirac p)) ∈
      WassersteinDRO.Gelbrich.meanCovarianceUncertaintySet ρ μ S := by
  have hm : WassersteinDRO.Gelbrich.meanVector (Measure.dirac p) = p := by
    simp [WassersteinDRO.Gelbrich.meanVector]
  have hc : WassersteinDRO.Gelbrich.covarianceMatrix (Measure.dirac p) = 0 := by
    ext i j
    simp [WassersteinDRO.Gelbrich.covarianceMatrix, hm]
  rw [hm, hc]
  refine ⟨Matrix.PosSemidef.zero, ?_⟩
  simpa [psdSqrt_zero] using h

lemma signs (α β : ℝ) : ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    1 / 4 ≤ (s / 2 - (α * (s / 2 + 4 / 5 * t) + β)) ^ 2 := by
  rcases le_total β 0 with hβ | hβ
  · rcases le_total α 0 with hα | hα
    · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
      have : 1 / 2 ≤ (1:ℝ) / 2 - (α * (1 / 2 + 4 / 5 * 1) + β) := by nlinarith
      nlinarith
    · rcases le_total α 1 with hα1 | hα1
      · refine ⟨1, -1, by norm_num, by norm_num, ?_⟩
        have : 1 / 2 ≤ (1:ℝ) / 2 - (α * (1 / 2 + 4 / 5 * (-1)) + β) := by nlinarith
        nlinarith
      · refine ⟨-1, -1, by norm_num, by norm_num, ?_⟩
        have : 1 / 2 ≤ (-1:ℝ) / 2 - (α * (-1 / 2 + 4 / 5 * (-1)) + β) := by nlinarith
        nlinarith
  · rcases le_total α 0 with hα | hα
    · refine ⟨-1, -1, by norm_num, by norm_num, ?_⟩
      have : (-1:ℝ) / 2 - (α * (-1 / 2 + 4 / 5 * (-1)) + β) ≤ -1 / 2 := by nlinarith
      nlinarith
    · rcases le_total α 1 with hα1 | hα1
      · refine ⟨-1, 1, by norm_num, by norm_num, ?_⟩
        have : (-1:ℝ) / 2 - (α * (-1 / 2 + 4 / 5 * 1) + β) ≤ -1 / 2 := by nlinarith
        nlinarith
      · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
        have : (1:ℝ) / 2 - (α * (1 / 2 + 4 / 5 * 1) + β) ≤ -1 / 2 := by nlinarith
        nlinarith

/-- The nominal noise covariance `Σ̂_w = 9/25`. -/
noncomputable def Shw : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => (9 / 25 : ℝ))

lemma Shw_posDef : Shw.PosDef := by
  unfold Shw
  rw [Matrix.posDef_diagonal_iff]
  intro i; norm_num

lemma lhs_ge : ENNReal.ofReal (1 / 4) ≤
    gelbrichMinimax (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) 1 0 0 0 Shw := by
  unfold gelbrichMinimax
  refine le_iInf₂ fun ψ hψ => ?_
  obtain ⟨-, A, b, hAb⟩ := hψ
  obtain ⟨s, t, hs, ht, hst⟩ := signs (A 0 0) (b 0)
  set x : E 1 := EuclideanSpace.single 0 (s / 2)
  set w : E 1 := EuclideanSpace.single 0 (4 / 5 * t)
  have hsa : |s| = 1 := by rcases hs with h | h <;> simp [h]
  have hta : |t| = 1 := by rcases ht with h | h <;> simp [h]
  have hmem : (Measure.dirac x).prod (Measure.dirac w) ∈
      gelbrichSet (1 / 2) 1 (0 : E 1) 0 (0 : E 1) Shw := by
    refine ⟨Measure.dirac x, Measure.dirac w, dirac_fsm x, dirac_fsm w, ?_, ?_, rfl⟩
    · apply dirac_mem
      simp only [zero_sub, norm_neg, x, PiLp.norm_single, Matrix.trace_zero, add_zero,
        Real.norm_eq_abs, abs_div, hsa]
      norm_num
    · apply dirac_mem
      simp only [zero_sub, norm_neg, w, PiLp.norm_single, Real.norm_eq_abs, abs_mul, hta, Shw,
        Matrix.trace_diagonal]
      norm_num
  refine le_iSup₂_of_le ((Measure.dirac x).prod (Measure.dirac w)) hmem ?_
  unfold risk
  rw [Measure.dirac_prod_dirac, lintegral_dirac]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_sq_E1, hAb]
  simpa [x, w, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hst

lemma eLpNorm_two_eq (Q : Measure (E 1)) (h : MemLp (fun x : E 1 => x) 2 Q) :
    eLpNorm (fun x : E 1 => x) 2 Q = ENNReal.ofReal (Real.sqrt (∫ x, ‖x‖ ^ 2 ∂Q)) := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  norm_num

/-- If `𝕎₂(Q, 𝒩(0, S)) ≤ ρ` then `E_Q‖x‖² ≤ (ρ + √S₀₀)²`. -/
lemma moment_le (Q : Measure (E 1)) (hQ : MemLp (fun x : E 1 => x) 2 Q)
    (S : Matrix (Fin 1) (Fin 1) ℝ) (hS : S.PosSemidef) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hW : WassersteinDRO.Gelbrich.wassersteinDistance 2 Q (multivariateGaussian 0 S) ≤
      ENNReal.ofReal ρ) :
    ∫ x, ‖x‖ ^ 2 ∂Q ≤ (ρ + Real.sqrt (S 0 0)) ^ 2 := by
  have h := wass_moment Q _ ρ hW
  rw [eLpNorm_two_eq Q hQ, eLpNorm_two_eq _ IsGaussian.memLp_two_id, gauss_sq S hS,
    ← ENNReal.ofReal_add hρ (Real.sqrt_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h0 : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂Q := integral_nonneg (fun _ => by positivity)
  calc ∫ x, ‖x‖ ^ 2 ∂Q = (Real.sqrt (∫ x, ‖x‖ ^ 2 ∂Q)) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ (ρ + Real.sqrt (S 0 0)) ^ 2 := by gcongr

lemma rhs_le : normalMaximin (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) 1 0 0 0 Shw ≤
    ENNReal.ofReal (689 / 3025) := by
  unfold normalMaximin
  refine iSup₂_le fun Q hQ => ?_
  obtain ⟨Sx, Sw, hSx, hSw, hfx, hfw, hWx, hWw, rfl⟩ := hQ
  have := hfx.1
  have := hfw.1
  obtain ⟨ψ, hψ, hr⟩ := risk_bound _ _ hfx.2 hfw.2 (1 / 11)
  refine (iInf₂_le ψ hψ).trans (hr.trans (ENNReal.ofReal_le_ofReal ?_))
  have hx := moment_le _ hfx.2 0 Matrix.PosSemidef.zero (1 / 2) (by norm_num) hWx
  have hw := moment_le _ hfw.2 Shw Shw_posDef.posSemidef 1 (by norm_num) hWw
  have e0 : Real.sqrt ((0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) = 0 := by simp
  have e1 : Real.sqrt (Shw 0 0) = 3 / 5 := by
    rw [show Shw 0 0 = (3 / 5) ^ 2 by simp [Shw]; norm_num, Real.sqrt_sq (by norm_num)]
  rw [e0] at hx
  rw [e1] at hw
  nlinarith

end WassMMSEDisproof

open WassMMSEDisproof in
/-- Disproof of `WassMMSE.Sandwich.theorem_4_1`: for `n = m = 1`, `H = 1`, `μ̂_x = μ̂_w = 0`,
`Σ̂_x = 0`, `ρ_x = 1/2`, `Σ̂_w = 9/25`, `ρ_w = 1`, the Gelbrich minimax value is at least `1/4`
while the normal-prior maximin value is at most `689/3025 < 1/4`. -/
theorem solution : ¬ (∀ {n m : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (ρx ρw : ℝ) (_ : 0 ≤ ρx)
    (_ : 0 ≤ ρw) (μx : E n) (Shx : Matrix (Fin n) (Fin n) ℝ) (_ : Shx.PosSemidef)
    (μw : E m) (Shw : Matrix (Fin m) (Fin m) ℝ) (_ : Shw.PosDef),
    gelbrichMinimax H ρx ρw μx Shx μw Shw = normalMaximin H ρx ρw μx Shx μw Shw) := by
  intro h
  have heq := h (n := 1) (m := 1) 1 (1 / 2) 1 (by norm_num) (by norm_num) 0 0
    Matrix.PosSemidef.zero 0 Shw Shw_posDef
  have h1 := lhs_ge
  rw [heq] at h1
  have h2 := h1.trans rhs_le
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  norm_num at h2
