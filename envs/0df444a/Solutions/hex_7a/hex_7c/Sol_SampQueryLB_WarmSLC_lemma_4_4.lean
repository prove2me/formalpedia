-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-14T15:51:32.766673+00:00
-- url     : https://prove2.me/submissions/e84e6be9-a220-4b56-82eb-facab409ed81

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Theorems.hex_5d.hex_b3.Thm_SampQueryLB_WarmSLC_lemma_4_3
import Theorems.hex_73.hex_b0.Thm_SampQueryLB_WarmSLC_lemma_4_4_eq_29
open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology

/-!
# Lemma 4.4 — covariance of the fields

Zhou, Suzuki, arXiv:2611.05813, Lemma 4.4.

The fields are `H_{i,p}(x) = ⟨Ξ, Φ_{i,p}(x)⟩`, linear functionals of the standard Gaussian vector
`Ξ ∼ µ_n`. The proof follows the paper.

* A family of linear functionals of a standard Gaussian vector is a centered Gaussian process with
  covariance `E⟨Ξ, a⟩⟨Ξ, b⟩ = ⟨a, b⟩`.
* The features of two distinct pairs `(i, p)` live in orthogonal blocks of the coefficient space,
  so the corresponding fields are uncorrelated; being jointly Gaussian, they are independent.
* The kernel identity (29) is the platform theorem `lemma_4_4_eq_29`.
* The derivative covariance follows by differentiating (29) along the two lines `x + s v` and
  `y + t w`, the features being smooth by Lemma 4.3.
* The ancestor inequality (30) compares the two products factor by factor, every normalized inner
  product having absolute value at most `1` by Cauchy–Schwarz.
-/

namespace SampQueryLB.WarmSLC.Covariance

open SampQueryLB.WarmSLC

/-! ## Linear functionals of a standard Gaussian vector -/

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A family of linear functionals `ξ ↦ ⟨ξ, a_t⟩` of a standard Gaussian vector is a Gaussian
process: every finite-dimensional marginal is a continuous linear image of `ξ`. -/
theorem isGaussianProcess_inner {T : Type*} (a : T → E) :
    IsGaussianProcess (fun (t : T) (ξ : E) => ⟪ξ, a t⟫) (stdGaussian E) where
  hasGaussianLaw I := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
      (ContinuousLinearMap.pi fun t : I => innerSL ℝ (a t))
    have he : (fun ξ : E => I.restrict (fun t : T => ⟪ξ, a t⟫)) =
        fun ξ : E => (ContinuousLinearMap.pi fun t : I => innerSL ℝ (a t)) (id ξ) := by
      funext ξ t
      simp [Finset.restrict, innerSL_apply_apply, real_inner_comm]
    rw [he]
    exact h

/-- A linear functional of a standard Gaussian vector is centered. -/
theorem integral_inner_stdGaussian (a : E) : ∫ ξ, ⟪ξ, a⟫ ∂(stdGaussian E) = 0 := by
  have h := integral_strongDual_stdGaussian (E := E) (innerSL ℝ a)
  have he : (fun ξ : E => ⟪ξ, a⟫) = fun ξ : E => innerSL ℝ a ξ := by
    funext ξ
    rw [innerSL_apply_apply, real_inner_comm]
  rw [he]
  exact h

/-- Under the standard Gaussian law, `E⟨ξ, a⟩⟨ξ, b⟩ = ⟨a, b⟩`. -/
theorem integral_inner_mul_inner_stdGaussian (a b : E) :
    ∫ ξ, ⟪ξ, a⟫ * ⟪ξ, b⟫ ∂(stdGaussian E) = ⟪a, b⟫ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id a b
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  have h0 : ∫ ξ, id ξ ∂(stdGaussian E) = 0 := integral_id_stdGaussian
  rw [h, h0]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  show ⟪ξ, a⟫ * ⟪ξ, b⟫ = ⟪a, ξ - 0⟫ * ⟪b, ξ - 0⟫
  rw [sub_zero, real_inner_comm a ξ, real_inner_comm b ξ]

/-- Under the standard Gaussian law, `Cov(⟨ξ, a⟩, ⟨ξ, b⟩) = ⟨a, b⟩`. -/
theorem covariance_inner_stdGaussian (a b : E) :
    cov[fun ξ : E => ⟪ξ, a⟫, fun ξ : E => ⟪ξ, b⟫; stdGaussian E] = ⟪a, b⟫ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := covarianceBilin_apply_eq_cov (μ := stdGaussian E) IsGaussian.memLp_two_id a b
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h
  have ha : (fun ξ : E => ⟪ξ, a⟫) = fun ξ : E => ⟪a, ξ⟫ := funext fun ξ => real_inner_comm a ξ
  have hb : (fun ξ : E => ⟪ξ, b⟫) = fun ξ : E => ⟪b, ξ⟫ := funext fun ξ => real_inner_comm b ξ
  rw [ha, hb, ← h]

end Gaussian

/-! ## Gaussian structure and independence of the fields -/

/-- Features of distinct source–degree pairs are orthogonal: they are supported on different blocks
of the coefficient space. -/
theorem inner_feat_of_ne {n : ℕ} {i i' : Lvl n} {p p' : Deg n} (h : (i, p) ≠ (i', p'))
    (x y : Point (dn n)) : ⟪feat i p x, feat i' p' y⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hk : k.1 = (i, p)
  · have hk' : k.1 ≠ (i', p') := fun h' => h (hk.symm.trans h')
    have h0 : (feat i' p' y) k = 0 := by
      show (if k.1 = (i', p') then
          Real.sqrt n * aa n k.1.1 k.1.2 * Ccut k.1.1 y * tensorPow k.1.1 k.1.2.1 (dir y) k.2
        else 0) = 0
      rw [if_neg hk']
    rw [h0, inner_zero_right]
  · have h0 : (feat i p x) k = 0 := by
      show (if k.1 = (i, p) then
          Real.sqrt n * aa n k.1.1 k.1.2 * Ccut k.1.1 x * tensorPow k.1.1 k.1.2.1 (dir x) k.2
        else 0) = 0
      rw [if_neg hk]
    rw [h0, inner_zero_left]

/-- Each field is a centered Gaussian process. -/
theorem gaussian_field (n : ℕ) (i : Lvl n) (p : Deg n) :
    IsGaussianProcess (fun (x : Point (dn n)) (Ξ : Coef n) => fieldp Ξ i p x) (mu n) ∧
      ∀ x : Point (dn n), ∫ Ξ, fieldp Ξ i p x ∂(mu n) = 0 :=
  ⟨isGaussianProcess_inner (fun x : Point (dn n) => feat i p x),
    fun x => integral_inner_stdGaussian (feat i p x)⟩

/-- The fields of distinct source–degree pairs are independent: they are jointly Gaussian and
uncorrelated. -/
theorem indep_fields (n : ℕ) :
    iIndepFun (fun (ip : Lvl n × Deg n) (Ξ : Coef n) (x : Point (dn n)) => fieldp Ξ ip.1 ip.2 x)
      (mu n) := by
  have hG : IsGaussianProcess
      (fun (q : (_ : Lvl n × Deg n) × Point (dn n)) (Ξ : Coef n) => fieldp Ξ q.1.1 q.1.2 q.2)
      (mu n) :=
    isGaussianProcess_inner (fun q : (_ : Lvl n × Deg n) × Point (dn n) => feat q.1.1 q.1.2 q.2)
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (S := fun _ : Lvl n × Deg n => Point (dn n))
    (X := fun (ip : Lvl n × Deg n) (x : Point (dn n)) (Ξ : Coef n) => fieldp Ξ ip.1 ip.2 x)
    hG ?_ ?_
  · intro ip x
    have hc : Continuous (fun Ξ : Coef n => ⟪Ξ, feat ip.1 ip.2 x⟫) :=
      continuous_id.inner continuous_const
    exact hc.measurable.aemeasurable
  · intro ip₁ ip₂ hne x y
    have hcov := covariance_inner_stdGaussian (E := Coef n) (feat ip₁.1 ip₁.2 x)
      (feat ip₂.1 ip₂.2 y)
    have hz : ⟪feat ip₁.1 ip₁.2 x, feat ip₂.1 ip₂.2 y⟫ = 0 :=
      inner_feat_of_ne (fun h => hne (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))) x y
    rw [hz] at hcov
    exact hcov

/-- The covariance kernel of a field is the kernel of its feature map. -/
theorem cov_field (n : ℕ) (i : Lvl n) (p : Deg n) (x y : Point (dn n)) :
    ∫ Ξ, fieldp Ξ i p x * fieldp Ξ i p y ∂(mu n) = ⟪feat i p x, feat i p y⟫ :=
  integral_inner_mul_inner_stdGaussian (feat i p x) (feat i p y)

/-! ## Derivative covariance -/

/-- Differentiating the kernel identity (29) along the lines `x + s v` and `y + t w`. -/
theorem deriv_cov {n : ℕ} (i : Lvl n) (p : Deg n) (x y v w : Point (dn n)) :
    ⟪fderiv ℝ (feat i p) x v, fderiv ℝ (feat i p) y w⟫ =
      (n : ℝ) * aa n i p ^ 2 *
        deriv (fun s : ℝ => deriv (fun t : ℝ =>
          Ccut i (x + s • v) * Ccut i (y + t • w) *
            Tcorr i (x + s • v) (y + t • w) ^ p.1) 0) 0 := by
  have hsm : ContDiff ℝ ∞ (feat i p) := (lemma_4_3 n i).1 p
  have hdiff : Differentiable ℝ (feat i p) := hsm.differentiable (by simp)
  -- the lines through `x` and `y`
  have hlx : HasDerivAt (fun s : ℝ => feat i p (x + s • v)) (fderiv ℝ (feat i p) x v) 0 :=
    (hdiff x).hasFDerivAt.hasLineDerivAt v
  have hly : HasDerivAt (fun t : ℝ => feat i p (y + t • w)) (fderiv ℝ (feat i p) y w) 0 :=
    (hdiff y).hasFDerivAt.hasLineDerivAt w
  -- the kernel (29) along the two lines
  have hker : ∀ s t : ℝ, (n : ℝ) * aa n i p ^ 2 *
      (Ccut i (x + s • v) * Ccut i (y + t • w) * Tcorr i (x + s • v) (y + t • w) ^ p.1) =
        ⟪feat i p (x + s • v), feat i p (y + t • w)⟫ := by
    intro s t
    rw [lemma_4_4_eq_29]
    ring
  -- the derivative in `t`
  have hin : ∀ s : ℝ, (n : ℝ) * aa n i p ^ 2 *
      deriv (fun t : ℝ => Ccut i (x + s • v) * Ccut i (y + t • w) *
        Tcorr i (x + s • v) (y + t • w) ^ p.1) 0 =
        ⟪feat i p (x + s • v), fderiv ℝ (feat i p) y w⟫ := by
    intro s
    rw [← deriv_const_mul_field]
    have hfun : (fun t : ℝ => (n : ℝ) * aa n i p ^ 2 *
        (Ccut i (x + s • v) * Ccut i (y + t • w) * Tcorr i (x + s • v) (y + t • w) ^ p.1)) =
        fun t : ℝ => ⟪feat i p (x + s • v), feat i p (y + t • w)⟫ := funext (hker s)
    rw [hfun]
    have hd := HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) (feat i p (x + s • v))) hly
    rw [hd.deriv, inner_zero_left, add_zero]
  -- the derivative in `s`
  rw [← deriv_const_mul_field]
  have hfun : (fun s : ℝ => (n : ℝ) * aa n i p ^ 2 *
      deriv (fun t : ℝ => Ccut i (x + s • v) * Ccut i (y + t • w) *
        Tcorr i (x + s • v) (y + t • w) ^ p.1) 0) =
      fun s : ℝ => ⟪feat i p (x + s • v), fderiv ℝ (feat i p) y w⟫ := funext hin
  rw [hfun]
  have hd := HasDerivAt.inner ℝ hlx (hasDerivAt_const (0 : ℝ) (fderiv ℝ (feat i p) y w))
  rw [hd.deriv, inner_zero_right, zero_add]

/-! ## Ancestor correlation -/

/-- A normalized inner product has absolute value at most `1` (Cauchy–Schwarz). -/
theorem abs_corr_le_one {m : ℕ} (a b : Point m) : |⟪a, b⟫ / (‖a‖ * ‖b‖)| ≤ 1 := by
  have hnn : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  rw [abs_div, abs_of_nonneg hnn]
  exact div_le_one_of_le₀ (abs_real_inner_le_norm a b) hnn

/-- The ancestor inequality (30): `|T_j(x, y)| ≤ |T_i(x, y)|^{K^{i-j}}` for `j ≤ i`. -/
theorem ancestor {n : ℕ} (i j : Lvl n) (x y : Point (dn n)) (hji : j ≤ i) :
    |Tcorr j x y| ≤ |Tcorr i x y| ^ (KK n ^ ((i : ℕ) - j)) := by
  have hji' : (j : ℕ) ≤ i := Fin.le_def.1 hji
  unfold Tcorr
  rw [Finset.abs_prod, Finset.abs_prod, ← Finset.prod_pow]
  have hR : ∏ k ∈ Finset.univ.filter (fun k : Lvl n => i ≤ k),
      |(⟪blk x k, blk y k⟫ / (‖blk x k‖ * ‖blk y k‖)) ^ (KK n ^ ((k : ℕ) - i))| ^
        (KK n ^ ((i : ℕ) - j)) =
      ∏ k ∈ Finset.univ.filter (fun k : Lvl n => i ≤ k),
        |(⟪blk x k, blk y k⟫ / (‖blk x k‖ * ‖blk y k‖)) ^ (KK n ^ ((k : ℕ) - j))| := by
    refine Finset.prod_congr rfl (fun k hk => ?_)
    have hik : (i : ℕ) ≤ k := Fin.le_def.1 (Finset.mem_filter.1 hk).2
    have he : (k : ℕ) - j = ((k : ℕ) - i) + ((i : ℕ) - j) := by omega
    rw [abs_pow, abs_pow, ← pow_mul, he, pow_add]
  rw [hR]
  refine Finset.prod_le_prod_of_subset_of_le_one ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ k, le_trans hji (Finset.mem_filter.1 hk).2⟩
  · intro k _
    exact abs_nonneg _
  · intro k _ _
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_corr_le_one _ _)

end SampQueryLB.WarmSLC.Covariance

open SampQueryLB.WarmSLC SampQueryLB.WarmSLC.Covariance

theorem solution (n : ℕ) :
    -- centered Gaussian processes, independent for distinct pairs `(i, p)`
    (∀ (i : Lvl n) (p : Deg n),
        IsGaussianProcess (fun (x : Point (dn n)) (Ξ : Coef n) => fieldp Ξ i p x) (mu n) ∧
        ∀ x : Point (dn n), ∫ Ξ, fieldp Ξ i p x ∂(mu n) = 0) ∧
    iIndepFun (fun (ip : Lvl n × Deg n) (Ξ : Coef n) (x : Point (dn n)) => fieldp Ξ ip.1 ip.2 x)
      (mu n) ∧
    -- 1. covariance kernel (29)
    (∀ (i : Lvl n) (p : Deg n) (x y : Point (dn n)),
        ∫ Ξ, fieldp Ξ i p x * fieldp Ξ i p y ∂(mu n) = ⟪feat i p x, feat i p y⟫ ∧
        ⟪feat i p x, feat i p y⟫ =
          (n : ℝ) * aa n i p ^ 2 * Ccut i x * Ccut i y * Tcorr i x y ^ p.1) ∧
    -- 2. derivative covariance
    (∀ (i : Lvl n) (p : Deg n) (x y v w : Point (dn n)),
        ⟪fderiv ℝ (feat i p) x v, fderiv ℝ (feat i p) y w⟫ =
          (n : ℝ) * aa n i p ^ 2 *
            deriv (fun s : ℝ => deriv (fun t : ℝ =>
              Ccut i (x + s • v) * Ccut i (y + t • w) *
                Tcorr i (x + s • v) (y + t • w) ^ p.1) 0) 0) ∧
    -- 3. ancestor correlation (30)
    (∀ (i j : Lvl n) (x y : Point (dn n)), j < i →
        (∀ k : Lvl n, j ≤ k → blk x k ≠ 0 ∧ blk y k ≠ 0) →
        |Tcorr j x y| ≤ |Tcorr i x y| ^ (KK n ^ ((i : ℕ) - j))) :=
  ⟨fun i p => gaussian_field n i p, indep_fields n,
    fun i p x y => ⟨cov_field n i p x y, lemma_4_4_eq_29 n i p x y⟩,
    fun i p x y v w => deriv_cov i p x y v w,
    fun i j x y hji _ => ancestor i j x y hji.le⟩
