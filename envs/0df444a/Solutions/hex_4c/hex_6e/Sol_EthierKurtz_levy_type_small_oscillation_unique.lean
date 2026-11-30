-- Prove2me | solution 1 for EthierKurtz.levy_type_small_oscillation_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:48:13.844549+00:00
-- url     : https://prove2.me/submissions/61d6aef2-7699-4b44-a80a-ad97d4c8070d

import Mathlib
import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem
import Theorems.hex_79.hex_3e.Thm_EthierKurtz_levy_potential_estimates

/-!
# Uniqueness of the one-dimensional marginals for Lévy-type martingale problems with
# small oscillation (reduction to the analytic potential estimates)

Sections, in order: generator calculus; jump operator; martingale identities; resolvent
functionals; Krylov-type iteration; potential identities; small/big jump splitting;
Krylov estimate; geometric decay of the resolvent difference; marginals; main theorem.
-/

section KS_Calc

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyKS

open EthierKurtz

variable {d : ℕ}

lemma coord_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |(L (EuclideanSpace.single j 1)) i| ≤ ‖L‖ := by
  have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j 1)) i
  have h2 := L.le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans h2

lemma fderiv_apply_smooth {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The second-order operator written with the derivatives as arguments. -/
noncomputable def Lop (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (D1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (D2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ℝ :=
  (1 / 2) * (∑ i : Fin d, ∑ j : Fin d,
    (A (EuclideanSpace.single j 1)) i * D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    + D1 v

lemma fderiv_fderiv_apply {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [fderiv_clm_apply (hDf x) (differentiableAt_const v)]
  simp

lemma diffOp_eq
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator a b f x = Lop (a x) (b x) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) := by
  unfold diffusionOperator Lop
  simp only [fderiv_fderiv_apply hf]

lemma Lop_sub (A A' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v v' : EuclideanSpace ℝ (Fin d)) (D1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (D2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    Lop A v D1 D2 - Lop A' v' D1 D2 = Lop (A - A') (v - v') D1 D2 := by
  unfold Lop
  have h : ∀ i j : Fin d, ((A - A') (EuclideanSpace.single j 1)) i =
      (A (EuclideanSpace.single j 1)) i - (A' (EuclideanSpace.single j 1)) i := fun i j => rfl
  simp only [h, map_sub, sub_mul, Finset.sum_sub_distrib]
  ring

lemma abs_Lop_le (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (D1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (D2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    |Lop A v D1 D2| ≤ ((d : ℝ) ^ 2 / 2) * ‖A‖ * ‖D2‖ + ‖D1‖ * ‖v‖ := by
  unfold Lop
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have hterm : ∀ i j : Fin d, |(A (EuclideanSpace.single j 1)) i *
        D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖A‖ * ‖D2‖ := by
      intro i j
      rw [abs_mul]
      refine mul_le_mul (coord_le A i j) ?_ (abs_nonneg _) (norm_nonneg _)
      rw [← Real.norm_eq_abs]
      refine (D2 (EuclideanSpace.single i 1)).le_opNorm _ |>.trans ?_
      refine (mul_le_mul_of_nonneg_right (D2.le_opNorm _) (norm_nonneg _)).trans ?_
      simp
    have hs : |∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single j 1)) i *
        D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ * ‖D2‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    calc 1 / 2 * |_| ≤ 1 / 2 * ((d : ℝ) * ((d : ℝ) * (‖A‖ * ‖D2‖))) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = ((d : ℝ) ^ 2 / 2) * ‖A‖ * ‖D2‖ := by ring
  · rw [← Real.norm_eq_abs]; exact D1.le_opNorm v

lemma continuous_Lop {α : Type*} [TopologicalSpace α]
    {A : α → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {v : α → EuclideanSpace ℝ (Fin d)} {D1 : α → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {D2 : α → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hA : Continuous A) (hv : Continuous v) (h1 : Continuous D1) (h2 : Continuous D2) :
    Continuous (fun z => Lop (A z) (v z) (D1 z) (D2 z)) := by
  unfold Lop
  fun_prop

lemma measurable_Lop {α : Type*} [MeasurableSpace α]
    {A : α → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {v : α → EuclideanSpace ℝ (Fin d)} {D1 : α → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {D2 : α → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hA : Measurable A) (hv : Measurable v) (h1 : Measurable D1) (h2 : Measurable D2) :
    Measurable (fun z => Lop (A z) (v z) (D1 z) (D2 z)) := by
  have hcoord : ∀ i j : Fin d, Measurable (fun z => (A z (EuclideanSpace.single j 1)) i) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
        (L (EuclideanSpace.single j 1)) i) := by fun_prop
    exact hc.measurable.comp hA
  have hD2 : ∀ i j : Fin d, Measurable
      (fun z => D2 z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    intro i j
    have hc : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by fun_prop
    exact hc.measurable.comp h2
  have hD1 : Measurable (fun z => D1 z (v z)) := by
    have hc : Continuous (fun q : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) =>
        q.1 q.2) := by fun_prop
    exact hc.measurable.comp (h1.prodMk hv)
  unfold Lop
  refine (measurable_const.mul ?_).add hD1
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hcoord i j).mul (hD2 i j)

lemma diffOp_congr
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 x] g) :
    diffusionOperator a b f x = diffusionOperator a b g x := by
  have h1 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  have h2 : ∀ v, (fun y => fderiv ℝ f y v) =ᶠ[𝓝 x] (fun y => fderiv ℝ g y v) :=
    fun v => h1.mono fun y hy => by simp [hy]
  unfold diffusionOperator
  simp only [(h2 _).fderiv_eq, h1.eq_of_nhds]

/-- A fixed bump: `1` on the unit ball, supported in the ball of radius `2`. -/
noncomputable def bump0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Cutoff at scale `n + 1`. -/
noncomputable def cut (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (bump0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) ((((n : ℝ) + 1)⁻¹) • x)

lemma cut_eq_comp (n : ℕ) : (cut n : EuclideanSpace ℝ (Fin d) → ℝ) =
    (bump0 : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) ∘
      ((((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) := by
  funext x; simp [cut]

lemma contDiff_cut (n : ℕ) : ContDiff ℝ ∞ (cut n : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [cut_eq_comp]
  exact (bump0 (d := d)).contDiff.comp (ContinuousLinearMap.contDiff _)

lemma cut_eq_one (n : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ n + 1) : cut n x = 1 := by
  unfold cut
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  show ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ (by positivity)]; linarith

lemma cut_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ cut n x :=
  ContDiffBump.nonneg _

lemma cut_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : cut n x ≤ 1 :=
  ContDiffBump.le_one _

lemma hasCompactSupport_cut (n : ℕ) :
    HasCompactSupport (cut n : EuclideanSpace ℝ (Fin d) → ℝ) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * (n + 1)))
  intro x hx
  unfold cut
  apply ContDiffBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  show (2 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ (by positivity)]; linarith

lemma cut_eventually_eq (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ n : ℕ in atTop, (cut n : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hball : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds x one_pos
  filter_upwards [hball] with y hy
  apply cut_eq_one
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Uniform bounds for the iterated derivatives of the cutoffs. -/
lemma cut_iteratedFDeriv_bound (k : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ k (cut n : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ C := by
  have hb := (bump0 (d := d)).contDiff (n := (⊤ : ℕ∞))
  obtain ⟨C, hC⟩ := ((bump0 (d := d)).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) k
    ).exists_bound_of_continuous (hb.continuous_iteratedFDeriv
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
  refine ⟨max C 0, fun n x => ?_⟩
  rw [cut_eq_comp, ContinuousLinearMap.iteratedFDeriv_comp_right _ hb _
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖(((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ((n : ℝ) + 1)⁻¹ * ‖y‖ ≤ 1 * ‖y‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))
            (norm_nonneg _)
      _ = 1 * ‖y‖ := rfl
  have hprod : ∏ _i : Fin k,
      ‖(((n : ℝ) + 1)⁻¹) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hL)
  calc _ ≤ max C 0 * 1 := mul_le_mul ((hC _).trans (le_max_left _ _)) hprod
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_max_right _ _)
    _ = max C 0 := mul_one _

lemma norm_fderiv_fderiv_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

/-- Bounds for the first two derivatives of `f * cut n`, uniform in `n`. -/
lemma mul_cut_bound {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) :
    ∃ C : ℝ, ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (fun y => f y * cut n y) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => f y * cut n y)) x‖ ≤ C := by
  obtain ⟨C0, hC0⟩ := cut_iteratedFDeriv_bound (d := d) 0
  obtain ⟨C1, hC1⟩ := cut_iteratedFDeriv_bound (d := d) 1
  obtain ⟨C2, hC2⟩ := cut_iteratedFDeriv_bound (d := d) 2
  have hf0 : ∀ x, ‖iteratedFDeriv ℝ 0 f x‖ ≤ B := fun x => by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact (hB x).1
  have hf1 : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B := fun x => by
    rw [norm_iteratedFDeriv_one]; exact (hB x).2.1
  have hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B := fun x => by
    rw [← norm_fderiv_fderiv_eq]; exact (hB x).2.2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  set D := max C0 (max C1 (max C2 0))
  have hD0 : ∀ n x, ‖iteratedFDeriv ℝ 0 (cut n : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ D :=
    fun n x => (hC0 n x).trans (le_max_left _ _)
  have hD1 : ∀ n x, ‖iteratedFDeriv ℝ 1 (cut n : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ D :=
    fun n x => (hC1 n x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hD2 : ∀ n x, ‖iteratedFDeriv ℝ 2 (cut n : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ D :=
    fun n x => (hC2 n x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  have hDnn : 0 ≤ D := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨4 * B * D, fun n x => ⟨?_, ?_⟩⟩
  · rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_mul_le hf (contDiff_cut n) x (by simp)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self]
    nlinarith [mul_le_mul (hf0 x) (hD1 n x) (norm_nonneg _) hB0,
      mul_le_mul (hf1 x) (hD0 n x) (norm_nonneg _) hB0]
  · rw [norm_fderiv_fderiv_eq]
    refine (norm_iteratedFDeriv_mul_le hf (contDiff_cut n) x (ENat.LEInfty.out)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
      show Nat.choose 2 1 = 2 from rfl, show (2:ℕ) - 1 = 1 from rfl, Nat.cast_ofNat]
    nlinarith [mul_le_mul (hf0 x) (hD2 n x) (norm_nonneg _) hB0,
      mul_le_mul (hf1 x) (hD1 n x) (norm_nonneg _) hB0,
      mul_le_mul (hf2 x) (hD0 n x) (norm_nonneg _) hB0]

end LevyKS

end KS_Calc

section KS_Jump

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyKS

open EthierKurtz

variable {d : ℕ}

/-- the weight `|y|²/(1+|y|²)` -/
noncomputable def wt (y : EuclideanSpace ℝ (Fin d)) : ℝ := ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)

lemma wt_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ wt y := by unfold wt; positivity

lemma wt_le_one (y : EuclideanSpace ℝ (Fin d)) : wt y ≤ 1 := by
  unfold wt; rw [div_le_one (by positivity)]; linarith

lemma continuous_wt : Continuous (wt : EuclideanSpace ℝ (Fin d) → ℝ) := by
  unfold wt
  exact (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2))
    (fun y => by positivity)

lemma wt_eq_zero {y : EuclideanSpace ℝ (Fin d)} (h : wt y = 0) : y = 0 := by
  unfold wt at h
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)
  · nlinarith [sq_nonneg ‖y‖]

lemma sq_le_two_wt {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1) : ‖y‖ ^ 2 ≤ 2 * wt y := by
  unfold wt
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have h1 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖y‖)]

lemma half_le_wt {y : EuclideanSpace ℝ (Fin d)} (hy : 1 ≤ ‖y‖) : 1 / 2 ≤ wt y := by
  unfold wt
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- the compensated jump integral -/
noncomputable def jumpOp (m : Measure (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, (f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2)) ∂m

lemma levyTypeOperator_eq
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    levyTypeOperator a b ν f t x =
      diffusionOperator (fun y => a (t, y)) (fun y => b (t, y)) f x + jumpOp (ν (t, x)) f x := rfl

/-- first-order Taylor bound via the second derivative -/
lemma taylor1 {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) {B2 : ℝ}
    (hB2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B2) (x y : EuclideanSpace ℝ (Fin d)) :
    |f (x + y) - f x - fderiv ℝ f x y| ≤ B2 * ‖y‖ ^ 2 := by
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  -- Lipschitz bound for the derivative
  have hlip : ∀ v, ‖fderiv ℝ f v - fderiv ℝ f x‖ ≤ B2 * ‖v - x‖ := fun v =>
    (convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd2 z) (fun z _ => hB2 z)
      (Set.mem_univ x) (Set.mem_univ v))
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v => f v - fderiv ℝ f x v
  have hφd : ∀ v, HasFDerivAt φ (fderiv ℝ f v - fderiv ℝ f x) v := fun v =>
    (hd1 v).hasFDerivAt.sub (fderiv ℝ f x).hasFDerivAt
  have hseg : ∀ v ∈ segment ℝ x (x + y), ‖fderiv ℝ φ v‖ ≤ B2 * ‖y‖ := by
    intro v hv
    rw [(hφd v).fderiv]
    have hB0 : 0 ≤ B2 := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) (hB2 x)
    refine (hlip v).trans (mul_le_mul_of_nonneg_left ?_ hB0)
    rw [segment_eq_image'] at hv
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hv
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have := (convex_segment x (x + y)).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => (hφd v).differentiableAt) hseg (left_mem_segment ℝ x (x + y))
    (right_mem_segment ℝ x (x + y))
  simp only [φ, add_sub_cancel_left, map_add] at this
  rw [← Real.norm_eq_abs]
  calc ‖f (x + y) - f x - fderiv ℝ f x y‖ = ‖f (x + y) - (fderiv ℝ f x x + fderiv ℝ f x y) -
        (f x - fderiv ℝ f x x)‖ := by ring_nf
    _ ≤ B2 * ‖y‖ * ‖y‖ := this
    _ = B2 * ‖y‖ ^ 2 := by ring


/-- pointwise bound for the compensated jump integrand -/
lemma jump_integrand_le {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2)| ≤ 8 * B * wt y := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x).1
  have hD1 : |fderiv ℝ f x y| ≤ B * ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hB x).2.1 (norm_nonneg _))
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hw0 := wt_nonneg y
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · have hT := taylor1 hf (fun x => (hB x).2.2) x y
    have e : f (x + y) - f x - fderiv ℝ f x y / (1 + ‖y‖ ^ 2) =
        (f (x + y) - f x - fderiv ℝ f x y) + fderiv ℝ f x y * wt y := by
      unfold wt; field_simp; ring
    rw [e]
    have h2 := sq_le_two_wt hy
    have h3 : |fderiv ℝ f x y * wt y| ≤ B * wt y := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_right (hD1.trans (by nlinarith [norm_nonneg y])) hw0
    calc _ ≤ |f (x + y) - f x - fderiv ℝ f x y| + |fderiv ℝ f x y * wt y| := abs_add_le _ _
      _ ≤ B * ‖y‖ ^ 2 + B * wt y := add_le_add hT h3
      _ ≤ B * (2 * wt y) + B * wt y := by gcongr
      _ ≤ 8 * B * wt y := by nlinarith
  · have hw := half_le_wt hy.le
    have h1 : |fderiv ℝ f x y / (1 + ‖y‖ ^ 2)| ≤ B := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      refine hD1.trans ?_
      nlinarith [sq_nonneg (‖y‖ - 1)]
    calc _ ≤ |f (x + y)| + |f x| + |fderiv ℝ f x y / (1 + ‖y‖ ^ 2)| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ B + B + B := add_le_add (add_le_add (hB _).1 (hB _).1) h1
      _ ≤ 8 * B * wt y := by nlinarith

/-- standing hypotheses on the jump kernel -/
structure NuHyp (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) : Prop where
  fin : ∀ z, Integrable (wt : EuclideanSpace ℝ (Fin d) → ℝ) (ν z)
  meas : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
    Measurable (fun z => ∫ y in Γ, wt y ∂(ν z))
  bdd : ∃ M : ℝ, ∀ z, ∫ y, wt y ∂(ν z) ≤ M

/-- the weighted jump kernel `w ν` -/
noncomputable def kerW {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : NuHyp ν) : ProbabilityTheory.Kernel (ℝ≥0 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun z => (ν z).withDensity (fun y => ((wt y).toNNReal : ℝ≥0∞)), by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    have : (fun z => (ν z).withDensity (fun y => ((wt y).toNNReal : ℝ≥0∞)) s) =
        fun z => ENNReal.ofReal (∫ y in s, wt y ∂(ν z)) := by
      funext z
      rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal (hν.fin z).integrableOn
        (Eventually.of_forall fun y => wt_nonneg y)]
      rfl
    rw [this]
    exact ENNReal.measurable_ofReal.comp (hν.meas s hs)⟩

lemma kerW_apply {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : NuHyp ν) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    kerW hν z = (ν z).withDensity (fun y => ((wt y).toNNReal : ℝ≥0∞)) := rfl

instance {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : NuHyp ν) : ProbabilityTheory.IsFiniteKernel (kerW hν) := by
  obtain ⟨M, hM⟩ := hν.bdd
  refine ⟨⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, fun z => ?_⟩⟩
  rw [kerW_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  show ∫⁻ a, ENNReal.ofReal (wt a) ∂ν z ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (hν.fin z) (Eventually.of_forall fun y => wt_nonneg y)]
  exact ENNReal.ofReal_le_ofReal (hM z)

lemma integral_eq_kerW {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : NuHyp ν) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) {G : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hG : ∀ y, |G y| ≤ K * wt y) :
    ∫ y, G y ∂(ν z) = ∫ y, G y / wt y ∂(kerW hν z) := by
  rw [kerW_apply, integral_withDensity_eq_integral_smul (continuous_wt.measurable.real_toNNReal)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (wt_nonneg y), smul_eq_mul]
  rcases eq_or_ne (wt y) 0 with h | h
  · have : G y = 0 := by have := hG y; rw [h, mul_zero] at this; exact abs_nonpos_iff.1 this
    rw [h, this]; simp
  · field_simp

/-- measurability of parametrized jump integrals -/
lemma measurable_jump {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    (hν : NuHyp ν) {P : Type*} [MeasurableSpace P] {ζ : P → ℝ≥0 × EuclideanSpace ℝ (Fin d)}
    (hζ : Measurable ζ) {G : P → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : Measurable (Function.uncurry G)) {K : ℝ} (hGb : ∀ p y, |G p y| ≤ K * wt y) :
    Measurable (fun p => ∫ y, G p y ∂(ν (ζ p))) := by
  have e : (fun p => ∫ y, G p y ∂(ν (ζ p))) =
      fun p => ∫ y, G p y / wt y ∂((kerW hν).comap ζ hζ p) := by
    funext p
    rw [ProbabilityTheory.Kernel.comap_apply]
    exact integral_eq_kerW hν (ζ p) (hGb p)
  rw [e]
  have hm : Measurable (Function.uncurry fun p y => G p y / wt y) :=
    hG.div (continuous_wt.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right).measurable

lemma integrable_jump {m : Measure (EuclideanSpace ℝ (Fin d))} (hm : Integrable (wt : EuclideanSpace ℝ (Fin d) → ℝ) m)
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : AEStronglyMeasurable G m) {K : ℝ}
    (hGb : ∀ y, |G y| ≤ K * wt y) : Integrable G m :=
  Integrable.mono' (hm.const_mul K) hG (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact hGb y)

lemma abs_integral_jump_le {m : Measure (EuclideanSpace ℝ (Fin d))}
    (hm : Integrable (wt : EuclideanSpace ℝ (Fin d) → ℝ) m) {G : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ} (hGb : ∀ y, |G y| ≤ K * wt y) :
    |∫ y, G y ∂m| ≤ K * ∫ y, wt y ∂m := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hm.const_mul K) (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact hGb y)

end LevyKS

end KS_Jump

section KS_Mp

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyKS

open EthierKurtz

variable {d : ℕ}

/-- standing hypotheses on the coefficients -/
structure CoefHyp
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (M : ℝ) : Prop where
  ha : Measurable a
  hb : Measurable b
  bd : ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M
  hν : NuHyp ν
  nbd : ∀ z, ∫ y, wt y ∂(ν z) ≤ M

lemma CoefHyp.M_nonneg {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
    (h : CoefHyp a b ν M) : 0 ≤ M := (norm_nonneg _).trans (h.bd (0, 0)).1

/-- the generator as a space-time function -/
noncomputable def Gen
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  levyTypeOperator a b ν f z.1 z.2

lemma Gen_eq
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Gen a b ν f z = Lop (a z) (b z) (fderiv ℝ f z.2) (fderiv ℝ (fderiv ℝ f) z.2) +
      jumpOp (ν z) f z.2 := by
  unfold Gen; rw [levyTypeOperator_eq, diffOp_eq _ _ hf]

lemma abs_Gen_le
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
    (hc : CoefHyp a b ν M) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    |Gen a b ν f z| ≤ ((d : ℝ) ^ 2 / 2) * M * B + B * M + 8 * B * M := by
  have hM := hc.M_nonneg
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  rw [Gen_eq a b ν hf]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_Lop_le _ _ _ _).trans ?_
    have h1 := (hc.bd z).1; have h2 := (hc.bd z).2
    have h3 := (hB z.2).2.1; have h4 := (hB z.2).2.2
    have : ((d : ℝ) ^ 2 / 2) * ‖a z‖ * ‖fderiv ℝ (fderiv ℝ f) z.2‖ ≤ ((d : ℝ) ^ 2 / 2) * M * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h4 (by positivity) (by positivity)
    have : ‖fderiv ℝ f z.2‖ * ‖b z‖ ≤ B * M := mul_le_mul h3 h2 (norm_nonneg _) hB0
    linarith
  · unfold jumpOp
    refine (abs_integral_jump_le (hc.hν.fin z) (jump_integrand_le hf hB z.2)).trans ?_
    exact mul_le_mul_of_nonneg_left (hc.nbd z) (by positivity)

lemma measurable_Gen
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
    (hc : CoefHyp a b ν M) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) :
    Measurable (Gen a b ν f) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast ENat.LEInfty.out)
  have e : Gen a b ν f = fun z => Lop (a z) (b z) (fderiv ℝ f z.2) (fderiv ℝ (fderiv ℝ f) z.2) +
      jumpOp (ν z) f z.2 := funext fun z => Gen_eq a b ν hf2 z
  rw [e]
  refine Measurable.add ?_ ?_
  · exact measurable_Lop hc.ha hc.hb ((hf.continuous_fderiv (by simp)).measurable.comp measurable_snd)
      (((hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).measurable.comp measurable_snd)
  · unfold jumpOp
    refine measurable_jump hc.hν measurable_id (G := fun z y => f (z.2 + y) - f z.2 -
      fderiv ℝ f z.2 y / (1 + ‖y‖ ^ 2)) ?_ (fun z y => jump_integrand_le hf2 hB z.2 y)
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        fderiv ℝ f q.1 q.2) :=
      ((hf.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
    refine Continuous.measurable ?_
    refine ((hf.continuous.comp (by fun_prop)).sub (hf.continuous.comp (by fun_prop))).sub ?_
    refine Continuous.div ?_ (by fun_prop) (fun q => by positivity)
    exact hc1.comp (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)

end LevyKS

end KS_Mp

section KS_Mp2

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyKS

open EthierKurtz

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Path integral of a space-time function along `X` over `[s,t]`. -/
noncomputable def PI (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) (w : Ω) : ℝ :=
  ∫ u in (s : ℝ)..(t : ℝ), φ (u.toNNReal, X u.toNNReal w)

lemma measurable_path {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Ω => φ (p.1.toNNReal, X p.1.toNNReal p.2)) := by
  have h1 : Measurable (fun p : ℝ × Ω => (p.1.toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  exact hφ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk (hXm.comp h1))

lemma measurable_PI {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) (s t : ℝ≥0) :
    Measurable (PI φ X s t) := by
  have hm := measurable_path hXm hφ
  have hsm : StronglyMeasurable (Function.uncurry
      (fun (u : ℝ) (w : Ω) => φ (u.toNNReal, X u.toNNReal w))) := hm.stronglyMeasurable
  unfold PI
  simp only [intervalIntegral]
  exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (s : ℝ) t))).measurable).sub
    ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc (t : ℝ) s))).measurable)

lemma abs_PI_le (φ : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {K : ℝ}
    (hb : ∀ z, |φ z| ≤ K) {s t : ℝ≥0} (hst : s ≤ t) (w : Ω) : |PI φ X s t w| ≤ K * (t - s) := by
  unfold PI
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
    (C := K) (f := fun u : ℝ => φ (u.toNNReal, X u.toNNReal w)) (fun u _ => by
      rw [Real.norm_eq_abs]; exact hb _)
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))] at h
  exact h

lemma measurable_comp_path {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) {ρ : ℝ × Ω → ℝ} (hρ : Measurable ρ) :
    Measurable (fun p : ℝ × Ω => X (ρ p).toNNReal p.2) :=
  hXm.comp ((measurable_real_toNNReal.comp hρ).prodMk measurable_snd)

lemma measurable_eval' {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (τ : ℝ≥0) : Measurable (X τ) := by
  have : X τ = (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun w => (τ, w)) := rfl
  rw [this]; exact hX.comp (measurable_const.prodMk measurable_id)

lemma Gen_cut_tendsto
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
    (hc : CoefHyp a b ν M) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {B C : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    (hC : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (fun y => f y * cut n y) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => f y * cut n y)) x‖ ≤ C)
    (z : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => Gen a b ν (fun y => f y * cut n y) z) atTop (𝓝 (Gen a b ν f z)) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast ENat.LEInfty.out)
  have hfn2 : ∀ n, ContDiff ℝ 2 (fun y => f y * cut n y) := fun n =>
    (hf.mul (contDiff_cut n)).of_le (by exact_mod_cast ENat.LEInfty.out)
  have hev : ∀ x, ∀ᶠ n : ℕ in atTop, (fun y => f y * cut n y) =ᶠ[𝓝 x] f := by
    intro x
    filter_upwards [cut_eventually_eq x] with n hn
    filter_upwards [hn] with y hy
    simp [hy]
  simp only [Gen_eq a b ν (hfn2 _), Gen_eq a b ν hf2]
  refine Tendsto.add (tendsto_const_nhds.congr' ?_) ?_
  · filter_upwards [hev z.2] with n hn
    have h1 : fderiv ℝ (fun y => f y * cut n y) =ᶠ[𝓝 z.2] fderiv ℝ f := hn.fderiv
    rw [h1.fderiv_eq, h1.eq_of_nhds]
  · unfold jumpOp
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
    set K := max B C
    have hKn : ∀ n x, |f x * cut n x| ≤ K ∧ ‖fderiv ℝ (fun y => f y * cut n y) x‖ ≤ K ∧
        ‖fderiv ℝ (fderiv ℝ (fun y => f y * cut n y)) x‖ ≤ K := by
      intro n x
      refine ⟨?_, (hC n x).1.trans (le_max_right _ _), (hC n x).2.trans (le_max_right _ _)⟩
      rw [abs_mul, abs_of_nonneg (cut_nonneg n x)]
      calc |f x| * cut n x ≤ B * 1 := mul_le_mul (hB x).1 (cut_le_one n x) (cut_nonneg n x) hB0
        _ ≤ K := by rw [mul_one]; exact le_max_left _ _
    refine tendsto_integral_of_dominated_convergence (fun y => 8 * K * wt y) (fun n => ?_)
      ((hc.hν.fin z).const_mul _) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      refine (((hf.mul (contDiff_cut n)).continuous.comp (by fun_prop)).sub continuous_const).sub ?_
      exact ((continuous_const.clm_apply continuous_id)).div (by fun_prop) (fun y => by positivity)
    · rw [Real.norm_eq_abs]; exact jump_integrand_le (hfn2 n) (hKn n) z.2 y
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev z.2, hev (z.2 + y)] with n h1 h2
      rw [h1.eq_of_nhds, h2.eq_of_nhds, h1.fderiv_eq]

/-- The martingale identity (no history) for smooth test functions with bounded derivatives. -/
lemma mp_bounded
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
    (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ w, (f (X t w) - f (X s w) - PI (Gen a b ν f) X s t w) ∂P = 0 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  set fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y => f y * cut n y with hfn
  have hfn_smooth : ∀ n, ContDiff ℝ ∞ (fn n) := fun n => hf.mul (contDiff_cut n)
  have hfn_supp : ∀ n, HasCompactSupport (fn n) := fun n => (hasCompactSupport_cut n).mul_left
  have hzero : ∀ n, ∫ w, (fn n (X t w) - fn n (X s w) - PI (Gen a b ν (fn n)) X s t w) ∂P
      = 0 := by
    intro n
    have := hX.2.2 (fn n) (hfn_smooth n) (hfn_supp n) s t hst 0 Fin.elim0 (fun i => i.elim0)
      Fin.elim0
    simpa [PI, Gen] using this
  obtain ⟨C, hC⟩ := mul_cut_bound hf hB
  set K0 := max B C
  have hKn : ∀ n x, |fn n x| ≤ K0 ∧ ‖fderiv ℝ (fn n) x‖ ≤ K0 ∧
      ‖fderiv ℝ (fderiv ℝ (fn n)) x‖ ≤ K0 := by
    intro n x
    refine ⟨?_, (hC n x).1.trans (le_max_right _ _), (hC n x).2.trans (le_max_right _ _)⟩
    simp only [hfn]
    rw [abs_mul, abs_of_nonneg (cut_nonneg n x)]
    calc |f x| * cut n x ≤ B * 1 := mul_le_mul (hB x).1 (cut_le_one n x) (cut_nonneg n x) hB0
      _ ≤ K0 := by rw [mul_one]; exact le_max_left _ _
  set K := ((d : ℝ) ^ 2 / 2) * M * K0 + K0 * M + 8 * K0 * M with hK
  have hGn : ∀ n z, |Gen a b ν (fn n) z| ≤ K := fun n z =>
    abs_Gen_le hc ((hfn_smooth n).of_le (by exact_mod_cast ENat.LEInfty.out)) (hKn n) z
  have hXm := hX.1
  have hpt : ∀ w, Tendsto (fun n => fn n (X t w) - fn n (X s w) - PI (Gen a b ν (fn n)) X s t w)
      atTop (𝓝 (f (X t w) - f (X s w) - PI (Gen a b ν f) X s t w)) := by
    intro w
    have hval : ∀ x, ∀ᶠ n in atTop, fn n x = f x := by
      intro x
      filter_upwards [cut_eventually_eq x] with n hn
      simp [hfn, hn.eq_of_nhds]
    refine ((tendsto_const_nhds.congr' ?_).sub (tendsto_const_nhds.congr' ?_)).sub ?_
    · filter_upwards [hval (X t w)] with n hn; exact hn.symm
    · filter_upwards [hval (X s w)] with n hn; exact hn.symm
    · unfold PI
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
        intervalIntegrable_const ?_
      · exact Eventually.of_forall fun n =>
          ((measurable_Gen hc (hfn_smooth n) (hKn n)).comp ((measurable_real_toNNReal).prodMk
            (hXm.comp (measurable_real_toNNReal.prodMk measurable_const)))).aestronglyMeasurable
      · exact Eventually.of_forall fun n => Eventually.of_forall fun u _ => by
          rw [Real.norm_eq_abs]; exact hGn n _
      · exact Eventually.of_forall fun u _ => Gen_cut_tendsto hc hf hB hC _
  have hlim := tendsto_integral_of_dominated_convergence (μ := P)
    (fun _ => K0 + K0 + K * ((t : ℝ) - s)) (fun n => ?_) (integrable_const _) (fun n => ?_)
    (Eventually.of_forall hpt)
  · rw [show (fun n => ∫ w, (fn n (X t w) - fn n (X s w) - PI (Gen a b ν (fn n)) X s t w) ∂P)
        = fun _ => (0 : ℝ) from funext hzero] at hlim
    exact (tendsto_nhds_unique hlim tendsto_const_nhds)
  · have hXt := measurable_eval' hXm t
    have hXs := measurable_eval' hXm s
    exact ((((hfn_smooth n).continuous.measurable.comp hXt).sub
      ((hfn_smooth n).continuous.measurable.comp hXs)).sub
      (measurable_PI hXm (measurable_Gen hc (hfn_smooth n) (hKn n)) s t)).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs]
    have hPI := abs_PI_le (Gen a b ν (fn n)) X (hGn n) hst w
    calc |fn n (X t w) - fn n (X s w) - PI (Gen a b ν (fn n)) X s t w|
        ≤ |fn n (X t w)| + |fn n (X s w)| + |PI (Gen a b ν (fn n)) X s t w| := by
          refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ K0 + K0 + K * ((t : ℝ) - s) := by
          gcongr
          · exact (hKn n _).1
          · exact (hKn n _).1

end LevyKS

end KS_Mp2

section KS_Occ

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyKS

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The resolvent (occupation) functional of a process. -/
noncomputable def Lam (lam : ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ w, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) ∂P

/-- Bounded measurable space-time functions. -/
structure BM (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ) : Prop where
  meas : Measurable φ
  bound : ∀ z, |φ z| ≤ C

lemma BM.nonneg {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (h : BM φ C) : 0 ≤ C :=
  (abs_nonneg _).trans (h.bound 0)

lemma expInt {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    IntegrableOn (fun r : ℝ => C * Real.exp (-(lam * r))) (Set.Ioi 0) := by
  have := (integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0)
  refine IntegrableOn.congr_fun (this.const_mul C) (fun r _ => ?_) measurableSet_Ioi
  ring_nf

lemma integral_expInt {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), C * Real.exp (-(lam * r)) = C / lam := by
  rw [integral_const_mul]
  have := integral_exp_mul_Ioi (a := -lam) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at this
  have e : (fun r => Real.exp (-(lam * r))) = fun r => Real.exp (-lam * r) := by
    funext r; ring_nf
  simp only [e] at *
  rw [this]; field_simp

section
variable {lam : ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

lemma measurable_integrand (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Ω => Real.exp (-(lam * p.1)) * φ (p.1, X p.1.toNNReal p.2)) :=
  (Real.measurable_exp.comp ((measurable_const.mul measurable_fst).neg)).mul
    (hφ.comp (measurable_fst.prodMk (measurable_comp_path hXm measurable_fst)))

lemma inner_integrable (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) (w : Ω) :
    IntegrableOn (fun t => Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) (Set.Ioi 0) := by
  refine Integrable.mono' (expInt hlam C)
    (((measurable_integrand hXm hφ.meas).comp (measurable_id.prodMk measurable_const)
      ).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hφ.bound _) (Real.exp_pos _).le

lemma inner_bound (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) (w : Ω) :
    |∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)| ≤ C / lam := by
  rw [← integral_expInt hlam C, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (inner_integrable hlam hXm hφ w).norm (expInt hlam C) measurableSet_Ioi (fun t _ => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hφ.bound _) (Real.exp_pos _).le

lemma inner_meas (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun w => ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) := by
  have hsm : StronglyMeasurable (Function.uncurry fun t w =>
      Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) :=
    (measurable_integrand hXm hφ).stronglyMeasurable
  exact (hsm.integral_prod_left (μ := volume.restrict (Set.Ioi 0))).measurable

variable {P : Measure Ω} [IsProbabilityMeasure P]

lemma outer_integrable (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) :
    Integrable (fun w => ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(lam * t)) * φ (t, X t.toNNReal w)) P :=
  Integrable.of_bound (inner_meas hXm hφ.meas).aestronglyMeasurable (C / lam)
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact inner_bound hlam hXm hφ w)

lemma abs_Lam_le (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) :
    |Lam lam P X φ| ≤ C / lam := by
  unfold Lam
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C / lam) (Eventually.of_forall fun w => ?_)
    ).trans (by simp)
  rw [Real.norm_eq_abs]; exact inner_bound hlam hXm hφ w

lemma Lam_add (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C) (hψ : BM ψ D) :
    Lam lam P X (fun z => φ z + ψ z) = Lam lam P X φ + Lam lam P X ψ := by
  unfold Lam
  rw [← integral_add (outer_integrable hlam hXm hφ) (outer_integrable hlam hXm hψ)]
  congr 1; funext w
  rw [← integral_add (inner_integrable hlam hXm hφ w) (inner_integrable hlam hXm hψ w)]
  congr 1; funext t; ring

lemma Lam_smul (c : ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    Lam lam P X (fun z => c * φ z) = c * Lam lam P X φ := by
  unfold Lam
  rw [← integral_const_mul]
  congr 1; funext w
  rw [← integral_const_mul]
  congr 1; funext t; ring

lemma Lam_sub (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C) (hψ : BM ψ D) :
    Lam lam P X (fun z => φ z - ψ z) = Lam lam P X φ - Lam lam P X ψ := by
  have hψ' : BM (fun z => (-1) * ψ z) D :=
    ⟨measurable_const.mul hψ.meas, fun z => by rw [abs_mul]; simpa using hψ.bound z⟩
  have := Lam_add (P := P) hlam hXm hφ hψ'
  rw [Lam_smul] at this
  convert this using 2
  · funext z; ring
  · ring

lemma Lam_mono (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C) (hψ : BM ψ D)
    (hle : ∀ z, φ z ≤ ψ z) : Lam lam P X φ ≤ Lam lam P X ψ := by
  unfold Lam
  refine integral_mono (outer_integrable hlam hXm hφ) (outer_integrable hlam hXm hψ) (fun w => ?_)
  refine setIntegral_mono_on (inner_integrable hlam hXm hφ w) (inner_integrable hlam hXm hψ w)
    measurableSet_Ioi (fun t _ => ?_)
  exact mul_le_mul_of_nonneg_left (hle _) (Real.exp_pos _).le

lemma abs_Lam_le_Lam (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C) (hψ : BM ψ D)
    (hle : ∀ z, |φ z| ≤ ψ z) : |Lam lam P X φ| ≤ Lam lam P X ψ := by
  rw [abs_le]
  constructor
  · have hn : BM (fun z => (-1) * φ z) C :=
      ⟨measurable_const.mul hφ.meas, fun z => by rw [abs_mul]; simpa using hφ.bound z⟩
    have := Lam_mono (P := P) hlam hXm hn hψ (fun z => by have := hle z; rw [abs_le] at this; linarith)
    rw [Lam_smul] at this; linarith
  · exact Lam_mono hlam hXm hφ hψ (fun z => (le_abs_self _).trans (hle z))

end

end LevyKS

end KS_Occ

section KS_Moll

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyKS

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Spatial translate of a space-time function. -/
def shiftf (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ (z.1, z.2 + y)

lemma BM.shift {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (h : BM φ C)
    (y : EuclideanSpace ℝ (Fin d)) : BM (shiftf φ y) C :=
  ⟨h.meas.comp (measurable_fst.prodMk (measurable_snd.add_const y)), fun z => h.bound _⟩

section
variable {lam : ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
  [IsProbabilityMeasure P]

lemma measurable_Lam_shift (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (fun y => Lam lam P X (shiftf φ y)) := by
  have hF : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × ℝ =>
      Real.exp (-(lam * q.2)) * φ (q.2, X q.2.toNNReal q.1.2 + q.1.1)) := by
    have hX' : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × ℝ => X q.2.toNNReal q.1.2) :=
      hXm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    exact (Real.measurable_exp.comp ((measurable_const.mul measurable_snd).neg)).mul
      (hφ.comp (measurable_snd.prodMk (hX'.add (measurable_fst.comp measurable_fst))))
  have hG : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × Ω =>
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal q.2 + q.1)) :=
    hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))
  have hH := hG.integral_prod_right' (ν := P)
  unfold Lam shiftf
  exact hH.measurable

/-- Mollified occupation functional. -/
noncomputable def Ld (lam : ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ y, ρ y * Lam lam P X (shiftf φ y)

variable {ρ : EuclideanSpace ℝ (Fin d) → ℝ}

lemma Ld_integrable (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hρ : Integrable ρ) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) :
    Integrable (fun y => ρ y * Lam lam P X (shiftf φ y)) := by
  refine hρ.mul_bdd (c := C / lam) ?_ (Eventually.of_forall fun y => ?_)
  · exact (measurable_Lam_shift hXm hφ.meas).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact abs_Lam_le hlam hXm (hφ.shift y)

lemma Ld_add (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hρ : Integrable ρ) {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C)
    (hψ : BM ψ D) :
    Ld lam P X ρ (fun z => φ z + ψ z) = Ld lam P X ρ φ + Ld lam P X ρ ψ := by
  unfold Ld
  rw [← integral_add (Ld_integrable hlam hXm hρ hφ) (Ld_integrable hlam hXm hρ hψ)]
  congr 1; funext y
  have := Lam_add (P := P) hlam hXm (hφ.shift y) (hψ.shift y)
  have e : shiftf (fun z => φ z + ψ z) y = fun z => shiftf φ y z + shiftf ψ y z := rfl
  rw [e, this]; ring

lemma Ld_smul (c : ℝ) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    Ld lam P X ρ (fun z => c * φ z) = c * Ld lam P X ρ φ := by
  unfold Ld
  rw [← integral_const_mul]
  congr 1; funext y
  have := Lam_smul (lam := lam) (P := P) (X := X) c (shiftf φ y)
  have e : shiftf (fun z => c * φ z) y = fun z => c * shiftf φ y z := rfl
  rw [e, this]; ring

lemma Ld_mono (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hρ : Integrable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ}
    (hφ : BM φ C) (hψ : BM ψ D) (hle : ∀ z, φ z ≤ ψ z) :
    Ld lam P X ρ φ ≤ Ld lam P X ρ ψ :=
  integral_mono (Ld_integrable hlam hXm hρ hφ) (Ld_integrable hlam hXm hρ hψ) (fun y =>
    mul_le_mul_of_nonneg_left (Lam_mono hlam hXm (hφ.shift y) (hψ.shift y)
      (fun z => hle _)) (hρ0 y))

lemma abs_Ld_le_Ld (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hρ : Integrable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ}
    (hφ : BM φ C) (hψ : BM ψ D) (hle : ∀ z, |φ z| ≤ ψ z) :
    |Ld lam P X ρ φ| ≤ Ld lam P X ρ ψ := by
  rw [abs_le]
  constructor
  · have hn : BM (fun z => (-1) * φ z) C :=
      ⟨measurable_const.mul hφ.meas, fun z => by rw [abs_mul]; simpa using hφ.bound z⟩
    have := Ld_mono (P := P) hlam hXm hρ hρ0 hn hψ
      (fun z => by have := hle z; rw [abs_le] at this; linarith)
    rw [Ld_smul] at this; linarith
  · exact Ld_mono hlam hXm hρ hρ0 hφ hψ (fun z => (le_abs_self _).trans (hle z))

lemma Ld_sub (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hρ : Integrable ρ) {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C D : ℝ} (hφ : BM φ C)
    (hψ : BM ψ D) :
    Ld lam P X ρ (fun z => φ z - ψ z) = Ld lam P X ρ φ - Ld lam P X ρ ψ := by
  have hψ' : BM (fun z => (-1) * ψ z) D :=
    ⟨measurable_const.mul hψ.meas, fun z => by rw [abs_mul]; simpa using hψ.bound z⟩
  have := Ld_add (P := P) hlam hXm hρ hφ hψ'
  rw [Ld_smul] at this
  convert this using 2
  · funext z; ring
  · ring

end

/-- Hölder bound along one path. -/
lemma path_holder {p q : ℝ} (hpq : p.HolderConjugate q) {lam : ℝ}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Measurable ρ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y, ‖ρ y‖ₑ * (‖Real.exp (-(lam * t))‖ₑ * ‖φ (t, x t + y)‖ₑ) ≤
      ((∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q) * ∫⁻ y, ‖ρ y‖ₑ ^ q) ^ (1 / q) *
      (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) := by
  set μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  have htr : ∀ t, ∫⁻ y, ‖ρ y‖ₑ * (‖Real.exp (-(lam * t))‖ₑ * ‖φ (t, x t + y)‖ₑ) =
      ∫⁻ y, (‖Real.exp (-(lam * t))‖ₑ * ‖ρ (y - x t)‖ₑ) * ‖φ (t, y)‖ₑ := by
    intro t
    rw [← lintegral_add_right_eq_self (fun y => (‖Real.exp (-(lam * t))‖ₑ * ‖ρ (y - x t)‖ₑ) *
      ‖φ (t, y)‖ₑ) (x t)]
    congr 1; funext y
    simp only [add_sub_cancel_right, add_comm (x t) y]
    ring
  simp_rw [htr]
  have hG : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      ‖Real.exp (-(lam * z.1))‖ₑ * ‖ρ (z.2 - x z.1)‖ₑ) := by
    fun_prop
  have hF : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖φ z‖ₑ) := hφ.enorm
  have hprod : ∫⁻ t, (∫⁻ y, (‖Real.exp (-(lam * t))‖ₑ * ‖ρ (y - x t)‖ₑ) * ‖φ (t, y)‖ₑ) ∂μ =
      ∫⁻ z, ‖φ z‖ₑ * (‖Real.exp (-(lam * z.1))‖ₑ * ‖ρ (z.2 - x z.1)‖ₑ) ∂(μ.prod volume) := by
    rw [lintegral_prod (f := fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      ‖φ z‖ₑ * (‖Real.exp (-(lam * z.1))‖ₑ * ‖ρ (z.2 - x z.1)‖ₑ)) (hF.mul hG).aemeasurable]
    congr 1; funext t; congr 1; funext y; ring
  rw [hprod]
  have hq0 : (0:ℝ) ≤ q := hpq.symm.nonneg
  have hK : ∫⁻ z, (‖Real.exp (-(lam * z.1))‖ₑ * ‖ρ (z.2 - x z.1)‖ₑ) ^ q ∂(μ.prod volume) =
      (∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q) * ∫⁻ y, ‖ρ y‖ₑ ^ q := by
    rw [lintegral_prod (f := fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      (‖Real.exp (-(lam * z.1))‖ₑ * ‖ρ (z.2 - x z.1)‖ₑ) ^ q) (hG.pow_const q).aemeasurable]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
    rw [← lintegral_mul_const _ (by fun_prop)]
    congr 1; funext t
    rw [lintegral_const_mul' _ _ (by simp)]
    congr 1
    exact lintegral_sub_right_eq_self (fun y => ‖ρ y‖ₑ ^ q) (x t)
  have hP : ∫⁻ z, ‖φ z‖ₑ ^ p ∂(μ.prod volume) ≤ ∫⁻ z, ‖φ z‖ₑ ^ p := by
    rw [lintegral_prod _ (hF.pow_const p).aemeasurable, Measure.volume_eq_prod,
      lintegral_prod _ (hF.pow_const p).aemeasurable]
    exact setLIntegral_le_lintegral _ _
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod volume) hpq hF.aemeasurable hG.aemeasurable
  simp only [Pi.mul_apply] at hH
  refine hH.trans ?_
  rw [hK, mul_comm]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hP (by simp [hpq.pos.le])) _



/-- A priori bound for the mollified functional. -/
lemma Ld_apriori {p q : ℝ} (hpq : p.HolderConjugate q) {lam : ℝ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρm : Measurable ρ)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) :
    ‖Ld lam P X ρ φ‖ₑ ≤
      ((∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q) * ∫⁻ y, ‖ρ y‖ₑ ^ q) ^ (1 / q) *
      (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) := by
  set K := ((∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q) *
    ∫⁻ y, ‖ρ y‖ₑ ^ q) ^ (1 / q) * (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) with hK
  set A : EuclideanSpace ℝ (Fin d) → Ω → ℝ → ℝ≥0∞ := fun y w t =>
    ‖Real.exp (-(lam * t))‖ₑ * ‖φ (t, X t.toNNReal w + y)‖ₑ with hA
  have hAm : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × ℝ => A q.1.1 q.1.2 q.2) := by
    have hX' : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × Ω) × ℝ => X q.2.toNNReal q.1.2) :=
      hXm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    refine (Measurable.enorm ?_).mul (hφ.meas.comp (measurable_snd.prodMk
      (hX'.add (measurable_fst.comp measurable_fst)))).enorm
    exact Real.measurable_exp.comp ((measurable_const.mul measurable_snd).neg)
  have hLam : ∀ y, ‖Lam lam P X (shiftf φ y)‖ₑ ≤ ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), A y w t) ∂P := by
    intro y
    unfold Lam
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    congr 1; funext t
    simp only [hA, shiftf, enorm_mul]
  have h1 : ‖Ld lam P X ρ φ‖ₑ ≤ ∫⁻ y, ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ‖ρ y‖ₑ * A y w t) ∂P := by
    unfold Ld
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul]
    refine (mul_le_mul_right (hLam y) _).trans (le_of_eq ?_)
    rw [← lintegral_const_mul' _ _ (by simp)]
    congr 1; funext w
    rw [← lintegral_const_mul' _ _ (by simp)]
  have hm2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × Ω =>
      ∫⁻ t in Set.Ioi (0 : ℝ), ‖ρ q.1‖ₑ * A q.1 q.2 t) :=
    ((hρm.comp (measurable_fst.comp measurable_fst)).enorm.mul hAm).lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun y w => ∫⁻ t in Set.Ioi (0 : ℝ), ‖ρ y‖ₑ * A y w t)
    hm2.aemeasurable] at h1
  refine h1.trans ?_
  have hw : ∀ w, ∫⁻ y, ∫⁻ t in Set.Ioi (0 : ℝ), ‖ρ y‖ₑ * A y w t ≤ K := by
    intro w
    rw [lintegral_lintegral_swap]
    · exact path_holder hpq hρm hφ.meas (hXm.comp ((measurable_real_toNNReal).prodMk
        measurable_const))
    · have hm3 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ => ‖ρ q.1‖ₑ * A q.1 w q.2) :=
        (hρm.comp measurable_fst).enorm.mul (hAm.comp ((measurable_fst.prodMk measurable_const).prodMk
          measurable_snd))
      exact hm3.aemeasurable
  refine (lintegral_mono hw).trans ?_
  simp

end LevyKS

end KS_Moll

section KS_Kry

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

variable {d : ℕ}

/-- The one-step improvement of a real `L^p` bound, by density of smooth compactly supported
functions. -/
lemma iterate_step {p : ℝ} (hp : 1 ≤ p) (F : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (hsub : ∀ φ ψ C D, BM φ C → BM ψ D → F (fun z => φ z - ψ z) = F φ - F ψ)
    {C₀ : ℝ}
    (hstep : ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ g₀ B, BM g₀ B ∧ 2 * eLpNorm g₀ (ENNReal.ofReal p) volume ≤
          eLpNorm h (ENNReal.ofReal p) volume ∧
        |F h| ≤ C₀ * (eLpNorm h (ENNReal.ofReal p) volume).toReal + |F g₀|)
    {c : ℝ} (hc : 0 ≤ c)
    (hS : ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ c * (eLpNorm φ (ENNReal.ofReal p) volume).toReal) (hC₀ : 0 ≤ C₀) :
    ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ (C₀ + c / 2) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
  intro φ C hφ hfin
  set pp := ENNReal.ofReal p with hpp
  have hpp1 : 1 ≤ pp := by rw [hpp]; simpa using ENNReal.ofReal_le_ofReal hp
  have hpptop : pp ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem : MemLp φ pp volume := ⟨hφ.meas.aestronglyMeasurable, lt_top_iff_ne_top.2 hfin⟩
  set N := (eLpNorm φ pp volume).toReal with hN
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη' : 0 < η / (2 * c + C₀ + 1) := by positivity
  obtain ⟨h, hhc, hhs, hhd⟩ := hmem.exist_eLpNorm_sub_le hpptop hpp1 hη'
  obtain ⟨Bh, hBh⟩ := hhs.continuous.bounded_above_of_compact_support hhc
  have hhBM : BM h Bh := ⟨hhs.continuous.measurable, fun z => by
    simpa [Real.norm_eq_abs] using hBh z⟩
  have hdBM : BM (fun z => φ z - h z) (C + Bh) := ⟨hφ.meas.sub hhBM.meas, fun z =>
    (abs_sub _ _).trans (add_le_add (hφ.bound z) (hhBM.bound z))⟩
  obtain ⟨g₀, B, hg₀, hg₀n, hFh⟩ := hstep h hhs hhc
  -- norms
  have hd : eLpNorm (fun z => φ z - h z) pp volume ≤ ENNReal.ofReal (η / (2 * c + C₀ + 1)) := hhd
  have hdfin : eLpNorm (fun z => φ z - h z) pp volume ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
  have hh : eLpNorm h pp volume ≤ eLpNorm φ pp volume +
      eLpNorm (fun z => φ z - h z) pp volume := by
    have e : h = fun z => φ z - (φ z - h z) := by funext z; ring
    conv_lhs => rw [e]
    exact eLpNorm_sub_le hφ.meas.aestronglyMeasurable hdBM.meas.aestronglyMeasurable hpp1
  have hhfin : eLpNorm h pp volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, hdfin⟩) hh
  have hgfin : eLpNorm g₀ pp volume ≠ ⊤ := by
    refine ne_top_of_le_ne_top hhfin (le_trans ?_ hg₀n)
    exact le_mul_of_one_le_left (zero_le) (by norm_num)
  -- real versions
  have rd : (eLpNorm (fun z => φ z - h z) pp volume).toReal ≤ η / (2 * c + C₀ + 1) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
    rwa [ENNReal.toReal_ofReal hη'.le] at this
  have rh : (eLpNorm h pp volume).toReal ≤ N + η / (2 * c + C₀ + 1) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hdfin⟩) hh
    rw [ENNReal.toReal_add hfin hdfin] at this
    linarith
  have rg : 2 * (eLpNorm g₀ pp volume).toReal ≤ (eLpNorm h pp volume).toReal := by
    have := ENNReal.toReal_mono hhfin hg₀n
    rwa [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at this
  -- the estimate
  have hsplit : F φ = F (fun z => φ z - h z) + F h := by
    rw [hsub φ h C Bh hφ hhBM]; ring
  have e1 := hS _ _ hdBM hdfin
  have e2 := hS _ _ hg₀ hgfin
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hrat : η / (2 * c + C₀ + 1) * (2 * c + C₀ + 1) = η := by
    field_simp
  rw [hsplit]
  calc |F (fun z => φ z - h z) + F h| ≤ |F (fun z => φ z - h z)| + |F h| := abs_add_le _ _
    _ ≤ c * (η / (2 * c + C₀ + 1)) + (C₀ * (eLpNorm h pp volume).toReal +
          c * (eLpNorm g₀ pp volume).toReal) := by
        gcongr
        · exact e1.trans (mul_le_mul_of_nonneg_left rd hc)
        · exact hFh.trans (by linarith)
    _ ≤ c * (η / (2 * c + C₀ + 1)) + (C₀ + c / 2) * (N + η / (2 * c + C₀ + 1)) := by
        nlinarith [ENNReal.toReal_nonneg (a := eLpNorm g₀ pp volume)]
    _ ≤ (C₀ + c / 2) * N + η := by
        have : 0 ≤ η / (2 * c + C₀ + 1) := hη'.le
        nlinarith


/-- The iteration `c ↦ C₀ + c / 2` starting from an a priori bound. -/
theorem iterate_bound {p : ℝ} (hp : 1 ≤ p) (F : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (hsub : ∀ φ ψ C D, BM φ C → BM ψ D → F (fun z => φ z - ψ z) = F φ - F ψ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hstep : ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ g₀ B, BM g₀ B ∧ 2 * eLpNorm g₀ (ENNReal.ofReal p) volume ≤
          eLpNorm h (ENNReal.ofReal p) volume ∧
        |F h| ≤ C₀ * (eLpNorm h (ENNReal.ofReal p) volume).toReal + |F g₀|)
    {K : ℝ} (hK : 0 ≤ K)
    (hS : ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ K * (eLpNorm φ (ENNReal.ofReal p) volume).toReal) :
    ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ (2 * C₀) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
  have hn : ∀ n : ℕ, ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ (2 * C₀ + K / 2 ^ n) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
    intro n
    induction n with
    | zero =>
      intro φ C hφ hfin
      refine (hS φ C hφ hfin).trans (mul_le_mul_of_nonneg_right (by simp; linarith)
        ENNReal.toReal_nonneg)
    | succ n ih =>
      intro φ C hφ hfin
      have := iterate_step hp F hsub hstep (by positivity) ih hC₀ φ C hφ hfin
      refine this.trans (le_of_eq ?_)
      congr 1
      rw [pow_succ]; ring
  intro φ C hφ hfin
  have ht : Tendsto (fun n : ℕ => (2 * C₀ + K / 2 ^ n) *
      (eLpNorm φ (ENNReal.ofReal p) volume).toReal) atTop
      (𝓝 ((2 * C₀ + 0) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal)) := by
    refine Tendsto.mul_const _ (tendsto_const_nhds.add ?_)
    have : Tendsto (fun n : ℕ => K * (1 / 2) ^ n) atTop (𝓝 (K * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul K
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [add_zero] at ht
  exact ge_of_tendsto' ht fun n => hn n φ C hφ hfin

end LevyKS

end KS_Kry

section KS_Fin

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

section
variable {lam : ℝ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The extended-valued occupation functional of a nonnegative function. -/
noncomputable def LamE (lam : ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) * φ (t, X t.toNNReal w))) ∂P

lemma Lam_eq_LamE (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) (hφ0 : ∀ z, 0 ≤ φ z) :
    Lam lam P X φ = (LamE lam P X φ).toReal := by
  unfold Lam LamE
  have hin : ∀ w, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal w) =
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) * φ (t, X t.toNNReal w))).toReal := by
    intro w
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t =>
      mul_nonneg (Real.exp_pos _).le (hφ0 _)) (inner_integrable hlam hXm hφ w).aestronglyMeasurable
  simp_rw [hin]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => ENNReal.toReal_nonneg)]
  · congr 1
    refine lintegral_congr fun w => ?_
    refine ENNReal.ofReal_toReal ?_
    have := (inner_integrable hlam hXm hφ w)
    exact ne_of_lt ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t =>
      mul_nonneg (Real.exp_pos _).le (hφ0 _))).1 this.2)
  · have : ∀ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) *
        φ (t, X t.toNNReal w))).toReal =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) * φ (t, X t.toNNReal w) := fun w => (hin w).symm
    simp_rw [this]
    exact (inner_meas hXm hφ.meas).aestronglyMeasurable

lemma LamE_le_liminf (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hψ : LowerSemicontinuous ψ) (hψm : Measurable ψ) :
    LamE lam P X ψ ≤ liminf (fun y => LamE lam P X (shiftf ψ y)) (𝓝 0) := by
  unfold LamE
  have hpt : ∀ w t, ENNReal.ofReal (Real.exp (-(lam * t)) * ψ (t, X t.toNNReal w)) ≤
      liminf (fun y => ENNReal.ofReal (Real.exp (-(lam * t)) *
        shiftf ψ y (t, X t.toNNReal w))) (𝓝 0) := by
    intro w t
    set e := Real.exp (-(lam * t)) with he
    have hG : Continuous (fun s : ℝ => ENNReal.ofReal (e * s)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
    have hGm : Monotone (fun s : ℝ => ENNReal.ofReal (e * s)) := fun s s' h =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
    have hsh : Continuous (fun y : EuclideanSpace ℝ (Fin d) => (t, X t.toNNReal w + y)) := by
      fun_prop
    have hl := (hG.comp_lowerSemicontinuous (hψ.comp hsh) hGm).le_liminf 0
    simpa [Function.comp_def, shiftf] using hl
  have hmeas : ∀ y, Measurable (fun p : ℝ × Ω => ENNReal.ofReal (Real.exp (-(lam * p.1)) *
      shiftf ψ y (p.1, X p.1.toNNReal p.2))) := by
    intro y
    exact ENNReal.measurable_ofReal.comp (measurable_integrand hXm
      (hψm.comp (measurable_fst.prodMk (measurable_snd.add_const y))))
  calc ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) *
        ψ (t, X t.toNNReal w))) ∂P
      ≤ ∫⁻ w, (∫⁻ t in Set.Ioi (0 : ℝ), liminf (fun y => ENNReal.ofReal (Real.exp (-(lam * t)) *
        shiftf ψ y (t, X t.toNNReal w))) (𝓝 0)) ∂P :=
        lintegral_mono fun w => lintegral_mono fun t => hpt w t
    _ ≤ ∫⁻ w, liminf (fun y => ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) *
        shiftf ψ y (t, X t.toNNReal w))) (𝓝 0) ∂P := by
        refine lintegral_mono fun w => lintegral_liminf_le' fun y => ?_
        exact ((hmeas y).comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ ≤ _ := by
        refine lintegral_liminf_le' fun y => ?_
        exact ((hmeas y).lintegral_prod_left').aemeasurable

lemma LamE_le (hlam : 0 < lam) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) :
    LamE lam P X φ ≤ ENNReal.ofReal (C / lam) := by
  unfold LamE
  have hin : ∀ w, ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam * t)) *
      φ (t, X t.toNNReal w)) ≤ ENNReal.ofReal (C / lam) := by
    intro w
    rw [← integral_expInt hlam C, ofReal_integral_eq_lintegral_ofReal (expInt hlam C)
      (Eventually.of_forall fun t => mul_nonneg hφ.nonneg (Real.exp_pos _).le)]
    refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hφ.bound _)) (Real.exp_pos _).le
  refine (lintegral_mono hin).trans ?_
  simp

lemma Lam_nonneg (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hφ : BM φ C) (hφ0 : ∀ z, 0 ≤ φ z) :
    0 ≤ Lam lam P X φ := by
  rw [Lam_eq_LamE hlam hXm hφ hφ0]; exact ENNReal.toReal_nonneg

/-- Passage to the limit along mollifiers for a lower semicontinuous function. -/
theorem Lam_le_of_Ld (hlam : 0 < lam) (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hψ : LowerSemicontinuous ψ) (hψB : BM ψ B)
    (hψ0 : ∀ z, 0 ≤ ψ z) {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ∀ n, Integrable (ρ n))
    (hρ0 : ∀ n y, 0 ≤ ρ n y) (hρ1 : ∀ n, ∫ y, ρ n y = 1)
    (hρs : ∀ (n : ℕ) y, ((n : ℝ) + 1)⁻¹ ≤ ‖y‖ → ρ n y = 0) {A : ℝ}
    (hA : ∀ n, Ld lam P X (ρ n) ψ ≤ A) : Lam lam P X ψ ≤ A := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hev : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      Lam lam P X ψ - η ≤ Lam lam P X (shiftf ψ y) := by
    by_cases hc : Lam lam P X ψ - η ≤ 0
    · exact Eventually.of_forall fun y => hc.trans
        (Lam_nonneg hlam hXm (hψB.shift y) (fun z => hψ0 _))
    · replace hc := not_le.1 hc
      have h1 : ENNReal.ofReal (Lam lam P X ψ - η) < LamE lam P X ψ := by
        rw [Lam_eq_LamE hlam hXm hψB hψ0] at hc ⊢
        refine lt_of_lt_of_le ?_ ENNReal.ofReal_toReal_le
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      have h2 := eventually_lt_of_lt_liminf (lt_of_lt_of_le h1
        (LamE_le_liminf hXm hψ hψB.meas))
      filter_upwards [h2] with y hy
      have hfin : LamE lam P X (shiftf ψ y) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (LamE_le hlam (hψB.shift y))
      rw [Lam_eq_LamE hlam hXm (hψB.shift y) (fun z => hψ0 _)]
      exact ((ENNReal.ofReal_lt_iff_lt_toReal hc.le hfin).1 hy).le
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have key : Lam lam P X ψ - η ≤ Ld lam P X (ρ n) ψ := by
    unfold Ld
    calc Lam lam P X ψ - η = ∫ y, ρ n y * (Lam lam P X ψ - η) := by
          rw [integral_mul_const, hρ1, one_mul]
      _ ≤ ∫ y, ρ n y * Lam lam P X (shiftf ψ y) := by
          refine integral_mono ((hρ n).mul_const _) (Ld_integrable hlam hXm (hρ n) hψB)
            (fun y => ?_)
          by_cases hy : ((n : ℝ) + 1)⁻¹ ≤ ‖y‖
          · simp [hρs n y hy]
          · replace hy := not_le.1 hy
            refine mul_le_mul_of_nonneg_left (hball y ?_) (hρ0 n y)
            rw [Metric.mem_ball, dist_zero_right]
            refine hy.trans ?_
            simpa [one_div] using hn
  linarith [hA n]

end

/-- Vitali–Carathéodory in `L^p` form: a bounded measurable function is dominated by a bounded
lower semicontinuous function of almost the same `L^p` norm. -/
theorem exists_lsc_above {p : ℝ} (hp : 1 ≤ p) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hφ : BM φ B) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, LowerSemicontinuous ψ ∧ BM ψ B ∧ (∀ z, 0 ≤ ψ z) ∧
      (∀ z, |φ z| ≤ ψ z) ∧ eLpNorm ψ (ENNReal.ofReal p) volume ≤
        eLpNorm φ (ENNReal.ofReal p) volume + ENNReal.ofReal η := by
  have hp0 : 0 < p := by linarith
  have hB : 0 ≤ B := hφ.nonneg
  set f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z => ‖φ z‖ₑ ^ p with hf
  have hfm : Measurable f := hφ.meas.enorm.pow_const p
  obtain ⟨g, hfg, hglsc, hgint⟩ := exists_le_lowerSemicontinuous_lintegral_ge
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) f hfm
    (ε := ENNReal.ofReal (η ^ p)) (by simp; positivity)
  set c : ℝ≥0∞ := ENNReal.ofReal (B ^ p) with hc
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set m : ℝ≥0∞ → ℝ := fun x => (ENNReal.truncateToReal c x) ^ p⁻¹ with hm
  have hmc : Continuous m :=
    (Real.continuous_rpow_const (by positivity)).comp (ENNReal.continuous_truncateToReal hctop)
  have hmm : Monotone m := fun x y h =>
    Real.rpow_le_rpow ENNReal.truncateToReal_nonneg (ENNReal.monotone_truncateToReal hctop h)
      (by positivity)
  have hψlsc : LowerSemicontinuous (m ∘ g) := hmc.comp_lowerSemicontinuous hglsc hmm
  have hm0 : ∀ x, 0 ≤ m x := fun x => Real.rpow_nonneg ENNReal.truncateToReal_nonneg _
  have hmp : ∀ x, (m x) ^ p = ENNReal.truncateToReal c x := fun x =>
    Real.rpow_inv_rpow ENNReal.truncateToReal_nonneg hp0.ne'
  have hmB : ∀ x, m x ≤ B := by
    intro x
    have h1 : ENNReal.truncateToReal c x ≤ B ^ p := by
      refine (ENNReal.truncateToReal_le hctop).trans ?_
      rw [hc, ENNReal.toReal_ofReal (by positivity)]
    calc m x ≤ (B ^ p) ^ p⁻¹ :=
          Real.rpow_le_rpow ENNReal.truncateToReal_nonneg h1 (by positivity)
      _ = B := Real.rpow_rpow_inv hB hp0.ne'
  refine ⟨m ∘ g, hψlsc, ⟨hψlsc.measurable, fun z => ?_⟩, fun z => hm0 _, fun z => ?_, ?_⟩
  · rw [Function.comp_apply, abs_of_nonneg (hm0 _)]; exact hmB _
  · -- domination
    have habs : ENNReal.ofReal (|φ z| ^ p) ≤ min c (g z) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.enorm_eq_ofReal_abs]
      refine le_min ?_ (hfg z)
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hφ.bound z) hp0.le)
    have hmin : min c (g z) ≠ ⊤ := ne_top_of_le_ne_top hctop (min_le_left _ _)
    have h2 : |φ z| ^ p ≤ ENNReal.truncateToReal c (g z) :=
      (ENNReal.ofReal_le_iff_le_toReal hmin).1 habs
    calc |φ z| = (|φ z| ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (abs_nonneg _) hp0.ne').symm
      _ ≤ (ENNReal.truncateToReal c (g z)) ^ p⁻¹ :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
  · -- the norm
    have hpp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
    have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpp0 ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hpp0 ENNReal.ofReal_ne_top, hpt]
    have hpt' : ∀ z, ‖(m ∘ g) z‖ₑ ^ p ≤ g z := by
      intro z
      rw [Function.comp_apply, Real.enorm_eq_ofReal (hm0 _),
        ENNReal.ofReal_rpow_of_nonneg (hm0 _) hp0.le, hmp]
      unfold ENNReal.truncateToReal
      rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top hctop (min_le_left _ _))]
      exact min_le_right _ _
    calc (∫⁻ z, ‖(m ∘ g) z‖ₑ ^ p) ^ (1 / p) ≤ ((∫⁻ z, f z) + ENNReal.ofReal (η ^ p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow ((lintegral_mono hpt').trans hgint) (by positivity)
      _ ≤ (∫⁻ z, f z) ^ (1 / p) + (ENNReal.ofReal (η ^ p)) ^ (1 / p) :=
          ENNReal.rpow_add_le_add_rpow (p := 1 / p) _ _ (by positivity) (by
            rw [div_le_one hp0]; exact hp)
      _ = (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) + ENNReal.ofReal η := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), one_div,
            Real.rpow_rpow_inv hη.le hp0.ne']

/-- The standard mollifier at scale `1/(n+1)`. -/
noncomputable def mollBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨((n : ℝ) + 1)⁻¹ / 2, ((n : ℝ) + 1)⁻¹, by positivity, by
    have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith⟩

/-- The normalized mollifier. -/
noncomputable def moll (n : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := (mollBump n).normed volume

lemma moll_integrable (n : ℕ) : Integrable (moll (d := d) n) := (mollBump n).integrable_normed

lemma moll_measurable (n : ℕ) : Measurable (moll (d := d) n) :=
  (mollBump n).continuous_normed.measurable

lemma moll_nonneg (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ moll n y :=
  (mollBump n).nonneg_normed y

lemma moll_integral [NeZero d] (n : ℕ) : ∫ y, moll (d := d) n y = 1 :=
  (mollBump n).integral_normed

lemma moll_support (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) (hy : ((n : ℝ) + 1)⁻¹ ≤ ‖y‖) :
    moll n y = 0 := by
  have h := (mollBump (d := d) n).support_normed_eq (μ := volume)
  by_contra hne
  have hmem : y ∈ Function.support (moll (d := d) n) := hne
  unfold moll at hmem
  rw [h, Metric.mem_ball, dist_zero_right] at hmem
  exact absurd hy (not_le.2 (by simpa [mollBump] using hmem))

lemma moll_lintegral {q : ℝ} (hq : 0 < q) (n : ℕ) :
    ∫⁻ y, ‖moll (d := d) n y‖ₑ ^ q ≠ ⊤ := by
  have hmem : MemLp (moll (d := d) n) (ENNReal.ofReal q) volume :=
    (mollBump n).continuous_normed.memLp_of_hasCompactSupport (mollBump n).hasCompactSupport_normed
  have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hq)
    ENNReal.ofReal_ne_top).1 hmem.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hq.le] at h
  exact h.ne

end LevyKS

end KS_Fin

section KS_Bound

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma expq_finite {lam q : ℝ} (hlam : 0 < lam) (hq : 1 ≤ q) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q ≠ ⊤ := by
  have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q ≤ ‖1 * Real.exp (-(lam * t))‖ₑ := by
    intro t ht
    rw [one_mul]
    refine ENNReal.rpow_le_self_of_le_one ?_ hq
    rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
    have : 0 < lam * t := mul_pos hlam ht
    linarith
  refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioi h1)
  exact (expInt hlam 1).2.ne

lemma Ld_bound_real [NeZero d] {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam : 0 < lam)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |Ld lam P X (moll n) φ| ≤ K * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p with hq
  have hq1 : 1 ≤ q := (Real.HolderConjugate.symm hpq).lt.le
  set Kn := ((∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-(lam * t))‖ₑ ^ q) *
    ∫⁻ y, ‖moll (d := d) n y‖ₑ ^ q) ^ (1 / q) with hKn
  have hKn : Kn ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (expq_finite hlam hq1) (moll_lintegral (by linarith) n))
  refine ⟨Kn.toReal, ENNReal.toReal_nonneg, fun φ C hφ hfin => ?_⟩
  have h := Ld_apriori (P := P) hpq hXm (moll_measurable n) hφ (lam := lam)
  have hp0 : (0 : ℝ) < p := by linarith
  have he : (∫⁻ z, ‖φ z‖ₑ ^ p) ^ (1 / p) = eLpNorm φ (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
  rw [he] at h
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hKn hfin) h
  rw [ENNReal.toReal_mul, Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  exact h2

end LevyKS

end KS_Bound

section KS_U

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

open EthierKurtz

variable {d : ℕ}

/-- Spatial gradient of a space-time function. -/
noncomputable def D1u (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  fderiv ℝ (fun x => u (z.1, x)) z.2

/-- Spatial Hessian of a space-time function. -/
noncomputable def D2u (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2

/-- Time derivative of a space-time function. -/
noncomputable def dtu (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  fderiv ℝ u z ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))

/-- Smooth space-time functions with bounded derivatives up to order three. -/
structure GoodU (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  bd : ∀ k : ℕ, k ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ B

lemma norm_inr_le : ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [ContinuousLinearMap.inr_apply, Prod.norm_def]
  simp

lemma slice_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) (k : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k (fun x => f (t, x)) x‖ ≤ ‖iteratedFDeriv ℝ k f (t, x)‖ := by
  set L := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)) with hL
  have e : (fun x => f (t, x)) = (fun z => f ((t, 0) + z)) ∘ L := by
    funext x; simp [hL]
  have hg : ContDiff ℝ ∞ (fun z => f ((t, 0) + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [e, L.iteratedFDeriv_comp_right hg x (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)),
    iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : (∏ _i : Fin k, ‖L‖) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_inr_le)
  have h2 : (t, (0 : EuclideanSpace ℝ (Fin d))) + L x = (t, x) := by simp [hL]
  rw [h2]
  exact mul_le_of_le_one_right (norm_nonneg _) h1

lemma bd_of_iter {φ : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (h : ∀ k : ℕ, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    |φ x| ≤ B ∧ ‖fderiv ℝ φ x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ B := by
  refine ⟨?_, ?_, ?_⟩
  · have := h 0 (by norm_num) x; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  · have := h 1 (by norm_num) x; rwa [norm_iteratedFDeriv_one] at this
  · have := h 2 le_rfl x; rwa [← norm_fderiv_fderiv_eq] at this

lemma slice_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × EuclideanSpace ℝ (Fin d) → F} (hf : Differentiable ℝ f) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x => f (t, x)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
  ((hf (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv

namespace GoodU

variable {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}

lemma B_nonneg (hu : GoodU u B) : 0 ≤ B := (norm_nonneg _).trans (hu.bd 0 (by norm_num) 0)

lemma abs_le (hu : GoodU u B) (z : ℝ × EuclideanSpace ℝ (Fin d)) : |u z| ≤ B := by
  have := hu.bd 0 (by norm_num) z
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

lemma slice_smooth (hu : GoodU u B) (t : ℝ) : ContDiff ℝ ∞ (fun x => u (t, x)) :=
  hu.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma slice_bd (hu : GoodU u B) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |u (t, x)| ≤ B ∧ ‖fderiv ℝ (fun x => u (t, x)) x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fun x => u (t, x))) x‖ ≤ B :=
  bd_of_iter (fun k hk x => (slice_iter hu.smooth k t x).trans (hu.bd k (by omega) _)) x

lemma dtu_smooth (hu : GoodU u B) : ContDiff ℝ ∞ (dtu u) :=
  (hu.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dtu_iter (hu : GoodU u B) (k : ℕ) (hk : k ≤ 2) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ k (dtu u) z‖ ≤ B := by
  have hf' : ContDiff ℝ ∞ (fderiv ℝ u) := hu.smooth.fderiv_right (m := ∞) (by simp)
  have h := norm_iteratedFDeriv_clm_apply_const
    (c := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))) (x := z) (n := k) hf'.contDiffAt
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  refine h.trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  have hn : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))‖ = 1 := by simp [Prod.norm_def]
  rw [hn, one_mul]; exact hu.bd (k + 1) (by omega) z

lemma dtu_abs_le (hu : GoodU u B) (z : ℝ × EuclideanSpace ℝ (Fin d)) : |dtu u z| ≤ B := by
  have := hu.dtu_iter 0 (by norm_num) z
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

lemma dtu_slice_smooth (hu : GoodU u B) (t : ℝ) : ContDiff ℝ ∞ (fun x => dtu u (t, x)) :=
  hu.dtu_smooth.comp (contDiff_const.prodMk contDiff_id)

lemma dtu_slice_bd (hu : GoodU u B) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |dtu u (t, x)| ≤ B ∧ ‖fderiv ℝ (fun x => dtu u (t, x)) x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fun x => dtu u (t, x))) x‖ ≤ B :=
  bd_of_iter (fun k hk x => (slice_iter hu.dtu_smooth k t x).trans (hu.dtu_iter k hk _)) x

lemma hasDerivAt_time (hu : GoodU u B) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => u (s, x)) (dtu u (r, x)) r := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
  exact ((hu.smooth.differentiable (by simp)) (r, x)).hasFDerivAt.comp_hasDerivAt r h1

lemma ftc (hu : GoodU u B) (x : EuclideanSpace ℝ (Fin d)) (α β : ℝ) :
    u (β, x) - u (α, x) = ∫ r in α..β, dtu u (r, x) := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hu.hasDerivAt_time r x)
    ((hu.dtu_smooth.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)

lemma contDiff_D1 (hu : GoodU u B) :
    ContDiff ℝ ∞ (fun z => (fderiv ℝ u z).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
  (hu.smooth.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

lemma D1u_eq (hu : GoodU u B) : D1u u = fun z => (fderiv ℝ u z).comp
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
  funext z; exact slice_fderiv (hu.smooth.differentiable (by simp)) z.1 z.2

lemma D2u_eq (hu : GoodU u B) : D2u u = fun z => (fderiv ℝ (fun z => (fderiv ℝ u z).comp
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) z).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
  funext z
  unfold D2u
  have e : fderiv ℝ (fun x => u (z.1, x)) = fun x => (fun z => (fderiv ℝ u z).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) (z.1, x) := by
    funext x; exact slice_fderiv (hu.smooth.differentiable (by simp)) z.1 x
  rw [e]
  exact slice_fderiv (hu.contDiff_D1.differentiable (by simp)) z.1 z.2

lemma continuous_D1u (hu : GoodU u B) : Continuous (D1u u) := by
  rw [hu.D1u_eq]; exact hu.contDiff_D1.continuous

lemma continuous_D2u (hu : GoodU u B) : Continuous (D2u u) := by
  rw [hu.D2u_eq]
  exact ((hu.contDiff_D1.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const).continuous

lemma shift_eq (y : EuclideanSpace ℝ (Fin d)) :
    shiftf u y = fun z => u (z + ((0 : ℝ), y)) := by
  funext z
  have : z + ((0 : ℝ), y) = (z.1, z.2 + y) := by ext <;> simp
  simp only [shiftf, this]

lemma shift (hu : GoodU u B) (y : EuclideanSpace ℝ (Fin d)) : GoodU (shiftf u y) B where
  smooth := by rw [shift_eq]; exact hu.smooth.comp (contDiff_id.add contDiff_const)
  bd k hk z := by
    rw [shift_eq, iteratedFDeriv_comp_add_right]; exact hu.bd k hk _

lemma D1u_shift (y : EuclideanSpace ℝ (Fin d)) :
    D1u (shiftf u y) = fun z => D1u u (z.1, z.2 + y) := by
  funext z
  unfold D1u shiftf
  exact fderiv_comp_add_right (f := fun x => u (z.1, x)) y

lemma D2u_shift (y : EuclideanSpace ℝ (Fin d)) :
    D2u (shiftf u y) = fun z => D2u u (z.1, z.2 + y) := by
  funext z
  unfold D2u shiftf
  have e : fderiv ℝ (fun x => u (z.1, x + y)) =
      fun x => fderiv ℝ (fun x => u (z.1, x)) (x + y) := by
    funext x; exact fderiv_comp_add_right (f := fun x => u (z.1, x)) y
  simp only [e]
  exact fderiv_comp_add_right (f := fderiv ℝ (fun x => u (z.1, x))) y

lemma dtu_shift (y : EuclideanSpace ℝ (Fin d)) :
    dtu (shiftf u y) = fun z => dtu u (z.1, z.2 + y) := by
  funext z
  unfold dtu
  rw [shift_eq, fderiv_comp_add_right]
  have : z + ((0 : ℝ), y) = (z.1, z.2 + y) := by ext <;> simp
  rw [this]

end GoodU

end LevyKS

end KS_U

section KS_Ident

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

open EthierKurtz

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The generator applied to the frozen time slice `u(α, ·)`. -/
noncomputable def GenU
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (q : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Gen a b ν (fun x => u (α, x)) q

/-- The generator bound. -/
noncomputable def Kg (d : ℕ) (M B : ℝ) : ℝ := ((d : ℝ) ^ 2 / 2) * M * B + B * M + 8 * B * M

lemma integral_exp_neg (lam α β : ℝ) :
    ∫ r in α..β, lam * Real.exp (-(lam * r)) = Real.exp (-(lam * α)) - Real.exp (-(lam * β)) := by
  have hd : deriv (fun r : ℝ => -Real.exp (-(lam * r))) = fun r => lam * Real.exp (-(lam * r)) := by
    funext r
    rw [deriv.fun_neg, _root_.deriv_exp (by fun_prop)]
    simp; ring
  rw [intervalIntegral.integral_deriv_eq_sub' (fun r : ℝ => -Real.exp (-(lam * r))) hd
    (fun x _ => by fun_prop) (by fun_prop)]
  ring

lemma intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C)
    (α β : ℝ) : IntervalIntegrable f volume α β := by
  refine ⟨?_, ?_⟩ <;>
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

lemma integrable_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

lemma intervalIntegrable_of_bound_pos {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ r, 0 < r → |f r| ≤ C) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    IntervalIntegrable f volume α β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ]
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs]; exact h r (lt_of_le_of_lt hα hr.1)

section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}

lemma GenU_eq (hu : GoodU u B) (α : ℝ) (q : ℝ≥0 × EuclideanSpace ℝ (Fin d)) :
    GenU a b ν u α q = Lop (a q) (b q) (D1u u (α, q.2)) (D2u u (α, q.2)) +
      jumpOp (ν q) (fun x => u (α, x)) q.2 :=
  Gen_eq a b ν ((hu.slice_smooth α).of_le (by exact_mod_cast ENat.LEInfty.out)) q

lemma abs_GenU_le (hc : CoefHyp a b ν M) (hu : GoodU u B) (α : ℝ)
    (q : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : |GenU a b ν u α q| ≤ Kg d M B :=
  abs_Gen_le hc ((hu.slice_smooth α).of_le (by exact_mod_cast ENat.LEInfty.out)) (hu.slice_bd α) q

lemma Kg_nonneg (hc : CoefHyp a b ν M) (hu : GoodU u B) : 0 ≤ Kg d M B := by
  have := hc.M_nonneg; have := hu.B_nonneg; unfold Kg; positivity

lemma measurable_GenU (hc : CoefHyp a b ν M) (hu : GoodU u B) :
    Measurable (fun p : ℝ × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) => GenU a b ν u p.1 p.2) := by
  have e : (fun p : ℝ × (ℝ≥0 × EuclideanSpace ℝ (Fin d)) => GenU a b ν u p.1 p.2) =
      fun p => Lop (a p.2) (b p.2) (D1u u (p.1, p.2.2)) (D2u u (p.1, p.2.2)) +
        jumpOp (ν p.2) (fun x => u (p.1, x)) p.2.2 := funext fun p => GenU_eq hu p.1 p.2
  rw [e]
  refine Measurable.add ?_ ?_
  · exact measurable_Lop (hc.ha.comp measurable_snd) (hc.hb.comp measurable_snd)
      (hu.continuous_D1u.measurable.comp (measurable_fst.prodMk measurable_snd.snd))
      (hu.continuous_D2u.measurable.comp (measurable_fst.prodMk measurable_snd.snd))
  · unfold jumpOp
    refine measurable_jump hc.hν measurable_snd
      (G := fun p y => u (p.1, p.2.2 + y) - u (p.1, p.2.2) - D1u u (p.1, p.2.2) y / (1 + ‖y‖ ^ 2))
      ?_ (fun p y => jump_integrand_le ((hu.slice_smooth p.1).of_le
        (by exact_mod_cast ENat.LEInfty.out)) (hu.slice_bd p.1) p.2.2 y)
    have hc1 : Continuous (fun q : (ℝ × (ℝ≥0 × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) =>
        D1u u (q.1.1, q.1.2.2) q.2) :=
      (hu.continuous_D1u.comp (by fun_prop)).clm_apply continuous_snd
    refine Continuous.measurable ?_
    refine ((hu.smooth.continuous.comp (by fun_prop)).sub
      (hu.smooth.continuous.comp (by fun_prop))).sub ?_
    exact hc1.div (by fun_prop) (fun q => by positivity)

lemma measurable_GenU' (hc : CoefHyp a b ν M) (hu : GoodU u B) {P : Type*} [MeasurableSpace P]
    {α' : P → ℝ} {ζ : P → ℝ≥0 × EuclideanSpace ℝ (Fin d)} (hα : Measurable α')
    (hζ : Measurable ζ) : Measurable (fun p => GenU a b ν u (α' p) (ζ p)) := by
  have h := (measurable_GenU hc hu).comp (hα.prodMk hζ)
  exact h

lemma continuous_GenU (hc : CoefHyp a b ν M) (hu : GoodU u B)
    (q : ℝ≥0 × EuclideanSpace ℝ (Fin d)) : Continuous (fun α => GenU a b ν u α q) := by
  have e : (fun α => GenU a b ν u α q) = fun α => Lop (a q) (b q) (D1u u (α, q.2)) (D2u u (α, q.2)) +
      jumpOp (ν q) (fun x => u (α, x)) q.2 := funext fun α => GenU_eq hu α q
  rw [e]
  refine (continuous_Lop continuous_const continuous_const
    (hu.continuous_D1u.comp (continuous_id.prodMk continuous_const))
    (hu.continuous_D2u.comp (continuous_id.prodMk continuous_const))).add ?_
  unfold jumpOp
  refine continuous_of_dominated (bound := fun y => 8 * B * wt y) (fun α => ?_)
    (fun α => Eventually.of_forall fun y => ?_) ((hc.hν.fin q).const_mul _)
    (Eventually.of_forall fun y => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine ((hu.smooth.continuous.comp (by fun_prop)).sub continuous_const).sub ?_
    exact (continuous_const.clm_apply continuous_id).div (by fun_prop) (fun y => by positivity)
  · rw [Real.norm_eq_abs]
    exact jump_integrand_le ((hu.slice_smooth α).of_le (by exact_mod_cast ENat.LEInfty.out))
      (hu.slice_bd α) q.2 y
  · show Continuous (fun α => u (α, q.2 + y) - u (α, q.2) - D1u u (α, q.2) y / (1 + ‖y‖ ^ 2))
    refine ((hu.smooth.continuous.comp (by fun_prop)).sub
      (hu.smooth.continuous.comp (by fun_prop))).sub ?_
    exact ((hu.continuous_D1u.comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const).div_const _

/-- Lipschitz continuity in time of the marginal expectations of a smooth test function. -/
lemma mp_lip (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    {s t : ℝ≥0} (hst : s ≤ t) :
    |∫ w, f (X t w) ∂P - ∫ w, f (X s w) ∂P| ≤ Kg d M B * ((t : ℝ) - s) := by
  have h0 := mp_bounded hc hX hf hB hst
  have hXm := hX.1
  have hft : Integrable (fun w => f (X t w)) P :=
    integrable_of_bound (hf.continuous.measurable.comp (measurable_eval' hXm t)) (fun w => (hB _).1)
  have hfs : Integrable (fun w => f (X s w)) P :=
    integrable_of_bound (hf.continuous.measurable.comp (measurable_eval' hXm s)) (fun w => (hB _).1)
  have hGb : ∀ z, |Gen a b ν f z| ≤ Kg d M B :=
    abs_Gen_le hc (hf.of_le (by exact_mod_cast ENat.LEInfty.out)) hB
  have hPI : Integrable (PI (Gen a b ν f) X s t) P :=
    integrable_of_bound (measurable_PI hXm (measurable_Gen hc hf hB) s t)
      (fun w => abs_PI_le _ X hGb hst w)
  have h1 : ∫ w, (f (X t w) - f (X s w)) ∂P - ∫ w, PI (Gen a b ν f) X s t w ∂P = 0 := by
    have hd : Integrable (fun w => f (X t w) - f (X s w)) P := hft.sub hfs
    rw [← integral_sub hd hPI]; exact h0
  rw [integral_sub hft hfs, sub_eq_zero] at h1
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := Kg d M B * ((t : ℝ) - s))
    (Eventually.of_forall fun w => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]; exact abs_PI_le _ X hGb hst w

end

/-- The integrand of one step of the partition argument (path evaluated at the right end). -/
noncomputable def Phi
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (lam α β r : ℝ) (w : Ω) : ℝ :=
  Real.exp (-(lam * β)) * dtu u (r, X β.toNNReal w) - lam * Real.exp (-(lam * r)) *
    u (α, X β.toNNReal w) + Real.exp (-(lam * α)) * GenU a b ν u α (r.toNNReal, X r.toNNReal w)

/-- The corrected integrand (path evaluated at the running time). -/
noncomputable def Phi'
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (lam α β r : ℝ) (w : Ω) : ℝ :=
  Real.exp (-(lam * β)) * dtu u (r, X r.toNNReal w) - lam * Real.exp (-(lam * r)) *
    u (α, X r.toNNReal w) + Real.exp (-(lam * α)) * GenU a b ν u α (r.toNNReal, X r.toNNReal w)

lemma abs_shape {lam α β r A C D B K : ℝ} (hlam : 0 ≤ lam) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hr : 0 ≤ r) (hA : |A| ≤ B) (hC : |C| ≤ B) (hD : |D| ≤ K) :
    |Real.exp (-(lam * β)) * A - lam * Real.exp (-(lam * r)) * C + Real.exp (-(lam * α)) * D| ≤
      B + lam * B + K := by
  have he : ∀ s, 0 ≤ s → 0 ≤ Real.exp (-(lam * s)) ∧ Real.exp (-(lam * s)) ≤ 1 := fun s hs =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
  have t1 : |Real.exp (-(lam * β)) * A| ≤ B := by
    rw [abs_mul, abs_of_nonneg (he β hβ).1]; nlinarith [(he β hβ).2, (he β hβ).1, abs_nonneg A]
  have t2 : |lam * Real.exp (-(lam * r)) * C| ≤ lam * B := by
    rw [abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_nonneg (he r hr).1]
    have h1 : Real.exp (-(lam * r)) * |C| ≤ B := by
      nlinarith [abs_nonneg C, (he r hr).1, (he r hr).2]
    have := mul_le_mul_of_nonneg_left h1 hlam
    linarith
  have t3 : |Real.exp (-(lam * α)) * D| ≤ K := by
    rw [abs_mul, abs_of_nonneg (he α hα).1]; nlinarith [(he α hα).2, (he α hα).1, abs_nonneg D]
  calc _ ≤ |Real.exp (-(lam * β)) * A - lam * Real.exp (-(lam * r)) * C| +
        |Real.exp (-(lam * α)) * D| := abs_add_le _ _
    _ ≤ (B + lam * B) + K := add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3

section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}

lemma measurable_Phi (hc : CoefHyp a b ν M) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hu : GoodU u B) (lam : ℝ)
    {α β : ℝ × Ω → ℝ} (hα : Measurable α) (hβ : Measurable β) :
    Measurable (fun p : ℝ × Ω => Phi a b ν X u lam (α p) (β p) p.1 p.2) := by
  have hXβ := measurable_comp_path hXm hβ
  have hXr := measurable_comp_path hXm (measurable_fst (α := ℝ) (β := Ω))
  have hr' : Measurable (fun p : ℝ × Ω => p.1.toNNReal) :=
    measurable_real_toNNReal.comp measurable_fst
  unfold Phi
  refine ((Measurable.mul ?_ ?_).sub (Measurable.mul ?_ ?_)).add (Measurable.mul ?_ ?_)
  · exact Real.measurable_exp.comp ((measurable_const.mul hβ).neg)
  · exact hu.dtu_smooth.continuous.measurable.comp (measurable_fst.prodMk hXβ)
  · exact measurable_const.mul (Real.measurable_exp.comp ((measurable_const.mul measurable_fst).neg))
  · exact hu.smooth.continuous.measurable.comp (hα.prodMk hXβ)
  · exact Real.measurable_exp.comp ((measurable_const.mul hα).neg)
  · exact measurable_GenU' hc hu hα (hr'.prodMk hXr)

lemma measurable_Phi' (hc : CoefHyp a b ν M) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (hu : GoodU u B) (lam : ℝ)
    {α β : ℝ × Ω → ℝ} (hα : Measurable α) (hβ : Measurable β) :
    Measurable (fun p : ℝ × Ω => Phi' a b ν X u lam (α p) (β p) p.1 p.2) := by
  have hXr := measurable_comp_path hXm (measurable_fst (α := ℝ) (β := Ω))
  have hr' : Measurable (fun p : ℝ × Ω => p.1.toNNReal) :=
    measurable_real_toNNReal.comp measurable_fst
  unfold Phi'
  refine ((Measurable.mul ?_ ?_).sub (Measurable.mul ?_ ?_)).add (Measurable.mul ?_ ?_)
  · exact Real.measurable_exp.comp ((measurable_const.mul hβ).neg)
  · exact hu.dtu_smooth.continuous.measurable.comp (measurable_fst.prodMk hXr)
  · exact measurable_const.mul (Real.measurable_exp.comp ((measurable_const.mul measurable_fst).neg))
  · exact hu.smooth.continuous.measurable.comp (hα.prodMk hXr)
  · exact Real.measurable_exp.comp ((measurable_const.mul hα).neg)
  · exact measurable_GenU' hc hu hα (hr'.prodMk hXr)

lemma abs_Phi_le (hc : CoefHyp a b ν M) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hu : GoodU u B) {lam : ℝ} (hlam : 0 ≤ lam) {α β r : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hr : 0 ≤ r) (w : Ω) :
    |Phi a b ν X u lam α β r w| ≤ B + lam * B + Kg d M B :=
  abs_shape hlam hα hβ hr (hu.dtu_abs_le _) (hu.abs_le _) (abs_GenU_le hc hu _ _)

lemma abs_Phi'_le (hc : CoefHyp a b ν M) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hu : GoodU u B) {lam : ℝ} (hlam : 0 ≤ lam) {α β r : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hr : 0 ≤ r) (w : Ω) :
    |Phi' a b ν X u lam α β r w| ≤ B + lam * B + Kg d M B :=
  abs_shape hlam hα hβ hr (hu.dtu_abs_le _) (hu.abs_le _) (abs_GenU_le hc hu _ _)

lemma continuous_Phi'_ab (hc : CoefHyp a b ν M) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hu : GoodU u B) (lam r : ℝ) (w : Ω) :
    Continuous (fun q : ℝ × ℝ => Phi' a b ν X u lam q.1 q.2 r w) := by
  unfold Phi'
  refine ((Continuous.mul (by fun_prop) continuous_const).sub
    (Continuous.mul continuous_const (hu.smooth.continuous.comp
      (continuous_fst.prodMk continuous_const)))).add
    (Continuous.mul (by fun_prop) ((continuous_GenU hc hu _).comp continuous_fst))

/-- Pointwise step identity in the time variable. -/
lemma time_step (hu : GoodU u B) (lam : ℝ) {α β : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(lam * β)) * u (β, x) - Real.exp (-(lam * α)) * u (α, x) =
      ∫ r in α..β, (Real.exp (-(lam * β)) * dtu u (r, x) -
        lam * Real.exp (-(lam * r)) * u (α, x)) := by
  have hgi : IntervalIntegrable (fun r => dtu u (r, x)) volume α β :=
    (hu.dtu_smooth.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hei : IntervalIntegrable (fun r => lam * Real.exp (-(lam * r))) volume α β := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_sub (hgi.const_mul _) (hei.mul_const _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_exp_neg, ← hu.ftc x α β]
  ring

/-- One step of the partition argument. -/
lemma step_identity (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    (hu : GoodU u B) (lam : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    ∫ w, Real.exp (-(lam * β)) * u (β, X β.toNNReal w) ∂P -
      ∫ w, Real.exp (-(lam * α)) * u (α, X α.toNNReal w) ∂P =
    ∫ w, (∫ r in α..β, Phi a b ν X u lam α β r w) ∂P := by
  have hβ : 0 ≤ β := hα.trans hαβ
  have hXm := hX.1
  have hXβ := measurable_eval' hXm β.toNNReal
  have hXα := measurable_eval' hXm α.toNNReal
  have humeas : ∀ t, Measurable (fun x => u (t, x)) := fun t =>
    (hu.slice_smooth t).continuous.measurable
  have hint : ∀ (t : ℝ) (c : ℝ) {Y : Ω → EuclideanSpace ℝ (Fin d)}, Measurable Y →
      Integrable (fun w => c * u (t, Y w)) P := by
    intro t c Y hY
    exact (integrable_of_bound ((humeas t).comp hY) (fun w => hu.abs_le _)).const_mul c
  have hmp := mp_bounded hc hX (hu.slice_smooth α) (hu.slice_bd α) (s := α.toNNReal)
    (t := β.toNNReal) (Real.toNNReal_le_toNNReal hαβ)
  have hPI : ∀ w, PI (Gen a b ν (fun x => u (α, x))) X α.toNNReal β.toNNReal w =
      ∫ r in α..β, GenU a b ν u α (r.toNNReal, X r.toNNReal w) := by
    intro w
    unfold PI
    rw [Real.coe_toNNReal _ hα, Real.coe_toNNReal _ hβ]
    rfl
  have hLm : Measurable (fun p : ℝ × Ω => GenU a b ν u α (p.1.toNNReal, X p.1.toNNReal p.2)) :=
    measurable_GenU' hc hu measurable_const
      ((measurable_real_toNNReal.comp measurable_fst).prodMk
        (measurable_comp_path hXm measurable_fst))
  have hLb : ∀ p : ℝ × Ω, |GenU a b ν u α (p.1.toNNReal, X p.1.toNNReal p.2)| ≤ Kg d M B :=
    fun p => abs_GenU_le hc hu _ _
  have hPIm : Measurable (fun w => ∫ r in α..β, GenU a b ν u α (r.toNNReal, X r.toNNReal w)) := by
    have hsm := hLm.stronglyMeasurable
    simp only [intervalIntegral]
    exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc α β))).measurable).sub
      ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc β α))).measurable)
  have hPIb : ∀ w, |∫ r in α..β, GenU a b ν u α (r.toNNReal, X r.toNNReal w)| ≤
      Kg d M B * |β - α| := by
    intro w
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => by
      rw [Real.norm_eq_abs]; exact hLb (r, w))
  have hmp' : ∫ w, (u (α, X β.toNNReal w) - u (α, X α.toNNReal w)) ∂P =
      ∫ w, (∫ r in α..β, GenU a b ν u α (r.toNNReal, X r.toNNReal w)) ∂P := by
    have hI1 : Integrable (fun w => u (α, X β.toNNReal w) - u (α, X α.toNNReal w)) P := by
      exact (integrable_of_bound ((humeas α).comp hXβ) (fun w => hu.abs_le _)).sub
        (integrable_of_bound ((humeas α).comp hXα) (fun w => hu.abs_le _))
    have hI2 := integrable_of_bound (μ := P) hPIm hPIb
    rw [← sub_eq_zero, ← integral_sub hI1 hI2]
    simpa [hPI] using hmp
  have htime : ∀ w, Real.exp (-(lam * β)) * u (β, X β.toNNReal w) -
      Real.exp (-(lam * α)) * u (α, X β.toNNReal w) =
      ∫ r in α..β, (Real.exp (-(lam * β)) * dtu u (r, X β.toNNReal w) -
        lam * Real.exp (-(lam * r)) * u (α, X β.toNNReal w)) :=
    fun w => time_step hu lam _
  have hsplit : ∀ w, (∫ r in α..β, Phi a b ν X u lam α β r w) =
      (∫ r in α..β, (Real.exp (-(lam * β)) * dtu u (r, X β.toNNReal w) -
        lam * Real.exp (-(lam * r)) * u (α, X β.toNNReal w))) +
      Real.exp (-(lam * α)) * ∫ r in α..β, GenU a b ν u α (r.toNNReal, X r.toNNReal w) := by
    intro w
    rw [← intervalIntegral.integral_const_mul]
    unfold Phi
    refine intervalIntegral.integral_add ?_ ?_
    · exact (((hu.dtu_smooth.continuous.comp (continuous_id.prodMk continuous_const)
        ).intervalIntegrable α β).const_mul _).sub
        ((Continuous.intervalIntegrable (by fun_prop) α β).mul_const _)
    · exact (intervalIntegrable_of_bound (hLm.comp (measurable_id.prodMk measurable_const))
        (fun r => hLb (r, w)) α β).const_mul _
  have hIβ := hint β (Real.exp (-(lam * β))) hXβ
  have hIαβ := hint α (Real.exp (-(lam * α))) hXβ
  have hI2 := integrable_of_bound (μ := P) hPIm hPIb
  have htm : Integrable (fun w => Real.exp (-(lam * β)) * u (β, X β.toNNReal w) -
      Real.exp (-(lam * α)) * u (α, X β.toNNReal w)) P := hIβ.sub hIαβ
  have hu1 : Integrable (fun w => u (α, X β.toNNReal w)) P :=
    integrable_of_bound ((humeas α).comp hXβ) (fun w => hu.abs_le _)
  have hu2 : Integrable (fun w => u (α, X α.toNNReal w)) P :=
    integrable_of_bound ((humeas α).comp hXα) (fun w => hu.abs_le _)
  calc ∫ w, Real.exp (-(lam * β)) * u (β, X β.toNNReal w) ∂P -
        ∫ w, Real.exp (-(lam * α)) * u (α, X α.toNNReal w) ∂P
      = ∫ w, (Real.exp (-(lam * β)) * u (β, X β.toNNReal w) -
          Real.exp (-(lam * α)) * u (α, X β.toNNReal w)) ∂P +
        Real.exp (-(lam * α)) * ∫ w, (u (α, X β.toNNReal w) - u (α, X α.toNNReal w)) ∂P := by
        rw [integral_sub hIβ hIαβ, integral_sub hu1 hu2]
        simp only [integral_const_mul]
        ring
    _ = ∫ w, (∫ r in α..β, Phi a b ν X u lam α β r w) ∂P := by
        rw [hmp', ← integral_const_mul, ← integral_add htm (hI2.const_mul _)]
        congr 1; funext w
        rw [hsplit w, htime w]

end

end LevyKS

end KS_Ident

section KS_Ident2

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

open EthierKurtz

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Grid point to the left of `r` (for `r` in `(kτ, (k+1)τ]` it is `kτ`). -/
noncomputable def kap (τ r : ℝ) : ℝ := τ * (((⌈r / τ⌉ : ℤ) : ℝ) - 1)

lemma kap_eq {τ : ℝ} (hτ : 0 < τ) (k : ℕ) {r : ℝ} (hr : r ∈ Set.Ioc ((k : ℝ) * τ) ((k + 1) * τ)) :
    kap τ r = k * τ := by
  unfold kap
  have hc : ⌈r / τ⌉ = (k : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · rw [lt_div_iff₀ hτ]; linarith [hr.1]
    · rw [div_le_iff₀ hτ]; linarith [hr.2]
  rw [hc]; push_cast; ring

lemma kap_bounds {τ : ℝ} (hτ : 0 < τ) (r : ℝ) : r - τ ≤ kap τ r ∧ kap τ r < r := by
  unfold kap
  have h1 := Int.le_ceil (r / τ)
  have h2 := Int.ceil_lt_add_one (r / τ)
  constructor
  · have : r / τ - 1 ≤ ((⌈r / τ⌉ : ℤ) : ℝ) - 1 := by linarith
    have := mul_le_mul_of_nonneg_left this hτ.le
    rwa [mul_sub, mul_div_cancel₀ _ hτ.ne', mul_one] at this
  · have : ((⌈r / τ⌉ : ℤ) : ℝ) - 1 < r / τ := by linarith
    have := mul_lt_mul_of_pos_left this hτ
    rwa [mul_div_cancel₀ _ hτ.ne'] at this

lemma kap_nonneg {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 < r) : 0 ≤ kap τ r := by
  unfold kap
  have : (1 : ℤ) ≤ ⌈r / τ⌉ := Int.one_le_ceil_iff.mpr (div_pos hr hτ)
  have : (1 : ℝ) ≤ ((⌈r / τ⌉ : ℤ) : ℝ) := by exact_mod_cast this
  nlinarith

lemma measurable_kap (τ : ℝ) : Measurable (kap τ) := by
  unfold kap
  exact measurable_const.mul ((measurable_from_top.comp
    (Int.measurable_ceil.comp (measurable_id.div_const τ))).sub measurable_const)

/-- Fubini for bounded integrands on `(0, T] × Ω`. -/
lemma swap_Ioc {G : ℝ × Ω → ℝ} (hG : Measurable G) {T K : ℝ} (hT : 0 ≤ T)
    (hK : ∀ r w, 0 < r → r ≤ T → |G (r, w)| ≤ K) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∫ w, (∫ r in (0 : ℝ)..T, G (r, w)) ∂P = ∫ r in (0 : ℝ)..T, ∫ w, G (r, w) ∂P := by
  set G' : ℝ × Ω → ℝ := (Prod.fst ⁻¹' Set.Ioc 0 T).indicator G with hG'
  have hin : ∀ r w, r ∈ Set.Ioc (0 : ℝ) T → G' (r, w) = G (r, w) := by
    intro r w hr
    simp only [hG']
    rw [Set.indicator_of_mem (by exact hr)]
  have e1 : ∀ w, ∫ r in (0 : ℝ)..T, G (r, w) = ∫ r in (0 : ℝ)..T, G' (r, w) := fun w =>
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => by
      rw [Set.uIoc_of_le hT] at hr; exact (hin r w hr).symm)
  have e2 : ∫ r in (0 : ℝ)..T, ∫ w, G (r, w) ∂P = ∫ r in (0 : ℝ)..T, ∫ w, G' (r, w) ∂P :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => by
      rw [Set.uIoc_of_le hT] at hr
      exact integral_congr_ae (Eventually.of_forall fun w => (hin r w hr).symm))
  simp_rw [e1]
  rw [e2]
  simp only [intervalIntegral.integral_of_le hT]
  have hG'm : Measurable G' := hG.indicator (measurable_fst measurableSet_Ioc)
  have hbd : ∀ p, |G' p| ≤ max K 0 := by
    intro p
    by_cases hp : p ∈ Prod.fst ⁻¹' Set.Ioc (0 : ℝ) T
    · simp only [hG']
      rw [Set.indicator_of_mem hp]
      exact (hK p.1 p.2 hp.1 hp.2).trans (le_max_left _ _)
    · simp only [hG']
      rw [Set.indicator_of_notMem hp, abs_zero]; exact le_max_right _ _
  have hint : Integrable (Function.uncurry fun (w : Ω) (r : ℝ) => G' (r, w))
      (P.prod (volume.restrict (Set.Ioc (0 : ℝ) T))) := by
    have hm : Measurable (Function.uncurry fun (w : Ω) (r : ℝ) => G' (r, w)) :=
      hG'm.comp (measurable_snd.prodMk measurable_fst)
    exact Integrable.of_bound hm.aestronglyMeasurable (max K 0)
      (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hbd _)
  exact integral_integral_swap hint

section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}

lemma lip_real (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |∫ w, f (X t.toNNReal w) ∂P - ∫ w, f (X s.toNNReal w) ∂P| ≤ Kg d M B * (t - s) := by
  have h := mp_lip hc hX hf hB (Real.toNNReal_le_toNNReal hst)
  rwa [Real.coe_toNNReal _ (hs.trans hst), Real.coe_toNNReal _ hs] at h

/-- The time-dependent martingale identity on `[0, T]`, without any path regularity. -/
theorem time_identity (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    (hu : GoodU u B) {lam : ℝ} (hlam : 0 ≤ lam) {T : ℝ} (hT : 0 ≤ T) :
    ∫ w, Real.exp (-(lam * T)) * u (T, X T.toNNReal w) ∂P -
      ∫ w, Real.exp (-(lam * 0)) * u (0, X (0 : ℝ).toNNReal w) ∂P =
    ∫ w, (∫ r in (0 : ℝ)..T, Phi' a b ν X u lam r r r w) ∂P := by
  rcases hT.eq_or_lt with hT0 | hTpos
  · subst hT0; simp
  have hXm := hX.1
  have hB0 := hu.B_nonneg
  have hKg := Kg_nonneg hc hu
  set F : ℝ → ℝ := fun t => ∫ w, Real.exp (-(lam * t)) * u (t, X t.toNNReal w) ∂P with hF
  set K := B + lam * B + Kg d M B with hK
  set τ : ℕ → ℝ := fun N => T / ((N : ℝ) + 1) with hτdef
  have hτ : ∀ N, 0 < τ N := fun N => div_pos hTpos (by positivity)
  set Ψ : ℕ → ℝ → Ω → ℝ := fun N r w =>
    Phi a b ν X u lam (kap (τ N) r) (kap (τ N) r + τ N) r w with hΨ
  set Ψ' : ℕ → ℝ → Ω → ℝ := fun N r w =>
    Phi' a b ν X u lam (kap (τ N) r) (kap (τ N) r + τ N) r w with hΨ'
  have hΨm : ∀ N, Measurable (fun p : ℝ × Ω => Ψ N p.1 p.2) := fun N =>
    measurable_Phi hc hXm hu lam ((measurable_kap _).comp measurable_fst)
      (((measurable_kap _).comp measurable_fst).add measurable_const)
  have hΨ'm : ∀ N, Measurable (fun p : ℝ × Ω => Ψ' N p.1 p.2) := fun N =>
    measurable_Phi' hc hXm hu lam ((measurable_kap _).comp measurable_fst)
      (((measurable_kap _).comp measurable_fst).add measurable_const)
  have hΨb : ∀ N r w, 0 < r → |Ψ N r w| ≤ K := by
    intro N r w hr
    exact abs_Phi_le hc X hu hlam (kap_nonneg (hτ N) hr)
      (add_nonneg (kap_nonneg (hτ N) hr) (hτ N).le) hr.le w
  have hΨ'b : ∀ N r w, 0 < r → |Ψ' N r w| ≤ K := by
    intro N r w hr
    exact abs_Phi'_le hc X hu hlam (kap_nonneg (hτ N) hr)
      (add_nonneg (kap_nonneg (hτ N) hr) (hτ N).le) hr.le w
  have hPIm : ∀ {φ : ℝ × Ω → ℝ}, Measurable φ →
      Measurable (fun w => ∫ r in (0 : ℝ)..T, φ (r, w)) := by
    intro φ hφ
    have hsm : StronglyMeasurable (Function.uncurry fun r w => φ (r, w)) := hφ.stronglyMeasurable
    simp only [intervalIntegral]
    exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc 0 T))).measurable).sub
      ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc T 0))).measurable)
  have hPIb : ∀ {φ : ℝ × Ω → ℝ} {C : ℝ}, (∀ r w, 0 < r → |φ (r, w)| ≤ C) →
      ∀ w, |∫ r in (0 : ℝ)..T, φ (r, w)| ≤ C * |T - 0| := by
    intro φ C hφ w
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => ?_)
    rw [Set.uIoc_of_le hT] at hr
    rw [Real.norm_eq_abs]; exact hφ r w hr.1
  -- for every `N` the left side equals the Riemann-type expression
  have hN : ∀ N : ℕ, F T - F 0 = ∫ w, (∫ r in (0 : ℝ)..T, Ψ N r w) ∂P := by
    intro N
    have hTN : ((N : ℝ) + 1) * τ N = T := by
      simp only [hτdef]; field_simp
    have htel : F T - F 0 = ∑ k ∈ Finset.range (N + 1),
        (F (((k : ℝ) + 1) * τ N) - F ((k : ℝ) * τ N)) := by
      have := Finset.sum_range_sub (fun k : ℕ => F ((k : ℝ) * τ N)) (N + 1)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at this
      rw [this, hTN]
    have hstep : ∀ k : ℕ, F (((k : ℝ) + 1) * τ N) - F ((k : ℝ) * τ N) =
        ∫ w, (∫ r in ((k : ℝ) * τ N)..(((k : ℝ) + 1) * τ N), Ψ N r w) ∂P := by
      intro k
      have hk0 : 0 ≤ (k : ℝ) * τ N := mul_nonneg k.cast_nonneg (hτ N).le
      have hkk : (k : ℝ) * τ N ≤ ((k : ℝ) + 1) * τ N := by nlinarith [hτ N]
      rw [hF]
      simp only
      rw [step_identity hc hX hu lam hk0 hkk]
      congr 1; funext w
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
      rw [Set.uIoc_of_le hkk] at hr
      simp only [hΨ, kap_eq (hτ N) k hr]
      congr 1; ring
    have hint : ∀ k : ℕ, Integrable (fun w => ∫ r in ((k : ℝ) * τ N)..(((k : ℝ) + 1) * τ N),
        Ψ N r w) P := by
      intro k
      have hk0 : 0 ≤ (k : ℝ) * τ N := mul_nonneg k.cast_nonneg (hτ N).le
      have hkk : (k : ℝ) * τ N ≤ ((k : ℝ) + 1) * τ N := by nlinarith [hτ N]
      have hsm := (hΨm N).stronglyMeasurable
      refine Integrable.of_bound ?_ (K * |((k : ℝ) + 1) * τ N - (k : ℝ) * τ N|)
        (Eventually.of_forall fun w => ?_)
      · simp only [intervalIntegral]
        exact (((hsm.integral_prod_left
          (μ := volume.restrict (Set.Ioc ((k : ℝ) * τ N) (((k : ℝ) + 1) * τ N)))).measurable).sub
          ((hsm.integral_prod_left
          (μ := volume.restrict (Set.Ioc (((k : ℝ) + 1) * τ N) ((k : ℝ) * τ N)))).measurable)
          ).aestronglyMeasurable
      · refine intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => ?_)
        rw [Set.uIoc_of_le hkk] at hr
        rw [Real.norm_eq_abs]
        exact hΨb N r w (lt_of_le_of_lt hk0 hr.1)
    rw [htel, Finset.sum_congr rfl (fun k _ => hstep k), ← integral_finsetSum _ (fun k _ => hint k)]
    congr 1; funext w
    have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun r => Ψ N r w) (a := fun k : ℕ => (k : ℝ) * τ N) (n := N + 1) (fun k _ => by
        exact intervalIntegrable_of_bound_pos ((hΨm N).comp (measurable_id.prodMk measurable_const))
          (fun r hr => hΨb N r w hr) (mul_nonneg k.cast_nonneg (hτ N).le)
          (by push_cast; nlinarith [hτ N]))
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at this
    rw [hTN] at this
    rw [← this]
  -- the error between the two Riemann-type expressions
  have herr : ∀ N, |∫ w, (∫ r in (0 : ℝ)..T, Ψ N r w) ∂P -
      ∫ w, (∫ r in (0 : ℝ)..T, Ψ' N r w) ∂P| ≤ (Kg d M B + lam * Kg d M B) * τ N * T := by
    intro N
    have hi1 : Integrable (fun w => ∫ r in (0 : ℝ)..T, Ψ N r w) P :=
      integrable_of_bound (hPIm (hΨm N)) (hPIb (φ := fun p => Ψ N p.1 p.2) (hΨb N))
    have hi2 : Integrable (fun w => ∫ r in (0 : ℝ)..T, Ψ' N r w) P :=
      integrable_of_bound (hPIm (hΨ'm N)) (hPIb (φ := fun p => Ψ' N p.1 p.2) (hΨ'b N))
    rw [← integral_sub hi1 hi2]
    have e1 : ∀ w, (∫ r in (0 : ℝ)..T, Ψ N r w) - (∫ r in (0 : ℝ)..T, Ψ' N r w) =
        ∫ r in (0 : ℝ)..T, (Ψ N r w - Ψ' N r w) := fun w =>
      (intervalIntegral.integral_sub
        (intervalIntegrable_of_bound_pos ((hΨm N).comp (measurable_id.prodMk measurable_const))
          (fun r hr => hΨb N r w hr) le_rfl hT)
        (intervalIntegrable_of_bound_pos ((hΨ'm N).comp (measurable_id.prodMk measurable_const))
          (fun r hr => hΨ'b N r w hr) le_rfl hT)).symm
    simp_rw [e1]
    rw [swap_Ioc (G := fun p => Ψ N p.1 p.2 - Ψ' N p.1 p.2) ((hΨm N).sub (hΨ'm N)) hT
      (K := K + K) (fun r w hr _ => (abs_sub _ _).trans (add_le_add (hΨb N r w hr) (hΨ'b N r w hr)))
      P]
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => ?_)).trans
      (le_of_eq (by rw [sub_zero, abs_of_nonneg hT]))
    rw [Set.uIoc_of_le hT] at hr
    have hr0 : 0 < r := hr.1
    set α := kap (τ N) r with hα
    have hα0 : 0 ≤ α := kap_nonneg (hτ N) hr0
    have hkb := kap_bounds (hτ N) r
    set β := α + τ N with hβ
    have hrβ : r ≤ β := by linarith [hkb.1]
    have hβr : β - r ≤ τ N := by linarith [hkb.2]
    have hpt : ∀ w, Ψ N r w - Ψ' N r w =
        Real.exp (-(lam * β)) * (dtu u (r, X β.toNNReal w) - dtu u (r, X r.toNNReal w)) -
        lam * Real.exp (-(lam * r)) * (u (α, X β.toNNReal w) - u (α, X r.toNNReal w)) := by
      intro w
      simp only [hΨ, hΨ', Phi, Phi']
      ring
    have hXβ := measurable_eval' hXm β.toNNReal
    have hXr := measurable_eval' hXm r.toNNReal
    have hm1 : Measurable (fun x => dtu u (r, x)) := (hu.dtu_slice_smooth r).continuous.measurable
    have hm2 : Measurable (fun x => u (α, x)) := (hu.slice_smooth α).continuous.measurable
    have i1 : Integrable (fun w => dtu u (r, X β.toNNReal w)) P :=
      integrable_of_bound (hm1.comp hXβ) (fun w => hu.dtu_abs_le _)
    have i2 : Integrable (fun w => dtu u (r, X r.toNNReal w)) P :=
      integrable_of_bound (hm1.comp hXr) (fun w => hu.dtu_abs_le _)
    have i3 : Integrable (fun w => u (α, X β.toNNReal w)) P :=
      integrable_of_bound (hm2.comp hXβ) (fun w => hu.abs_le _)
    have i4 : Integrable (fun w => u (α, X r.toNNReal w)) P :=
      integrable_of_bound (hm2.comp hXr) (fun w => hu.abs_le _)
    have hval : ∫ w, (Ψ N r w - Ψ' N r w) ∂P =
        Real.exp (-(lam * β)) * (∫ w, dtu u (r, X β.toNNReal w) ∂P -
          ∫ w, dtu u (r, X r.toNNReal w) ∂P) -
        lam * Real.exp (-(lam * r)) * (∫ w, u (α, X β.toNNReal w) ∂P -
          ∫ w, u (α, X r.toNNReal w) ∂P) := by
      have j1 : Integrable (fun w => Real.exp (-(lam * β)) *
          (dtu u (r, X β.toNNReal w) - dtu u (r, X r.toNNReal w))) P := (i1.sub i2).const_mul _
      have j2 : Integrable (fun w => lam * Real.exp (-(lam * r)) *
          (u (α, X β.toNNReal w) - u (α, X r.toNNReal w))) P := (i3.sub i4).const_mul _
      simp_rw [hpt]
      rw [integral_sub j1 j2, integral_const_mul, integral_const_mul, integral_sub i1 i2,
        integral_sub i3 i4]
    have l1 := lip_real hc hX (hu.dtu_slice_smooth r) (hu.dtu_slice_bd r) hr0.le hrβ
    have l2 := lip_real hc hX (hu.slice_smooth α) (hu.slice_bd α) hr0.le hrβ
    have he1 : 0 ≤ Real.exp (-(lam * β)) ∧ Real.exp (-(lam * β)) ≤ 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
    have he2 : 0 ≤ Real.exp (-(lam * r)) ∧ Real.exp (-(lam * r)) ≤ 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
    rw [Real.norm_eq_abs, hval]
    have hA : |Real.exp (-(lam * β)) * (∫ w, dtu u (r, X β.toNNReal w) ∂P -
          ∫ w, dtu u (r, X r.toNNReal w) ∂P)| ≤ Kg d M B * τ N := by
      rw [abs_mul, abs_of_nonneg he1.1]
      calc _ ≤ 1 * (Kg d M B * (β - r)) := mul_le_mul he1.2 l1 (abs_nonneg _) zero_le_one
        _ ≤ Kg d M B * τ N := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hβr hKg
    have hC : |lam * Real.exp (-(lam * r)) * (∫ w, u (α, X β.toNNReal w) ∂P -
          ∫ w, u (α, X r.toNNReal w) ∂P)| ≤ lam * (Kg d M B * τ N) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hlam, abs_of_nonneg he2.1]
      have : Real.exp (-(lam * r)) * |∫ w, u (α, X β.toNNReal w) ∂P -
          ∫ w, u (α, X r.toNNReal w) ∂P| ≤ Kg d M B * τ N := by
        calc _ ≤ 1 * (Kg d M B * (β - r)) := mul_le_mul he2.2 l2 (abs_nonneg _) zero_le_one
          _ ≤ Kg d M B * τ N := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hβr hKg
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hlam
    calc _ ≤ _ := abs_sub _ _
      _ ≤ Kg d M B * τ N + lam * (Kg d M B * τ N) := add_le_add hA hC
      _ = (Kg d M B + lam * Kg d M B) * τ N := by ring
  -- passage to the limit
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
    refine h.congr (fun N => ?_)
    simp [hτdef, Function.comp]
  have hκ : ∀ r, Tendsto (fun N => kap (τ N) r) atTop (𝓝 r) := by
    intro r
    have hlow : Tendsto (fun N => r - τ N) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub hτ0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun N => (kap_bounds (hτ N) r).1) (fun N => (kap_bounds (hτ N) r).2.le)
  have hlim : Tendsto (fun N => ∫ w, (∫ r in (0 : ℝ)..T, Ψ' N r w) ∂P) atTop
      (𝓝 (∫ w, (∫ r in (0 : ℝ)..T, Phi' a b ν X u lam r r r w) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K * |T - 0|)
      (fun N => (hPIm (φ := fun p => Ψ' N p.1 p.2) (hΨ'm N)).aestronglyMeasurable)
      (integrable_const _) (fun N => Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]; exact hPIb (φ := fun p => Ψ' N p.1 p.2)
          (fun r w hr => hΨ'b N r w hr) w) (Eventually.of_forall fun w => ?_)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (Eventually.of_forall fun N =>
        ((hΨ'm N).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun N => Eventually.of_forall fun r hr => ?_)
      intervalIntegrable_const (Eventually.of_forall fun r _ => ?_)
    · rw [Set.uIoc_of_le hT] at hr
      rw [Real.norm_eq_abs]; exact hΨ'b N r w hr.1
    · have hpair : Tendsto (fun N => (kap (τ N) r, kap (τ N) r + τ N)) atTop (𝓝 (r, r)) := by
        refine (hκ r).prodMk_nhds ?_
        simpa using (hκ r).add hτ0
      have h2 := ((continuous_Phi'_ab hc X hu lam r w).tendsto (r, r)).comp hpair
      exact h2
  have herr0 : Tendsto (fun N => ∫ w, (∫ r in (0 : ℝ)..T, Ψ N r w) ∂P -
      ∫ w, (∫ r in (0 : ℝ)..T, Ψ' N r w) ∂P) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N => (Kg d M B + lam * Kg d M B) * τ N * T) atTop (𝓝 0) := by
      have := ((hτ0.const_mul (Kg d M B + lam * Kg d M B)).mul_const T)
      simpa using this
    exact squeeze_zero_norm (fun N => by rw [Real.norm_eq_abs]; exact herr N) h0
  have htot : Tendsto (fun N => ∫ w, (∫ r in (0 : ℝ)..T, Ψ N r w) ∂P) atTop
      (𝓝 (∫ w, (∫ r in (0 : ℝ)..T, Phi' a b ν X u lam r r r w) ∂P)) := by
    have := hlim.add herr0
    rw [add_zero] at this
    exact this.congr (fun N => by ring)
  show F T - F 0 = _
  have hconst : (fun N => ∫ w, (∫ r in (0 : ℝ)..T, Ψ N r w) ∂P) = fun _ => F T - F 0 :=
    funext fun N => (hN N).symm
  rw [hconst] at htot
  exact tendsto_nhds_unique tendsto_const_nhds htot

end

end LevyKS

end KS_Ident2

section KS_Res

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

open EthierKurtz

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}

lemma Phi'_diag (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (lam r : ℝ) (w : Ω) :
    Phi' a b ν X u lam r r r w = Real.exp (-(lam * r)) * (dtu u (r, X r.toNNReal w) -
      lam * u (r, X r.toNNReal w) + GenU a b ν u r (r.toNNReal, X r.toNNReal w)) := by
  unfold Phi'; ring

/-- The resolvent form of the time-dependent identity: letting `T → ∞`. -/
theorem resolvent_identity (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    (hu : GoodU u B) {lam : ℝ} (hlam : 0 < lam) :
    ∫ w, u (0, X 0 w) ∂P + ∫ w, (∫ r in Set.Ioi (0 : ℝ), Phi' a b ν X u lam r r r w) ∂P = 0 := by
  have hXm := hX.1
  set K := B + lam * B + Kg d M B with hK
  have hB : 0 ≤ B := hu.B_nonneg
  have hKg := Kg_nonneg hc hu
  have hK0 : 0 ≤ K := by positivity
  have hPhim : Measurable (fun p : ℝ × Ω => Phi' a b ν X u lam p.1 p.1 p.1 p.2) :=
    measurable_Phi' hc hXm hu lam measurable_fst measurable_fst
  have hdec : ∀ r w, 0 ≤ r → |Phi' a b ν X u lam r r r w| ≤ K * Real.exp (-(lam * r)) := by
    intro r w hr
    rw [Phi'_diag, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hbr : |dtu u (r, X r.toNNReal w) - lam * u (r, X r.toNNReal w) +
        GenU a b ν u r (r.toNNReal, X r.toNNReal w)| ≤ K := by
      have h1 := hu.dtu_abs_le (r, X r.toNNReal w)
      have h2 := hu.abs_le (r, X r.toNNReal w)
      have h3 := abs_GenU_le hc hu r (r.toNNReal, X r.toNNReal w)
      calc _ ≤ |dtu u (r, X r.toNNReal w)| + |lam * u (r, X r.toNNReal w)| +
            |GenU a b ν u r (r.toNNReal, X r.toNNReal w)| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ B + lam * B + Kg d M B := by
            rw [abs_mul, abs_of_pos hlam]
            gcongr
    calc Real.exp (-(lam * r)) * |_| ≤ Real.exp (-(lam * r)) * K :=
          mul_le_mul_of_nonneg_left hbr (Real.exp_pos _).le
      _ = K * Real.exp (-(lam * r)) := mul_comm _ _
  have hexpInt : IntegrableOn (fun r : ℝ => K * Real.exp (-(lam * r))) (Set.Ioi 0) := by
    have := (integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0)
    refine IntegrableOn.congr_fun (this.const_mul K) (fun r _ => ?_) measurableSet_Ioi
    ring_nf
  have hInt : ∀ w, IntegrableOn (fun r => Phi' a b ν X u lam r r r w) (Set.Ioi 0) := by
    intro w
    refine Integrable.mono' hexpInt
      ((hPhim.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]; exact hdec r w (le_of_lt hr)
  have hIb : ∀ T : ℝ, 0 ≤ T → ∀ w, |∫ r in (0 : ℝ)..T, Phi' a b ν X u lam r r r w| ≤ K / lam := by
    intro T hT w
    rw [intervalIntegral.integral_of_le hT, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ r in Set.Ioc 0 T, ‖Phi' a b ν X u lam r r r w‖
        ≤ ∫ r in Set.Ioi 0, K * Real.exp (-(lam * r)) := by
          refine (setIntegral_mono_on ((hInt w).mono_set Set.Ioc_subset_Ioi_self).norm
            (hexpInt.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
            (fun r hr => by rw [Real.norm_eq_abs]; exact hdec r w hr.1.le)).trans ?_
          exact setIntegral_mono_set hexpInt (Eventually.of_forall fun r => by positivity)
            (Set.Ioc_subset_Ioi_self.eventuallyLE)
      _ = K / lam := by
          rw [integral_const_mul]
          have := integral_exp_mul_Ioi (a := -lam) (by linarith) 0
          simp only [neg_mul, mul_zero, Real.exp_zero] at this
          have e : (fun r => Real.exp (-(lam * r))) = fun r => Real.exp (-lam * r) := by
            funext r; ring_nf
          simp only [e] at *
          rw [this]
          field_simp
  have hTm : ∀ T : ℝ, Measurable (fun w => ∫ r in (0 : ℝ)..T, Phi' a b ν X u lam r r r w) := by
    intro T
    have hsm : StronglyMeasurable (Function.uncurry fun r w => Phi' a b ν X u lam r r r w) :=
      hPhim.stronglyMeasurable
    simp only [intervalIntegral]
    exact ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc 0 T))).measurable).sub
      ((hsm.integral_prod_left (μ := volume.restrict (Set.Ioc T 0))).measurable)
  have hid : ∀ n : ℕ, ∫ w, Real.exp (-(lam * n)) * u (n, X (n : ℝ).toNNReal w) ∂P -
      ∫ w, u (0, X 0 w) ∂P = ∫ w, (∫ r in (0 : ℝ)..n, Phi' a b ν X u lam r r r w) ∂P := by
    intro n
    have := time_identity hc hX hu hlam.le (T := n) n.cast_nonneg
    simpa using this
  have hlimL : Tendsto (fun n : ℕ => ∫ w, Real.exp (-(lam * n)) * u (n, X (n : ℝ).toNNReal w) ∂P)
      atTop (𝓝 0) := by
    have hb' : ∀ n : ℕ, |∫ w, Real.exp (-(lam * n)) * u (n, X (n : ℝ).toNNReal w) ∂P| ≤
        Real.exp (-(lam * n)) * B := by
      intro n
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := Real.exp (-(lam * n)) * B)
        (Eventually.of_forall fun w => ?_)).trans (by simp)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hu.abs_le _) (Real.exp_pos _).le
    have h0 : Tendsto (fun n : ℕ => Real.exp (-(lam * n)) * B) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => -(lam * n)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hlam)
      simpa using (Real.tendsto_exp_atBot.comp this).mul_const B
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb' n) h0
  have hlimR : Tendsto (fun n : ℕ => ∫ w, (∫ r in (0 : ℝ)..n, Phi' a b ν X u lam r r r w) ∂P)
      atTop (𝓝 (∫ w, (∫ r in Set.Ioi (0 : ℝ), Phi' a b ν X u lam r r r w) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K / lam)
      (fun n => (hTm n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]; exact hIb n n.cast_nonneg w)
      (Eventually.of_forall fun w => ?_)
    exact intervalIntegral_tendsto_integral_Ioi 0 (hInt w) tendsto_natCast_atTop_atTop
  have := (hlimL.sub tendsto_const_nhds).congr (fun n => hid n)
  have huniq := tendsto_nhds_unique this hlimR
  linarith

end

end LevyKS

end KS_Res

section KS_Kop

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

open EthierKurtz

variable {d : ℕ}

/-- Entrywise bound for the second-order operator. -/
lemma abs_Lop_le' (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (D1 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (D2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) {H : ℝ}
    (hH : ∀ i j : Fin d, |D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ H) :
    |Lop A v D1 D2| ≤ ((d : ℝ) ^ 2 / 2) * ‖A‖ * H + ‖D1‖ * ‖v‖ := by
  unfold Lop
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have hterm : ∀ i j : Fin d, |(A (EuclideanSpace.single j 1)) i *
        D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖A‖ * H := by
      intro i j
      rw [abs_mul]
      exact mul_le_mul (coord_le A i j) (hH i j) (abs_nonneg _) (norm_nonneg _)
    have hs : |∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single j 1)) i *
        D2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ * H := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    calc 1 / 2 * |_| ≤ 1 / 2 * ((d : ℝ) * ((d : ℝ) * (‖A‖ * H))) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = ((d : ℝ) ^ 2 / 2) * ‖A‖ * H := by ring
  · rw [← Real.norm_eq_abs]; exact D1.le_opNorm v

/-- the weight at radius `ρ` -/
noncomputable def w0 (ρ : ℝ) : ℝ := ρ ^ 2 / (1 + ρ ^ 2)

lemma w0_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < w0 ρ := by unfold w0; positivity

lemma w0_le_wt {ρ : ℝ} (hρ : 0 ≤ ρ) {y : EuclideanSpace ℝ (Fin d)} (hy : ρ ≤ ‖y‖) :
    w0 ρ ≤ wt y := by
  unfold w0 wt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : ρ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ hρ hy 2
  nlinarith

lemma frac_le_half (r : ℝ) : r / (1 + r ^ 2) ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (r - 1)]

/-- the big-jump integrand -/
noncomputable def bigJ (ρ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  if ρ < ‖y‖ then f (x + y) - f x else 0

lemma abs_bigJ_le {ρ : ℝ} (hρ : 0 < ρ) {f : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (x y : EuclideanSpace ℝ (Fin d)) :
    |bigJ ρ f x y| ≤ (2 * B / w0 ρ) * wt y := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hw := w0_pos hρ
  unfold bigJ
  split_ifs with hy
  · have h1 : |f (x + y) - f x| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hB (x + y), hB x])
    have h2 : 1 ≤ wt y / w0 ρ := by rw [le_div_iff₀ hw, one_mul]; exact w0_le_wt hρ.le hy.le
    calc |f (x + y) - f x| ≤ 2 * B * 1 := by linarith
      _ ≤ 2 * B * (wt y / w0 ρ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * B / w0 ρ) * wt y := by ring
  · rw [abs_zero]; exact mul_nonneg (div_nonneg (by positivity) hw.le) (wt_nonneg y)

lemma measurable_bigJ {ρ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin d)) : Measurable (bigJ ρ f x) := by
  unfold bigJ
  refine Measurable.ite (measurableSet_lt measurable_const measurable_norm) ?_ measurable_const
  exact (hf.comp (by fun_prop)).measurable.sub measurable_const

/-- Splitting of the jump operator into a controlled small-jump part and a bounded big-jump
part. -/
lemma jump_split {m : Measure (EuclideanSpace ℝ (Fin d))}
    (hm : Integrable (wt : EuclideanSpace ℝ (Fin d) → ℝ) m)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    {ρ ε Mw H₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hε : ∫ y in Metric.closedBall 0 ρ, wt y ∂m ≤ ε) (hMw : ∫ y, wt y ∂m ≤ Mw) (hH₀ : 0 ≤ H₀)
    (x : EuclideanSpace ℝ (Fin d))
    (htay : ∀ y, ‖y‖ ≤ 1 → |f (x + y) - f x - fderiv ℝ f x y| ≤ ‖y‖ ^ 2 * H₀) :
    |jumpOp m f x - ∫ y, bigJ ρ f x y ∂m| ≤
      (2 * H₀ + ‖fderiv ℝ f x‖) * ε + ‖fderiv ℝ f x‖ * Mw / (2 * w0 ρ) := by
  have hw := w0_pos hρ0
  set D := fderiv ℝ f x with hD
  have hDn : 0 ≤ ‖D‖ := norm_nonneg _
  have hJm : Measurable (fun y => f (x + y) - f x - D y / (1 + ‖y‖ ^ 2)) := by
    refine Continuous.measurable ?_
    refine ((hf.continuous.comp (by fun_prop)).sub continuous_const).sub ?_
    exact (D.continuous).div (by fun_prop) (fun y => by positivity)
  have int1 : Integrable (fun y => f (x + y) - f x - D y / (1 + ‖y‖ ^ 2)) m :=
    integrable_jump hm hJm.aestronglyMeasurable (jump_integrand_le hf hB x)
  have int2 : Integrable (fun y => bigJ ρ f x y) m :=
    integrable_jump hm (measurable_bigJ hf.continuous x).aestronglyMeasurable
      (abs_bigJ_le hρ0 (fun z => (hB z).1) x)
  set Q : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
    (2 * H₀ + ‖D‖) * (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ).indicator wt y +
      (‖D‖ / (2 * w0 ρ)) * wt y with hQ
  have hpt : ∀ y, |(f (x + y) - f x - D y / (1 + ‖y‖ ^ 2)) - bigJ ρ f x y| ≤ Q y := by
    intro y
    have hDy : |D y| ≤ ‖D‖ * ‖y‖ := by rw [← Real.norm_eq_abs]; exact D.le_opNorm y
    by_cases hy : ρ < ‖y‖
    · have hnot : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      simp only [hQ, bigJ, if_pos hy, Set.indicator_of_notMem hnot, mul_zero, zero_add]
      have e : f (x + y) - f x - D y / (1 + ‖y‖ ^ 2) - (f (x + y) - f x) =
          -(D y / (1 + ‖y‖ ^ 2)) := by ring
      rw [e, abs_neg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 1 + ‖y‖ ^ 2)]
      have h1 : |D y| / (1 + ‖y‖ ^ 2) ≤ ‖D‖ * (‖y‖ / (1 + ‖y‖ ^ 2)) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hDy (by positivity)
      have h2 : ‖D‖ * (‖y‖ / (1 + ‖y‖ ^ 2)) ≤ ‖D‖ * (1 / 2) :=
        mul_le_mul_of_nonneg_left (frac_le_half _) hDn
      have h3 : 1 ≤ wt y / w0 ρ := by
        rw [le_div_iff₀ hw, one_mul]; exact w0_le_wt hρ0.le hy.le
      have h4 : ‖D‖ * (1 / 2) ≤ ‖D‖ / (2 * w0 ρ) * wt y := by
        have : ‖D‖ / (2 * w0 ρ) * wt y = ‖D‖ * (1 / 2) * (wt y / w0 ρ) := by
          field_simp
        rw [this]
        exact le_mul_of_one_le_right (by positivity) h3
      linarith
    · have hin : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hy1 : ‖y‖ ≤ 1 := (not_lt.1 hy).trans hρ1
      simp only [hQ, bigJ, if_neg hy, Set.indicator_of_mem hin, sub_zero]
      have e : f (x + y) - f x - D y / (1 + ‖y‖ ^ 2) =
          (f (x + y) - f x - D y) + D y * wt y := by
        unfold wt; field_simp; ring
      rw [e]
      have t1 : |f (x + y) - f x - D y| ≤ 2 * H₀ * wt y := by
        refine (htay y hy1).trans ?_
        have := sq_le_two_wt hy1
        nlinarith
      have t2 : |D y * wt y| ≤ ‖D‖ * wt y := by
        rw [abs_mul, abs_of_nonneg (wt_nonneg y)]
        refine mul_le_mul_of_nonneg_right (hDy.trans ?_) (wt_nonneg y)
        exact mul_le_of_le_one_right hDn hy1
      have t3 : 0 ≤ ‖D‖ / (2 * w0 ρ) * wt y := by
        have := wt_nonneg y; positivity
      calc |f (x + y) - f x - D y + D y * wt y| ≤ 2 * H₀ * wt y + ‖D‖ * wt y :=
            (abs_add_le _ _).trans (add_le_add t1 t2)
        _ ≤ _ := by nlinarith
  have hQi : Integrable Q m := by
    refine Integrable.add ?_ (hm.const_mul _)
    exact (hm.indicator measurableSet_closedBall).const_mul _
  unfold jumpOp
  rw [← integral_sub int1 int2]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (int1.sub int2).abs hQi hpt).trans ?_
  rw [hQ, integral_add ((hm.indicator measurableSet_closedBall).const_mul _) (hm.const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_closedBall]
  have hc1 : 0 ≤ 2 * H₀ + ‖D‖ := by positivity
  have hc2 : 0 ≤ ‖D‖ / (2 * w0 ρ) := by positivity
  calc (2 * H₀ + ‖D‖) * ∫ y in Metric.closedBall 0 ρ, wt y ∂m + ‖D‖ / (2 * w0 ρ) * ∫ y, wt y ∂m
      ≤ (2 * H₀ + ‖D‖) * ε + ‖D‖ / (2 * w0 ρ) * Mw := by gcongr
    _ = _ := by ring

end LevyKS

end KS_Kop

section KS_Kop2

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

open EthierKurtz

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The output of the potential estimates for a fixed right-hand side. -/
structure Pot (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (h u H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ) : Prop where
  good : GoodU u B
  pde : ∀ z, dtu u z + Lop a₀ 0 (D1u u z) (D2u u z) - lam * u z = - h z
  Hmeas : Measurable H
  Hnn : ∀ z, 0 ≤ H z
  Hle : ∀ z, H z ≤ B
  Hd2 : ∀ z (i j : Fin d),
    |D2u u z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ H z
  Htay : ∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ 1 →
    |u (t, x + y) - u (t, x) - D1u u (t, x) y| ≤ ‖y‖ ^ 2 * H (t, x)

/-- The perturbation `(L - A₀) u` at a spatial translate. -/
noncomputable def Kf
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  GenU a b ν (shiftf u y) z.1 (z.1.toNNReal, z.2) -
    Lop a₀ 0 (D1u u (z.1, z.2 + y)) (D2u u (z.1, z.2 + y))

/-- The big-jump part of the perturbation. -/
noncomputable def Kb
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y', bigJ ρ (fun x => u (z.1, x + y)) z.2 y' ∂(ν (z.1.toNNReal, z.2))

section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}

lemma Kf_eq (hu : GoodU u B) (y : EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Kf a b ν a₀ u y z = Lop (a (z.1.toNNReal, z.2) - a₀) (b (z.1.toNNReal, z.2))
        (D1u u (z.1, z.2 + y)) (D2u u (z.1, z.2 + y)) +
      jumpOp (ν (z.1.toNNReal, z.2)) (fun x => u (z.1, x + y)) z.2 := by
  unfold Kf
  rw [GenU_eq (hu.shift y), GoodU.D1u_shift, GoodU.D2u_shift]
  have e : Lop (a (z.1.toNNReal, z.2) - a₀) (b (z.1.toNNReal, z.2)) (D1u u (z.1, z.2 + y))
      (D2u u (z.1, z.2 + y)) = Lop (a (z.1.toNNReal, z.2)) (b (z.1.toNNReal, z.2))
        (D1u u (z.1, z.2 + y)) (D2u u (z.1, z.2 + y)) -
      Lop a₀ 0 (D1u u (z.1, z.2 + y)) (D2u u (z.1, z.2 + y)) := by
    rw [Lop_sub, sub_zero]
  rw [e]
  simp only
  have e2 : (fun x => shiftf u y (z.1, x)) = fun x => u (z.1, x + y) := rfl
  rw [e2]
  ring

lemma measurable_Kf (hc : CoefHyp a b ν M) (hu : GoodU u B) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable (Kf a b ν a₀ u y) := by
  unfold Kf
  refine (measurable_GenU' hc (hu.shift y) measurable_fst
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).sub ?_
  have hs : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) => (z.1, z.2 + y)) := by fun_prop
  exact measurable_Lop measurable_const measurable_const
    (hu.continuous_D1u.comp hs).measurable (hu.continuous_D2u.comp hs).measurable

lemma abs_Kf_le (hc : CoefHyp a b ν M) (hu : GoodU u B) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    |Kf a b ν a₀ u y z| ≤ Kg d M B + ((d : ℝ) ^ 2 / 2) * ‖a₀‖ * B := by
  unfold Kf
  refine (abs_sub _ _).trans (add_le_add (abs_GenU_le hc (hu.shift y) _ _) ?_)
  refine (abs_Lop_le _ _ _ _).trans ?_
  simp only [norm_zero, mul_zero, add_zero]
  have := (hu.slice_bd z.1 (z.2 + y)).2.2
  exact mul_le_mul_of_nonneg_left this (by positivity)

lemma BM_Kf (hc : CoefHyp a b ν M) (hu : GoodU u B) (y : EuclideanSpace ℝ (Fin d)) :
    BM (Kf a b ν a₀ u y) (Kg d M B + ((d : ℝ) ^ 2 / 2) * ‖a₀‖ * B) :=
  ⟨measurable_Kf hc hu y, abs_Kf_le hc hu y⟩

lemma measurable_Kb (hc : CoefHyp a b ν M) (hu : GoodU u B) {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin d)) : Measurable (Kb ν ρ u y) := by
  unfold Kb
  refine measurable_jump hc.hν ((measurable_real_toNNReal.comp measurable_fst).prodMk
    measurable_snd) (G := fun z y' => bigJ ρ (fun x => u (z.1, x + y)) z.2 y') ?_
    (fun z y' => abs_bigJ_le hρ (fun x => hu.abs_le _) z.2 y')
  show Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
    if ρ < ‖p.2‖ then u (p.1.1, p.1.2 + p.2 + y) - u (p.1.1, p.1.2 + y) else 0)
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd.norm) ?_ measurable_const
  exact ((hu.smooth.continuous.comp (by fun_prop)).sub
    (hu.smooth.continuous.comp (by fun_prop))).measurable

lemma abs_Kb_le (hc : CoefHyp a b ν M) {B₀ : ℝ} (hB₀ : ∀ z, |u z| ≤ B₀) {ρ Mw : ℝ} (hρ : 0 < ρ)
    (hMw : ∀ q, ∫ y, wt y ∂(ν q) ≤ Mw) (y : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : |Kb ν ρ u y z| ≤ (2 * B₀ / w0 ρ) * Mw := by
  have hB0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀ 0)
  unfold Kb
  refine (abs_integral_jump_le (hc.hν.fin _) (abs_bigJ_le hρ (fun x => hB₀ _) z.2)).trans ?_
  exact mul_le_mul_of_nonneg_left (hMw _) (div_nonneg (by positivity) (w0_pos hρ).le)

lemma Kb_eq_zero {R : ℝ} (hR : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), R < ‖x‖ → ν (t, x) = 0)
    (ρ : ℝ) (y : EuclideanSpace ℝ (Fin d)) {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : R < ‖z.2‖) :
    Kb ν ρ u y z = 0 := by
  unfold Kb; rw [hR _ _ hz]; simp

/-- The small-jump part is controlled by the second derivatives and the gradient. -/
lemma abs_Kf_sub_Kb_le (hc : CoefHyp a b ν M) {lam : ℝ} {h H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpot : Pot a₀ lam h u H B) {ε Mb Mw ρ : ℝ} (hosc : ∀ z, ‖a z - a₀‖ ≤ ε)
    (hbM : ∀ z, ‖b z‖ ≤ Mb) (hMw : ∀ q, ∫ y, wt y ∂(ν q) ≤ Mw) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hsmall : ∀ q, ∫ y in Metric.closedBall 0 ρ, wt y ∂(ν q) ≤ ε)
    (y : EuclideanSpace ℝ (Fin d)) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    |Kf a b ν a₀ u y z - Kb ν ρ u y z| ≤
      (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) * H (z.1, z.2 + y) +
        (Mb + ε + Mw / (2 * w0 ρ)) * ‖D1u u (z.1, z.2 + y)‖ := by
  have hu := hpot.good
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hosc 0)
  set q : ℝ≥0 × EuclideanSpace ℝ (Fin d) := (z.1.toNNReal, z.2) with hq
  set D1 := D1u u (z.1, z.2 + y) with hD1
  set Hz := H (z.1, z.2 + y) with hHz
  have hH0 : 0 ≤ Hz := hpot.Hnn _
  -- the second-order part
  have hL : |Lop (a q - a₀) (b q) D1 (D2u u (z.1, z.2 + y))| ≤
      ((d : ℝ) ^ 2 / 2) * ε * Hz + ‖D1‖ * Mb := by
    refine (abs_Lop_le' _ _ _ _ (hpot.Hd2 (z.1, z.2 + y))).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hosc q) (by positivity)) hH0
    · exact mul_le_mul_of_nonneg_left (hbM q) (norm_nonneg _)
  -- the jump part
  have hf2 : ContDiff ℝ 2 (fun x => u (z.1, x + y)) :=
    ((hu.shift y).slice_smooth z.1).of_le (by exact_mod_cast ENat.LEInfty.out)
  have hfd : fderiv ℝ (fun x => u (z.1, x + y)) z.2 = D1 :=
    fderiv_comp_add_right (f := fun x => u (z.1, x)) y
  have hJ := jump_split (hc.hν.fin q) hf2 ((hu.shift y).slice_bd z.1) hρ0 hρ1 (hsmall q) (hMw q)
    hH0 z.2 (fun y' hy' => by
      rw [hfd]
      have := hpot.Htay z.1 (z.2 + y) y' hy'
      rwa [show z.2 + y + y' = z.2 + y' + y by abel] at this)
  rw [hfd] at hJ
  have e : Kf a b ν a₀ u y z - Kb ν ρ u y z = Lop (a q - a₀) (b q) D1 (D2u u (z.1, z.2 + y)) +
      (jumpOp (ν q) (fun x => u (z.1, x + y)) z.2 -
        ∫ y', bigJ ρ (fun x => u (z.1, x + y)) z.2 y' ∂(ν q)) := by
    rw [Kf_eq hu]; unfold Kb; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hw := w0_pos hρ0
  have hD : 0 ≤ ‖D1‖ := norm_nonneg _
  calc _ ≤ (((d : ℝ) ^ 2 / 2) * ε * Hz + ‖D1‖ * Mb) +
        ((2 * Hz + ‖D1‖) * ε + ‖D1‖ * Mw / (2 * w0 ρ)) := add_le_add hL hJ
    _ = _ := by ring

end

end LevyKS

end KS_Kop2

section KS_Kry2

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

open EthierKurtz

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The smallness and support hypotheses on the coefficients. -/
structure Small
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (ε Mb Mw ρ R : ℝ) : Prop where
  osc : ∀ z, ‖a z - a₀‖ ≤ ε
  bM : ∀ z, ‖b z‖ ≤ Mb
  wM : ∀ q, ∫ y, wt y ∂(ν q) ≤ Mw
  ρpos : 0 < ρ
  ρle : ρ ≤ 1
  small : ∀ q, ∫ y in Metric.closedBall 0 ρ, wt y ∂(ν q) ≤ ε
  supp : ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), R < ‖x‖ → ν (t, x) = 0

/-- The comparison function `α H + β |∇u|`. -/
noncomputable def g0 (α β : ℝ) (u H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  α * H z + β * ‖D1u u z‖

section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}

lemma g0_BM {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {h H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpot : Pot a₀ lam h u H B) : BM (g0 α β u H) (α * B + β * B) := by
  refine ⟨?_, fun z => ?_⟩
  · unfold g0
    exact (measurable_const.mul hpot.Hmeas).add
      (measurable_const.mul hpot.good.continuous_D1u.measurable.norm)
  · unfold g0
    have h1 := hpot.Hnn z
    rw [abs_of_nonneg (by positivity)]
    have h2 := hpot.Hle z
    have h3 : ‖D1u u z‖ ≤ B := (hpot.good.slice_bd z.1 z.2).2.1
    gcongr

lemma g0_nonneg {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {h H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpot : Pot a₀ lam h u H B) (z : ℝ × EuclideanSpace ℝ (Fin d)) : 0 ≤ g0 α β u H z := by
  unfold g0; have := hpot.Hnn z; positivity

/-- The resolvent identity at a spatial translate: `Λ(h(·+y)) = E u(0,X₀+y) + Λ(K_y)`. -/
theorem lam_shift_identity (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {lam : ℝ} (hlam : 0 < lam) {h H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpot : Pot a₀ lam h u H B) {Bh : ℝ} (hh : BM h Bh) (y : EuclideanSpace ℝ (Fin d)) :
    Lam lam P X (shiftf h y) = ∫ w, u (0, X 0 w + y) ∂P + Lam lam P X (Kf a b ν a₀ u y) := by
  have hXm := hX.1
  have hu := hpot.good
  have hR := resolvent_identity hc hX (hu.shift y) hlam
  have hKBM := BM_Kf (a₀ := a₀) hc hu y
  have hpt : ∀ r w, Phi' a b ν X (shiftf u y) lam r r r w = Real.exp (-(lam * r)) *
      (Kf a b ν a₀ u y (r, X r.toNNReal w) - shiftf h y (r, X r.toNNReal w)) := by
    intro r w
    rw [Phi'_diag, GoodU.dtu_shift]
    have hp := hpot.pde (r, X r.toNNReal w + y)
    unfold Kf
    simp only [shiftf] at hp ⊢
    congr 1
    linarith
  simp only [hpt] at hR
  have hL := Lam_sub (P := P) hlam hXm hKBM (hh.shift y)
  unfold Lam at hL ⊢
  simp only at hL
  rw [hL] at hR
  simp only [shiftf] at hR ⊢
  linarith

/-- The key inequality for the mollified functional. -/
theorem Ld_step (hc : CoefHyp a b ν M) {ε Mb Mw ρ R : ℝ} (hs : Small a b ν a₀ ε Mb Mw ρ R)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {lam : ℝ} (hlam : 0 < lam) {h H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpot : Pot a₀ lam h u H B) {Bh : ℝ} (hh : BM h Bh) {B₀ : ℝ} (hU : ∀ z, |u z| ≤ B₀)
    {ρm : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : Integrable ρm) (hρ0 : ∀ y, 0 ≤ ρm y)
    (hρ1 : ∫ y, ρm y = 1) :
    |Ld lam P X ρm h| ≤ B₀ + (2 * B₀ / w0 ρ) * Mw / lam +
      Ld lam P X ρm (g0 (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) (Mb + ε + Mw / (2 * w0 ρ)) u H) := by
  have hXm := hX.1
  have hu := hpot.good
  have hB : 0 ≤ B := hu.B_nonneg
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hs.osc 0)
  have hMb : 0 ≤ Mb := (norm_nonneg _).trans (hs.bM 0)
  have hMw : 0 ≤ Mw := (integral_nonneg fun y => wt_nonneg y).trans (hs.wM 0)
  have hw := w0_pos hs.ρpos
  have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hU 0)
  set α := ((d : ℝ) ^ 2 / 2) * ε + 2 * ε with hα
  set β := Mb + ε + Mw / (2 * w0 ρ) with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hg0 := g0_BM hα0 hβ0 hpot
  have hKb : ∀ y, BM (Kb ν ρ u y) ((2 * B₀ / w0 ρ) * Mw) := fun y =>
    ⟨measurable_Kb hc hu hs.ρpos y, abs_Kb_le hc hU hs.ρpos hs.wM y⟩
  have hKs : ∀ y, BM (fun z => Kf a b ν a₀ u y z - Kb ν ρ u y z)
      (Kg d M B + ((d : ℝ) ^ 2 / 2) * ‖a₀‖ * B + (2 * B₀ / w0 ρ) * Mw) := fun y =>
    ⟨(measurable_Kf hc hu y).sub (measurable_Kb hc hu hs.ρpos y), fun z =>
      (abs_sub _ _).trans (add_le_add (abs_Kf_le hc hu y z) (abs_Kb_le hc hU hs.ρpos hs.wM y z))⟩
  have hy : ∀ y, |Lam lam P X (shiftf h y)| ≤
      B₀ + (2 * B₀ / w0 ρ) * Mw / lam + Lam lam P X (shiftf (g0 α β u H) y) := by
    intro y
    rw [lam_shift_identity hc hX hlam hpot hh y]
    have hsplit : Lam lam P X (Kf a b ν a₀ u y) =
        Lam lam P X (fun z => Kf a b ν a₀ u y z - Kb ν ρ u y z) + Lam lam P X (Kb ν ρ u y) := by
      rw [← Lam_add hlam hXm (hKs y) (hKb y)]
      congr 1; funext z; ring
    rw [hsplit]
    have e1 : |∫ w, u (0, X 0 w + y) ∂P| ≤ B₀ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := B₀) (Eventually.of_forall fun w => ?_)).trans
        (by simp)
      rw [Real.norm_eq_abs]; exact hU _
    have e2 : |Lam lam P X (fun z => Kf a b ν a₀ u y z - Kb ν ρ u y z)| ≤
        Lam lam P X (shiftf (g0 α β u H) y) := by
      refine abs_Lam_le_Lam hlam hXm (hKs y) (hg0.shift y) (fun z => ?_)
      simp only [shiftf, g0]
      exact abs_Kf_sub_Kb_le hc hpot hs.osc hs.bM hs.wM hs.ρpos hs.ρle hs.small y z
    have e3 : |Lam lam P X (Kb ν ρ u y)| ≤ (2 * B₀ / w0 ρ) * Mw / lam :=
      abs_Lam_le hlam hXm (hKb y)
    calc _ ≤ |∫ w, u (0, X 0 w + y) ∂P| +
          |Lam lam P X (fun z => Kf a b ν a₀ u y z - Kb ν ρ u y z)| +
          |Lam lam P X (Kb ν ρ u y)| := by
          refine (abs_add_le _ _).trans ?_
          rw [add_assoc]
          exact add_le_add le_rfl (abs_add_le _ _)
      _ ≤ _ := by linarith
  unfold Ld
  have hI1 := Ld_integrable (P := P) hlam hXm hρ hh
  have hI2 := Ld_integrable (P := P) hlam hXm hρ hg0
  calc |∫ y, ρm y * Lam lam P X (shiftf h y)|
      ≤ ∫ y, |ρm y * Lam lam P X (shiftf h y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, (ρm y * (B₀ + (2 * B₀ / w0 ρ) * Mw / lam) +
          ρm y * Lam lam P X (shiftf (g0 α β u H) y)) := by
        refine integral_mono hI1.abs ((hρ.mul_const _).add hI2) (fun y => ?_)
        simp only
        rw [abs_mul, abs_of_nonneg (hρ0 y), ← mul_add]
        exact mul_le_mul_of_nonneg_left (hy y) (hρ0 y)
    _ = (B₀ + (2 * B₀ / w0 ρ) * Mw / lam) + ∫ y, ρm y * Lam lam P X (shiftf (g0 α β u H) y) := by
        rw [integral_add (hρ.mul_const _) hI2, integral_mul_const, hρ1, one_mul]

lemma g0_Lp {α β A1 A2 : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    {pp : ℝ≥0∞} (hp : 1 ≤ pp) {lam : ℝ} {h H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpot : Pot a₀ lam h u H B) {N : ℝ≥0∞}
    (hD1 : eLpNorm (fun z => ‖D1u u z‖) pp volume ≤ ENNReal.ofReal A1 * N)
    (hD2 : eLpNorm H pp volume ≤ ENNReal.ofReal A2 * N)
    (hsum : α * A2 + β * A1 ≤ 1 / 2) :
    2 * eLpNorm (g0 α β u H) pp volume ≤ N := by
  have e : g0 α β u H = α • H + β • (fun z => ‖D1u u z‖) := by
    funext z; simp [g0, smul_eq_mul]
  rw [e]
  have hn2 : Measurable H := hpot.Hmeas
  have hn1 : Measurable (fun z => ‖D1u u z‖) := hpot.good.continuous_D1u.measurable.norm
  have hm2 : AEStronglyMeasurable (α • H) (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
    hn2.aestronglyMeasurable.const_smul _
  have hm1 : AEStronglyMeasurable (β • (fun z => ‖D1u u z‖))
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
    hn1.aestronglyMeasurable.const_smul _
  have hle := eLpNorm_add_le hm2 hm1 hp
  rw [eLpNorm_const_smul, eLpNorm_const_smul] at hle
  have hc : ‖α‖ₑ = ENNReal.ofReal α := Real.enorm_eq_ofReal hα
  have hMe : ‖β‖ₑ = ENNReal.ofReal β := Real.enorm_eq_ofReal hβ
  rw [hc, hMe] at hle
  calc 2 * eLpNorm _ pp volume
      ≤ 2 * (ENNReal.ofReal α * (ENNReal.ofReal A2 * N) +
          ENNReal.ofReal β * (ENNReal.ofReal A1 * N)) := by
        gcongr
        exact hle.trans (add_le_add (mul_le_mul_right hD2 _) (mul_le_mul_right hD1 _))
    _ = ENNReal.ofReal (2 * (α * A2 + β * A1)) * N := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
          ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        simp
    _ ≤ ENNReal.ofReal 1 * N := by
        gcongr
        linarith
    _ = N := by simp

end

end LevyKS

end KS_Kry2

section KS_Kry3

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

open EthierKurtz

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The conclusion of the analytic potential estimates, for fixed constants. -/
def JAProp (d : ℕ) (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (p C₁ C₂ C e : ℝ) : Prop :=
  ∀ lam : ℝ, 1 ≤ lam →
    ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
    ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ u ∧
      (∃ B : ℝ, ∀ k : ℕ, k ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ B) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun s => u (s, x)) t +
          EthierKurtz.diffusionOperator (fun _ => a₀) (fun _ => 0) (fun y => u (t, y)) x -
          lam * u (t, x) = - h (t, x)) ∧
      (∀ z, ENNReal.ofReal |u z| ≤
        ENNReal.ofReal (C * lam ^ (-e)) * eLpNorm h (ENNReal.ofReal p) volume) ∧
      eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖)
          (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal p) volume ∧
      ∃ H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable H ∧ (∀ z, 0 ≤ H z) ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
          |fderiv ℝ (fun y => fderiv ℝ (fun y' => u (t, y')) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)| ≤ H (t, x)) ∧
        (∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ 1 →
          |u (t, x + y) - u (t, x) - fderiv ℝ (fun x' => u (t, x')) x y| ≤ ‖y‖ ^ 2 * H (t, x)) ∧
        eLpNorm H (ENNReal.ofReal p) volume ≤ ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal p) volume

lemma pot_of_JA {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {p C₁ C₂ C e : ℝ} (hC : 0 ≤ C) (hJA : JAProp d a₀ p C₁ C₂ C e) {lam : ℝ} (hlam : 1 ≤ lam)
    {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) :
    ∃ u H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ∃ B : ℝ, Pot a₀ lam h u H B ∧
      (∀ z, |u z| ≤ C * lam ^ (-e) * (eLpNorm h (ENNReal.ofReal p) volume).toReal) ∧
      eLpNorm (fun z => ‖D1u u z‖) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal p) volume ∧
      eLpNorm H (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal p) volume := by
  obtain ⟨u, hu, ⟨B, hB⟩, hpde, hsup, hgrad, H, hHm, hH0, hHd2, hHtay, hHn⟩ :=
    hJA lam hlam h hh hhc
  have hgood : GoodU u B := ⟨hu, hB⟩
  have hB0 := hgood.B_nonneg
  have hNfin : eLpNorm h (ENNReal.ofReal p) volume ≠ ⊤ :=
    (hh.continuous.memLp_of_hasCompactSupport hhc).eLpNorm_lt_top.ne
  refine ⟨u, fun z => min (H z) B, B, ⟨hgood, ?_, hHm.min measurable_const,
    fun z => le_min (hH0 z) hB0, fun z => min_le_right _ _, ?_, ?_⟩, ?_, hgrad, ?_⟩
  · intro z
    obtain ⟨t, x⟩ := z
    have := hpde t x
    rw [(hgood.hasDerivAt_time t x).deriv, diffOp_eq _ _
      ((hgood.slice_smooth t).of_le (by exact_mod_cast ENat.LEInfty.out)) x] at this
    exact this
  · intro z i j
    obtain ⟨t, x⟩ := z
    have hf2 : ContDiff ℝ 2 (fun y => u (t, y)) :=
      (hgood.slice_smooth t).of_le (by exact_mod_cast ENat.LEInfty.out)
    refine le_min ?_ ?_
    · have := hHd2 t x i j
      rwa [fderiv_fderiv_apply hf2] at this
    · have hD2 : ‖D2u u (t, x)‖ ≤ B := (hgood.slice_bd t x).2.2
      rw [← Real.norm_eq_abs]
      refine ((D2u u (t, x) (EuclideanSpace.single i 1)).le_opNorm _).trans ?_
      refine (mul_le_mul_of_nonneg_right ((D2u u (t, x)).le_opNorm _) (norm_nonneg _)).trans ?_
      simpa using hD2
  · intro t x y hy
    rw [mul_min_of_nonneg _ _ (sq_nonneg ‖y‖)]
    refine le_min (hHtay t x y hy) ?_
    have hf2 : ContDiff ℝ 2 (fun y => u (t, y)) :=
      (hgood.slice_smooth t).of_le (by exact_mod_cast ENat.LEInfty.out)
    have := taylor1 hf2 (fun x => (hgood.slice_bd t x).2.2) x y
    rw [mul_comm] at this
    exact this
  · intro z
    have := hsup z
    rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNfin),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  · refine (eLpNorm_mono fun z => ?_).trans hHn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_min (hH0 z) hB0),
      abs_of_nonneg (hH0 z)]
    exact min_le_left _ _

section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- The Krylov estimate. -/
theorem krylov [NeZero d] (hc : CoefHyp a b ν M) {ε Mb Mw ρ R : ℝ}
    (hs : Small a b ν a₀ ε Mb Mw ρ R)
    {p C₁ C₂ C e : ℝ} (hp : 1 < p) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (he : 0 < e)
    (hJA : JAProp d a₀ p C₁ C₂ C e) {lam : ℝ} (hlam : 1 ≤ lam)
    (hsum : (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) * C₂ +
      (Mb + ε + Mw / (2 * w0 ρ)) * (C₁ / Real.sqrt lam) ≤ 1 / 2)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {Bg : ℝ} (hg : BM g Bg)
    (hgfin : eLpNorm g (ENNReal.ofReal p) volume ≠ ⊤) :
    |Lam lam P X g| ≤ (2 * (C * (1 + 2 * Mw / w0 ρ))) *
      (eLpNorm g (ENNReal.ofReal p) volume).toReal := by
  have hXm := hX.1
  have hp1 : (1 : ℝ) ≤ p := hp.le
  have hlam0 : 0 < lam := by linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hs.osc 0)
  have hMb : 0 ≤ Mb := (norm_nonneg _).trans (hs.bM 0)
  have hMw : 0 ≤ Mw := (integral_nonneg fun y => wt_nonneg y).trans (hs.wM 0)
  have hw := w0_pos hs.ρpos
  set C₀ := C * (1 + 2 * Mw / w0 ρ) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hle1 : lam ^ (-e) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam (by linarith)
  have hle0 : 0 ≤ lam ^ (-e) := Real.rpow_nonneg hlam0.le _
  -- the bound for every mollified functional
  have hLd : ∀ n : ℕ, ∀ φ C', BM φ C' → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |Ld lam P X (moll n) φ| ≤ (2 * C₀) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
    intro n
    obtain ⟨K, hK0, hK⟩ := Ld_bound_real (P := P) hp hlam0 hXm n (d := d)
    refine iterate_bound hp1 (Ld lam P X (moll n))
      (fun φ ψ C D hφ hψ => Ld_sub hlam0 hXm (moll_integrable n) hφ hψ) hC₀0 ?_ hK0 hK
    intro h hh hhc
    obtain ⟨u, H, B, hpot, hU, hD1, hD2⟩ := pot_of_JA hC hJA hlam hh hhc
    obtain ⟨Bh, hBh⟩ := hh.continuous.bounded_above_of_compact_support hhc
    have hhBM : BM h Bh := ⟨hh.continuous.measurable, fun z => by
      simpa [Real.norm_eq_abs] using hBh z⟩
    set N := (eLpNorm h (ENNReal.ofReal p) volume).toReal with hN
    have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
    have hstep := Ld_step hc hs hX hlam0 hpot hhBM hU (moll_integrable n) (moll_nonneg n)
      (moll_integral n)
    have hα0 : 0 ≤ ((d : ℝ) ^ 2 / 2) * ε + 2 * ε := by positivity
    have hβ0 : 0 ≤ Mb + ε + Mw / (2 * w0 ρ) := by positivity
    refine ⟨g0 (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) (Mb + ε + Mw / (2 * w0 ρ)) u H, _,
      g0_BM hα0 hβ0 hpot, ?_, ?_⟩
    · exact g0_Lp hα0 hβ0 (by positivity) hC₂ (ENNReal.one_le_ofReal.2 hp1) hpot hD1 hD2 hsum
    · refine hstep.trans (add_le_add ?_ (le_abs_self _))
      have h1 : C * lam ^ (-e) * N ≤ C * N := by
        have := mul_le_mul_of_nonneg_left hle1 hC
        nlinarith
      have h2 : 2 * (C * lam ^ (-e) * N) / w0 ρ * Mw / lam ≤ 2 * (C * N) / w0 ρ * Mw := by
        rw [div_le_iff₀ hlam0]
        have : 2 * (C * lam ^ (-e) * N) / w0 ρ * Mw ≤ 2 * (C * N) / w0 ρ * Mw := by
          gcongr
        have h3 : 2 * (C * N) / w0 ρ * Mw ≤ 2 * (C * N) / w0 ρ * Mw * lam := by
          have : 0 ≤ 2 * (C * N) / w0 ρ * Mw := by positivity
          nlinarith
        linarith
      have e : C₀ * N = C * N + 2 * (C * N) / w0 ρ * Mw := by
        rw [hC₀]; field_simp
      rw [e]
      linarith
  -- passage to the original functional
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη' : 0 < η / (2 * C₀ + 1) := by positivity
  obtain ⟨ψ, hψlsc, hψBM, hψ0, hgψ, hψn⟩ := exists_lsc_above hp1 hg hη'
  have hψfin : eLpNorm ψ (ENNReal.ofReal p) volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hgfin, ENNReal.ofReal_ne_top⟩) hψn
  have hψr : (eLpNorm ψ (ENNReal.ofReal p) volume).toReal ≤
      (eLpNorm g (ENNReal.ofReal p) volume).toReal + η / (2 * C₀ + 1) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hgfin, ENNReal.ofReal_ne_top⟩) hψn
    rwa [ENNReal.toReal_add hgfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη'.le] at this
  have hLamψ : Lam lam P X ψ ≤ (2 * C₀) * (eLpNorm ψ (ENNReal.ofReal p) volume).toReal :=
    Lam_le_of_Ld hlam0 hXm hψlsc hψBM hψ0 (fun n => moll_integrable n) (fun n => moll_nonneg n)
      (fun n => moll_integral n) (fun n => moll_support n)
      (fun n => (le_abs_self _).trans (hLd n ψ _ hψBM hψfin))
  have habs := abs_Lam_le_Lam (P := P) hlam0 hXm hg hψBM hgψ
  have hN0 : 0 ≤ (eLpNorm g (ENNReal.ofReal p) volume).toReal := ENNReal.toReal_nonneg
  calc |Lam lam P X g| ≤ (2 * C₀) * ((eLpNorm g (ENNReal.ofReal p) volume).toReal +
        η / (2 * C₀ + 1)) := habs.trans (hLamψ.trans (mul_le_mul_of_nonneg_left hψr (by linarith)))
    _ ≤ (2 * C₀) * (eLpNorm g (ENNReal.ofReal p) volume).toReal + η := by
        have : (2 * C₀) * (η / (2 * C₀ + 1)) ≤ η := by
          rw [mul_div_assoc']
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        nlinarith

end

end LevyKS

end KS_Kry3

section KS_Uniq

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace LevyKS

open EthierKurtz

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

lemma Lam_time_shift (lam s : ℝ) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    Lam (lam + s) P X φ = Lam lam P X (fun z => Real.exp (-(s * z.1)) * φ z) := by
  unfold Lam
  congr 1; funext w; congr 1; funext t
  rw [show -((lam + s) * t) = -(lam * t) + -(s * t) by ring, Real.exp_add]
  ring

lemma Lam_congr_pos {lam : ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {φ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : ∀ z : ℝ × EuclideanSpace ℝ (Fin d), 0 < z.1 → φ z = ψ z) :
    Lam lam P X φ = Lam lam P X ψ := by
  unfold Lam
  congr 1; funext w
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [h (t, _) ht]

lemma eLpNorm_le_mul_of_le {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {pp : ℝ≥0∞} (h : ∀ z, |f z| ≤ c * g z) :
    eLpNorm f pp volume ≤ ENNReal.ofReal c * eLpNorm g pp volume := by
  have h1 : eLpNorm f pp volume ≤ eLpNorm (c • g) pp volume :=
    eLpNorm_mono_real (fun z => by rw [Real.norm_eq_abs]; simpa [smul_eq_mul] using h z)
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc] at h1
  exact h1

/-- The time-decaying, spatially localised profile. -/
noncomputable def Xi (R : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Set.Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t)) z.1 *
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) z.2

lemma Xi_nonneg (R : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : 0 ≤ Xi R z := by
  unfold Xi
  refine mul_nonneg ?_ ?_
  · exact Set.indicator_nonneg (fun t _ => (Real.exp_pos _).le) _
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma Xi_le_one (R : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : Xi R z ≤ 1 := by
  unfold Xi
  have h1 : (Set.Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t)) z.1 ≤ 1 := by
    by_cases h : z.1 ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h]
      exact Real.exp_le_one_iff.mpr (by have : (0:ℝ) < z.1 := h; linarith)
    · rw [Set.indicator_of_notMem h]; norm_num
  have h2 : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ => (1 : ℝ)) z.2
      ≤ 1 := by
    by_cases h : z.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]; norm_num
  have h3 : 0 ≤ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
      (fun _ => (1 : ℝ)) z.2 := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h3 zero_le_one
    _ = 1 := one_mul 1

lemma integrable_Xi (R : ℝ) : Integrable (Xi (d := d) R) := by
  have hf : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t))) := by
    have := integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
    refine (IntegrableOn.congr_fun this (fun t _ => by ring_nf) measurableSet_Ioi).integrable_indicator
      measurableSet_Ioi
  have hg : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator
      (fun _ => (1 : ℝ))) :=
    (integrableOn_const (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R)).ne
      ).integrable_indicator measurableSet_closedBall
  have := hf.mul_prod hg
  rw [← Measure.volume_eq_prod] at this
  exact this

lemma Xi_fin {p : ℝ} (hp : 1 ≤ p) (R : ℝ) :
    eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume ≠ ⊤ := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
  have hle : ∀ z, ‖Xi (d := d) R z‖ₑ ^ p ≤ ‖Xi (d := d) R z‖ₑ := by
    intro z
    refine ENNReal.rpow_le_self_of_le_one ?_ hp
    rw [Real.enorm_eq_ofReal (Xi_nonneg R z)]
    exact ENNReal.ofReal_le_one.2 (Xi_le_one R z)
  exact ne_top_of_le_ne_top (integrable_Xi R).2.ne (lintegral_mono hle)

section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}
  {a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}

/-- One step of the decay argument. -/
theorem uniq_step [NeZero d] (hc : CoefHyp a b ν M) {ε Mb Mw ρ R : ℝ}
    (hs : Small a b ν a₀ ε Mb Mw ρ R)
    {p C₁ C₂ C e : ℝ} (hp : 1 < p) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (he : 0 < e)
    (hJA : JAProp d a₀ p C₁ C₂ C e) {lam' : ℝ} (hlam' : 1 ≤ lam')
    (hsum : (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) * C₂ +
      (Mb + ε + Mw / (2 * w0 ρ)) * (C₁ / Real.sqrt (lam' + 1)) ≤ 1 / 2)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : SolvesLevyTypeMartingaleProblem a b ν μ Q Y) {c : ℝ} (hc0 : 0 ≤ c)
    (hprev : ∀ φ C', BM φ C' → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |Lam lam' P X φ - Lam lam' Q Y φ| ≤ c * (eLpNorm φ (ENNReal.ofReal p) volume).toReal) :
    ∀ φ C', BM φ C' → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |Lam (lam' + 1) P X φ - Lam (lam' + 1) Q Y φ| ≤
        (2 * (c * ((2 * Mw / w0 ρ) * (C * (lam' + 1) ^ (-e)) *
          (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal))) *
        (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
  set lam := lam' + 1 with hlamdef
  have hlam1 : 1 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hXm := hX.1
  have hYm := hY.1
  have hp1 : (1 : ℝ) ≤ p := hp.le
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hs.osc 0)
  have hMb : 0 ≤ Mb := (norm_nonneg _).trans (hs.bM 0)
  have hMw : 0 ≤ Mw := (integral_nonneg fun y => wt_nonneg y).trans (hs.wM 0)
  have hw := w0_pos hs.ρpos
  set γ := 2 * Mw / w0 ρ with hγ
  have hγ0 : 0 ≤ γ := by positivity
  set cR := (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal with hcR
  have hcR0 : 0 ≤ cR := ENNReal.toReal_nonneg
  have hle0 : 0 ≤ lam ^ (-e) := Real.rpow_nonneg hlam0.le _
  set C₀ := c * (γ * (C * lam ^ (-e)) * cR) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set F : (ℝ × EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun φ => Lam lam P X φ - Lam lam Q Y φ
    with hF
  have hsub : ∀ φ ψ C D, BM φ C → BM ψ D → F (fun z => φ z - ψ z) = F φ - F ψ := by
    intro φ ψ C D hφ hψ
    simp only [hF]
    rw [Lam_sub hlam0 hXm hφ hψ, Lam_sub hlam0 hYm hφ hψ]; ring
  set N := 2 * (C * (1 + 2 * Mw / w0 ρ)) with hN
  have hapr : ∀ φ C', BM φ C' → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |F φ| ≤ (2 * N) * (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
    intro φ C' hφ hfin
    have h1 := krylov hc hs hp hC₁ hC₂ hC he hJA hlam1 hsum hX hφ hfin
    have h2 := krylov hc hs hp hC₁ hC₂ hC he hJA hlam1 hsum hY hφ hfin
    calc |F φ| ≤ |Lam lam P X φ| + |Lam lam Q Y φ| := abs_sub _ _
      _ ≤ _ := by linarith
  have hstep : ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ g₀ B, BM g₀ B ∧ 2 * eLpNorm g₀ (ENNReal.ofReal p) volume ≤
          eLpNorm h (ENNReal.ofReal p) volume ∧
        |F h| ≤ C₀ * (eLpNorm h (ENNReal.ofReal p) volume).toReal + |F g₀| := by
    intro h hh hhc
    obtain ⟨u, H, B, hpot, hU, hD1, hD2⟩ := pot_of_JA hC hJA hlam1 hh hhc
    have hu := hpot.good
    obtain ⟨Bh, hBh⟩ := hh.continuous.bounded_above_of_compact_support hhc
    have hhBM : BM h Bh := ⟨hh.continuous.measurable, fun z => by
      simpa [Real.norm_eq_abs] using hBh z⟩
    set Nh := (eLpNorm h (ENNReal.ofReal p) volume).toReal with hNh
    have hNh0 : 0 ≤ Nh := ENNReal.toReal_nonneg
    set B₀ := C * lam ^ (-e) * Nh with hB₀
    have hB₀0 : 0 ≤ B₀ := by positivity
    have hα0 : 0 ≤ ((d : ℝ) ^ 2 / 2) * ε + 2 * ε := by positivity
    have hβ0 : 0 ≤ Mb + ε + Mw / (2 * w0 ρ) := by positivity
    have hKb : BM (Kb ν ρ u 0) ((2 * B₀ / w0 ρ) * Mw) :=
      ⟨measurable_Kb hc hu hs.ρpos 0, abs_Kb_le hc hU hs.ρpos hs.wM 0⟩
    have hKs : BM (fun z => Kf a b ν a₀ u 0 z - Kb ν ρ u 0 z)
        (Kg d M B + ((d : ℝ) ^ 2 / 2) * ‖a₀‖ * B + (2 * B₀ / w0 ρ) * Mw) :=
      ⟨(measurable_Kf hc hu 0).sub (measurable_Kb hc hu hs.ρpos 0), fun z =>
        (abs_sub _ _).trans (add_le_add (abs_Kf_le hc hu 0 z)
          (abs_Kb_le hc hU hs.ρpos hs.wM 0 z))⟩
    refine ⟨fun z => Kf a b ν a₀ u 0 z - Kb ν ρ u 0 z, _, hKs, ?_, ?_⟩
    · -- smallness of the small-jump part
      have hg := g0_Lp hα0 hβ0 (by positivity) hC₂ (ENNReal.one_le_ofReal.2 hp1) hpot hD1 hD2
        (by simpa [hlamdef] using hsum)
      refine le_trans ?_ hg
      gcongr 2 * ?_
      refine eLpNorm_mono fun z => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (g0_nonneg hα0 hβ0 hpot z)]
      have := abs_Kf_sub_Kb_le hc hpot hs.osc hs.bM hs.wM hs.ρpos hs.ρle hs.small 0 z
      simpa [g0] using this
    · -- the resolvent identity for both processes
      have eX := lam_shift_identity hc hX hlam0 hpot hhBM 0
      have eY := lam_shift_identity hc hY hlam0 hpot hhBM 0
      have hsh : shiftf h 0 = h := by funext z; simp [shiftf]
      rw [hsh] at eX eY
      have hint : ∫ w, u (0, X 0 w + 0) ∂P = ∫ w, u (0, Y 0 w + 0) ∂Q := by
        simp only [add_zero]
        have hu0 : Continuous (fun x => u (0, x)) := (hu.slice_smooth 0).continuous
        have hX0 : AEMeasurable (X 0) P :=
          (hXm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        have hY0 : AEMeasurable (Y 0) Q :=
          (hYm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        rw [← integral_map hX0 hu0.aestronglyMeasurable,
          ← integral_map hY0 hu0.aestronglyMeasurable, hX.2.1, hY.2.1]
      have hKfX : Lam lam P X (Kf a b ν a₀ u 0) =
          Lam lam P X (fun z => Kf a b ν a₀ u 0 z - Kb ν ρ u 0 z) + Lam lam P X (Kb ν ρ u 0) := by
        rw [← Lam_add hlam0 hXm hKs hKb]; congr 1; funext z; ring
      have hKfY : Lam lam Q Y (Kf a b ν a₀ u 0) =
          Lam lam Q Y (fun z => Kf a b ν a₀ u 0 z - Kb ν ρ u 0 z) + Lam lam Q Y (Kb ν ρ u 0) := by
        rw [← Lam_add hlam0 hYm hKs hKb]; congr 1; funext z; ring
      have hFh : F h = F (fun z => Kf a b ν a₀ u 0 z - Kb ν ρ u 0 z) + F (Kb ν ρ u 0) := by
        simp only [hF]
        rw [eX, eY, hint, hKfX, hKfY]; ring
      -- the big-jump part, through the previous level
      set ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
        (Set.Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t)) z.1 * Kb ν ρ u 0 z with hψ
      have hψeq : ∀ (P' : Measure Ω) (X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
          Lam lam P' X' (Kb ν ρ u 0) = Lam lam' P' X' ψ := by
        intro P' X'
        rw [hlamdef, Lam_time_shift]
        refine Lam_congr_pos (fun z hz => ?_)
        simp only [hψ, Set.indicator_of_mem (show z.1 ∈ Set.Ioi (0 : ℝ) from hz), one_mul]
      have hψeq' : ∀ (P' : Measure Ω') (X' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
          Lam lam P' X' (Kb ν ρ u 0) = Lam lam' P' X' ψ := by
        intro P' X'
        rw [hlamdef, Lam_time_shift]
        refine Lam_congr_pos (fun z hz => ?_)
        simp only [hψ, Set.indicator_of_mem (show z.1 ∈ Set.Ioi (0 : ℝ) from hz), one_mul]
      have hind : ∀ t : ℝ, 0 ≤ (Set.Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t)) t ∧
          (Set.Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t)) t ≤ 1 := by
        intro t
        by_cases h : t ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem h]
          exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by have : (0:ℝ) < t := h; linarith)⟩
        · rw [Set.indicator_of_notMem h]; norm_num
      have hψBM : BM ψ ((2 * B₀ / w0 ρ) * Mw) := by
        refine ⟨?_, fun z => ?_⟩
        · exact (((measurable_neg.exp).indicator measurableSet_Ioi).comp measurable_fst).mul
            hKb.meas
        · simp only [hψ]
          rw [abs_mul, abs_of_nonneg (hind z.1).1]
          calc _ ≤ 1 * ((2 * B₀ / w0 ρ) * Mw) :=
                mul_le_mul (hind z.1).2 (hKb.bound z) (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
      have hψle : ∀ z, |ψ z| ≤ (γ * B₀) * Xi R z := by
        intro z
        simp only [hψ, Xi]
        rw [abs_mul, abs_of_nonneg (hind z.1).1]
        by_cases hz : z.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
        · rw [Set.indicator_of_mem hz, mul_one]
          have := abs_Kb_le hc hU hs.ρpos hs.wM 0 z
          have e : (2 * B₀ / w0 ρ) * Mw = γ * B₀ := by rw [hγ]; ring
          rw [e] at this
          calc _ ≤ (Set.Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t)) z.1 * (γ * B₀) :=
                mul_le_mul_of_nonneg_left this (hind z.1).1
            _ = _ := by ring
        · rw [Set.indicator_of_notMem hz, mul_zero, mul_zero]
          have hR : R < ‖z.2‖ := by
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact hz
          rw [Kb_eq_zero hs.supp ρ 0 hR, abs_zero, mul_zero]
      have hψn : eLpNorm ψ (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (γ * B₀) * eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume :=
        eLpNorm_le_mul_of_le (by positivity) hψle
      have hXifin := Xi_fin (d := d) hp1 R
      have hψfin : eLpNorm ψ (ENNReal.ofReal p) volume ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXifin) hψn
      have hψr : (eLpNorm ψ (ENNReal.ofReal p) volume).toReal ≤ γ * B₀ * cR := by
        have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXifin) hψn
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      have hFb : |F (Kb ν ρ u 0)| ≤ C₀ * Nh := by
        simp only [hF]
        rw [hψeq, hψeq']
        refine (hprev ψ _ hψBM hψfin).trans ?_
        calc c * (eLpNorm ψ (ENNReal.ofReal p) volume).toReal ≤ c * (γ * B₀ * cR) :=
              mul_le_mul_of_nonneg_left hψr hc0
          _ = C₀ * Nh := by rw [hC₀, hB₀]; ring
      rw [hFh]
      calc _ ≤ |F (fun z => Kf a b ν a₀ u 0 z - Kb ν ρ u 0 z)| + |F (Kb ν ρ u 0)| := abs_add_le _ _
        _ ≤ _ := by linarith
  have hfinal := iterate_bound hp1 F hsub hC₀0 hstep (by positivity) hapr
  intro φ C' hφ hfin
  exact hfinal φ C' hφ hfin


/-- Geometric decay of the difference of the resolvents. -/
theorem uniq_decay [NeZero d] (hc : CoefHyp a b ν M) {ε Mb Mw ρ R : ℝ}
    (hs : Small a b ν a₀ ε Mb Mw ρ R)
    {p C₁ C₂ C e : ℝ} (hp : 1 < p) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (he : 0 < e)
    (hJA : JAProp d a₀ p C₁ C₂ C e) {lam₁ : ℝ} (hlam₁ : 1 ≤ lam₁)
    (hsum : ∀ lam, lam₁ ≤ lam → (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) * C₂ +
      (Mb + ε + Mw / (2 * w0 ρ)) * (C₁ / Real.sqrt lam) ≤ 1 / 2)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : SolvesLevyTypeMartingaleProblem a b ν μ Q Y) (n : ℕ) :
    ∀ φ C', BM φ C' → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      |Lam (lam₁ + n) P X φ - Lam (lam₁ + n) Q Y φ| ≤
        (2 * (2 * (C * (1 + 2 * Mw / w0 ρ)))) *
          (2 * ((2 * Mw / w0 ρ) * (C * lam₁ ^ (-e)) *
            (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal)) ^ n *
        (eLpNorm φ (ENNReal.ofReal p) volume).toReal := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hs.osc 0)
  have hMw : 0 ≤ Mw := (integral_nonneg fun y => wt_nonneg y).trans (hs.wM 0)
  have hw := w0_pos hs.ρpos
  have hcR0 : 0 ≤ (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal := ENNReal.toReal_nonneg
  have hθ0 : 0 ≤ 2 * ((2 * Mw / w0 ρ) * (C * lam₁ ^ (-e)) *
      (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal) := by
    have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ lam₁) (-e); positivity
  induction n with
  | zero =>
    intro φ C' hφ hfin
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one]
    have h1 := krylov hc hs hp hC₁ hC₂ hC he hJA hlam₁ (hsum lam₁ le_rfl) hX hφ hfin
    have h2 := krylov hc hs hp hC₁ hC₂ hC he hJA hlam₁ (hsum lam₁ le_rfl) hY hφ hfin
    calc _ ≤ |Lam lam₁ P X φ| + |Lam lam₁ Q Y φ| := abs_sub _ _
      _ ≤ _ := by linarith
  | succ n ih =>
    intro φ C' hφ hfin
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hl' : 1 ≤ lam₁ + n := by linarith
    have hK0 : 0 ≤ 2 * (2 * (C * (1 + 2 * Mw / w0 ρ))) := by positivity
    have key := uniq_step hc hs hp hC₁ hC₂ hC he hJA hl'
      (hsum _ (by linarith)) hX hY (by positivity) ih φ C' hφ hfin
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, ← add_assoc]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
    have hrp : (lam₁ + n + 1) ^ (-e) ≤ lam₁ ^ (-e) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    rw [pow_succ]
    have hγ : 0 ≤ 2 * Mw / w0 ρ := by positivity
    have hpow : 0 ≤ (2 * ((2 * Mw / w0 ρ) * (C * lam₁ ^ (-e)) *
            (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal)) ^ n := pow_nonneg hθ0 n
    have : (2 * Mw / w0 ρ) * (C * (lam₁ + n + 1) ^ (-e)) *
        (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal ≤
        (2 * Mw / w0 ρ) * (C * lam₁ ^ (-e)) *
        (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal := by gcongr
    have hc0 : 0 ≤ 2 * (2 * (C * (1 + 2 * Mw / w0 ρ))) *
        (2 * ((2 * Mw / w0 ρ) * (C * lam₁ ^ (-e)) *
            (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal)) ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hc0]

/-- Equality of the resolvents on functions vanishing after time `T`. -/
theorem uniq_zero [NeZero d] (hc : CoefHyp a b ν M) {ε Mb Mw ρ R : ℝ}
    (hs : Small a b ν a₀ ε Mb Mw ρ R)
    {p C₁ C₂ C e : ℝ} (hp : 1 < p) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (he : 0 < e)
    (hJA : JAProp d a₀ p C₁ C₂ C e) {lam₁ : ℝ} (hlam₁ : 1 ≤ lam₁)
    (hsum : ∀ lam, lam₁ ≤ lam → (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) * C₂ +
      (Mb + ε + Mw / (2 * w0 ρ)) * (C₁ / Real.sqrt lam) ≤ 1 / 2) {T : ℝ}
    (hθ : 2 * ((2 * Mw / w0 ρ) * (C * lam₁ ^ (-e)) *
            (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal) * Real.exp T ≤ 1 / 2)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : SolvesLevyTypeMartingaleProblem a b ν μ Q Y)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (C' : ℝ) (hφ : BM φ C')
    (hfin : eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤) (hT : ∀ z, T < z.1 → φ z = 0) :
    Lam lam₁ P X φ = Lam lam₁ Q Y φ := by
  set K₀ := 2 * (2 * (C * (1 + 2 * Mw / w0 ρ))) with hK₀
  set θ := 2 * ((2 * Mw / w0 ρ) * (C * lam₁ ^ (-e)) *
            (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal) with hθdef
  set Nφ := (eLpNorm φ (ENNReal.ofReal p) volume).toReal with hNφ
  have hMw : 0 ≤ Mw := (integral_nonneg fun y => wt_nonneg y).trans (hs.wM 0)
  have hw := w0_pos hs.ρpos
  have hK0 : 0 ≤ K₀ := by positivity
  have hcR0 : 0 ≤ (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal := ENNReal.toReal_nonneg
  have hθ0 : 0 ≤ θ := by
    have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ lam₁) (-e); positivity
  have hNφ0 : 0 ≤ Nφ := ENNReal.toReal_nonneg
  have hbound : ∀ n : ℕ, |Lam lam₁ P X φ - Lam lam₁ Q Y φ| ≤ K₀ * Nφ * (1 / 2) ^ n := by
    intro n
    set ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => Real.exp (-(-(n : ℝ) * z.1)) * φ z
      with hψ
    have hψle : ∀ z, |ψ z| ≤ Real.exp (n * T) * |φ z| := by
      intro z
      simp only [hψ]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      by_cases hz : T < z.1
      · rw [hT z hz, abs_zero, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine Real.exp_le_exp.2 ?_
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [not_lt.1 hz]
    have hψBM : BM ψ (Real.exp (n * T) * C') := by
      refine ⟨(((measurable_fst.const_mul _).neg).exp).mul hφ.meas, fun z => ?_⟩
      · exact (hψle z).trans (mul_le_mul_of_nonneg_left (hφ.bound z) (Real.exp_pos _).le)
    have hψn : eLpNorm ψ (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (Real.exp (n * T)) * eLpNorm φ (ENNReal.ofReal p) volume := by
      have h1 : eLpNorm ψ (ENNReal.ofReal p) volume ≤
          eLpNorm (Real.exp (n * T) • φ) (ENNReal.ofReal p) volume :=
        eLpNorm_mono fun z => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul]
          refine (hψle z).trans_eq ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos (n * T))]
      rwa [eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.exp_pos _).le] at h1
    have hψfin : eLpNorm ψ (ENNReal.ofReal p) volume ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hψn
    have hψr : (eLpNorm ψ (ENNReal.ofReal p) volume).toReal ≤ Real.exp (n * T) * Nφ := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hψn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    have hd := uniq_decay hc hs hp hC₁ hC₂ hC he hJA hlam₁ hsum hX hY n ψ _ hψBM hψfin
    have eX : Lam lam₁ P X φ = Lam (lam₁ + n) P X ψ := by
      have := Lam_time_shift (lam₁ + n) (-(n : ℝ)) P X φ
      rw [show lam₁ + (n : ℝ) + -(n : ℝ) = lam₁ by ring] at this
      exact this
    have eY : Lam lam₁ Q Y φ = Lam (lam₁ + n) Q Y ψ := by
      have := Lam_time_shift (lam₁ + n) (-(n : ℝ)) Q Y φ
      rw [show lam₁ + (n : ℝ) + -(n : ℝ) = lam₁ by ring] at this
      exact this
    rw [eX, eY]
    refine hd.trans ?_
    have hpow : θ ^ n * Real.exp (n * T) ≤ (1 / 2) ^ n := by
      rw [show Real.exp (n * T) = Real.exp T ^ n by rw [← Real.exp_nat_mul]]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hθ n
    calc K₀ * θ ^ n * (eLpNorm ψ (ENNReal.ofReal p) volume).toReal
        ≤ K₀ * θ ^ n * (Real.exp (n * T) * Nφ) :=
          mul_le_mul_of_nonneg_left hψr (by positivity)
      _ = K₀ * Nφ * (θ ^ n * Real.exp (n * T)) := by ring
      _ ≤ K₀ * Nφ * (1 / 2) ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hlim : Tendsto (fun n : ℕ => K₀ * Nφ * (1 / 2 : ℝ) ^ n) atTop (𝓝 (K₀ * Nφ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at hlim
  have h0 : |Lam lam₁ P X φ - Lam lam₁ Q Y φ| ≤ 0 := ge_of_tendsto' hlim hbound
  have := abs_nonpos_iff.1 h0
  linarith

end

end LevyKS

end KS_Uniq

section KS_Marg

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace LevyKS

open EthierKurtz

variable {d : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

lemma Lam_indicator {lam : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {s : ℝ} (hs : 0 ≤ s) :
    Lam lam P X (fun z => (Set.Ioc 0 s).indicator 1 z.1 * f z.2) =
      ∫ t in (0 : ℝ)..s, Real.exp (-(lam * t)) * ∫ w, f (X t.toNNReal w) ∂P := by
  unfold Lam
  have hin : ∀ w, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) *
      ((Set.Ioc 0 s).indicator 1 t * f (X t.toNNReal w)) =
      ∫ t in Set.Ioc 0 s, Real.exp (-(lam * t)) * f (X t.toNNReal w) := by
    intro w
    have e : (fun t => Real.exp (-(lam * t)) * ((Set.Ioc 0 s).indicator 1 t * f (X t.toNNReal w))) =
        (Set.Ioc 0 s).indicator (fun t => Real.exp (-(lam * t)) * f (X t.toNNReal w)) := by
      funext t
      by_cases ht : t ∈ Set.Ioc 0 s <;> simp [ht]
    rw [e, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self]
  simp_rw [hin]
  have hmeas : Measurable (fun q : Ω × ℝ => Real.exp (-(lam * q.2)) * f (X q.2.toNNReal q.1)) :=
    (Real.measurable_exp.comp ((measurable_const.mul measurable_snd).neg)).mul
      (hf.comp (hXm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)))
  have hint : Integrable (Function.uncurry fun (w : Ω) (t : ℝ) =>
      Real.exp (-(lam * t)) * f (X t.toNNReal w)) (P.prod (volume.restrict (Set.Ioc 0 s))) := by
    have hg : Integrable (fun t : ℝ => Real.exp (-(lam * t))) (volume.restrict (Set.Ioc 0 s)) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    have hprod := (integrable_const (μ := P) B).mul_prod hg
    refine hprod.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _) (Real.exp_pos _).le
  rw [integral_integral_swap hint, intervalIntegral.integral_of_le hs]
  congr 1; funext t
  exact integral_const_mul _ _

section
variable {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))} {M : ℝ}

lemma smooth_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : ∃ B, ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B := by
  obtain ⟨B0, hB0⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨B1, hB1⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hfc.fderiv (𝕜 := ℝ))
  have hf2 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  obtain ⟨B2, hB2⟩ := (hf2.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hfc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  refine ⟨max B0 (max B1 B2), fun x => ⟨?_, ?_, ?_⟩⟩
  · have := hB0 x; rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · exact (hB1 x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB2 x).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma continuous_marg (hc : CoefHyp a b ν M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B ∧ ‖fderiv ℝ f x‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B) :
    Continuous (fun t : ℝ => ∫ w, f (X t.toNNReal w) ∂P) := by
  set g := fun t : ℝ => ∫ w, f (X t.toNNReal w) ∂P with hg
  set K := Kg d M B with hK
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have hK0 : 0 ≤ K := by have := hc.M_nonneg; simp only [hK]; unfold Kg; positivity
  have hmax : ∀ t : ℝ, g t = g (max t 0) := by
    intro t; simp only [hg]
    congr 2; funext w; congr 2
    rcases le_total t 0 with h | h
    · rw [max_eq_right h, Real.toNNReal_of_nonpos h, Real.toNNReal_zero]
    · rw [max_eq_left h]
  have hle : ∀ s t : ℝ, s ≤ t → |g t - g s| ≤ K * (t - s) := by
    intro s t hst
    rw [hmax t, hmax s]
    have h1 := lip_real hc hX hf hB (le_max_right s 0) (max_le_max hst le_rfl)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK0)
    rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht
    · rw [max_eq_right hs, max_eq_right ht]; linarith
    · rw [max_eq_right hs, max_eq_left ht]; linarith
    · rw [max_eq_left hs, max_eq_right ht]; linarith
    · rw [max_eq_left hs, max_eq_left ht]
  have hL : LipschitzWith (Real.toNNReal K) g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK0]
    rcases le_total y x with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]; exact hle y x h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x)]
      exact hle x y h
  exact hL.continuous

/-- Equality of marginals at times below `T`, for smooth compactly supported test functions. -/
lemma marg_smooth (hc : CoefHyp a b ν M) {lam p T : ℝ} (hp : 0 < p) (hT : 0 < T)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : SolvesLevyTypeMartingaleProblem a b ν μ P X)
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : SolvesLevyTypeMartingaleProblem a b ν μ Q Y)
    (hΔ : ∀ φ C, BM φ C → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      (∀ z, T < z.1 → φ z = 0) → Lam lam P X φ = Lam lam Q Y φ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (t : ℝ≥0) (ht : (t : ℝ) < T) : ∫ w, f (X t w) ∂P = ∫ w, f (Y t w) ∂Q := by
  obtain ⟨B, hBB⟩ := smooth_bounds hf hfc
  have hB' : ∀ x, |f x| ≤ B := fun x => (hBB x).1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 0)
  have hXm := hX.1
  have hYm := hY.1
  have hX0 : AEMeasurable (X 0) P := (hXm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hY0 : AEMeasurable (Y 0) Q := (hYm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have e0 : ∫ w, f (X 0 w) ∂P = ∫ w, f (Y 0 w) ∂Q := by
    rw [← integral_map hX0 hf.continuous.aestronglyMeasurable,
      ← integral_map hY0 hf.continuous.aestronglyMeasurable, hX.2.1, hY.2.1]
  set F : ℝ → ℝ := fun t => ∫ w, f (X t.toNNReal w) ∂P - ∫ w, f (Y t.toNNReal w) ∂Q with hF
  have hFc : Continuous F := (continuous_marg hc hX hf hBB).sub (continuous_marg hc hY hf hBB)
  have hGc : Continuous (fun t => Real.exp (-(lam * t)) * F t) := by fun_prop
  have hG : ∀ s, 0 ≤ s → s ≤ T → ∫ t in (0 : ℝ)..s, Real.exp (-(lam * t)) * F t = 0 := by
    intro s hs hsT
    set φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => (Set.Ioc 0 s).indicator 1 z.1 * f z.2
      with hφ
    have hφBM : BM φ B := by
      refine ⟨(measurable_const.indicator measurableSet_Ioc).comp measurable_fst |>.mul
        (hf.continuous.measurable.comp measurable_snd), fun z => ?_⟩
      simp only [hφ]
      by_cases hz : z.1 ∈ Set.Ioc 0 s <;> simp [hz, hB', hB0]
    have hφfin : eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ := by
      have htop : MemLp φ ⊤ volume := memLp_top_of_bound hφBM.meas.aestronglyMeasurable B
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hφBM.bound z)
      have hsupp : ∀ z, z ∉ Set.Ioc 0 s ×ˢ tsupport f → φ z = 0 := by
        intro z hz
        simp only [Set.mem_prod, not_and_or] at hz
        rcases hz with hz | hz
        · simp [hφ, hz]
        · simp [hφ, image_eq_zero_of_notMem_tsupport hz]
      have hvol : volume (Set.Ioc (0 : ℝ) s ×ˢ tsupport f) ≠ ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_ne_top (by simp) hfc.isCompact.measure_lt_top.ne
      exact (htop.mono_exponent_of_measure_support_ne_top hsupp hvol le_top).eLpNorm_lt_top.ne
    have hφT : ∀ z : ℝ × EuclideanSpace ℝ (Fin d), T < z.1 → φ z = 0 := by
      intro z hz
      have : z.1 ∉ Set.Ioc 0 s := fun h => by linarith [h.2]
      simp [hφ, this]
    have := hΔ φ B hφBM hφfin hφT
    rw [hφ, Lam_indicator hXm hf.continuous.measurable hB' hs,
      Lam_indicator hYm hf.continuous.measurable hB' hs] at this
    have hi1 : IntervalIntegrable (fun t => Real.exp (-(lam * t)) * ∫ w, f (X t.toNNReal w) ∂P)
        volume 0 s := ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-(lam * t)))).mul
          (continuous_marg hc hX hf hBB)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => Real.exp (-(lam * t)) * ∫ w, f (Y t.toNNReal w) ∂Q)
        volume 0 s := ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-(lam * t)))).mul
          (continuous_marg hc hY hf hBB)).intervalIntegrable _ _
    have e : (fun t => Real.exp (-(lam * t)) * F t) = fun t =>
        Real.exp (-(lam * t)) * ∫ w, f (X t.toNNReal w) ∂P -
          Real.exp (-(lam * t)) * ∫ w, f (Y t.toNNReal w) ∂Q := by
      funext t; simp only [hF]; ring
    rw [e, intervalIntegral.integral_sub hi1 hi2, this, sub_self]
  have hFz : ∀ t : ℝ, 0 < t → t < T → F t = 0 := by
    intro t ht htT
    have hd := intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 t)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt
    have hev : (fun u => ∫ x in (0 : ℝ)..u, Real.exp (-(lam * x)) * F x) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds ht htT] with u hu
      exact hG u (le_of_lt hu.1) (le_of_lt hu.2)
    have hd0 : HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, Real.exp (-(lam * x)) * F x) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    have := hd.unique hd0
    exact (mul_eq_zero.1 this).resolve_left (Real.exp_pos _).ne'
  rcases eq_or_ne t 0 with rfl | ht0
  · exact e0
  · have htpos : (0 : ℝ) < t := by positivity
    have := hFz t htpos ht
    simp only [hF, Real.toNNReal_coe] at this
    linarith

/-- Extension from smooth to continuous compactly supported test functions. -/
lemma marg_cpt [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Z : Ω → EuclideanSpace ℝ (Fin d)} {W : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : Measurable Z) (hW : Measurable W)
    (h : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ w, f (Z w) ∂P = ∫ w, f (W w) ∂Q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ w, f (Z w) ∂P = ∫ w, f (W w) ∂Q := by
  obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hfc
  set fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n =>
    convolution (moll (d := d) n) f (ContinuousLinearMap.lsmul ℝ ℝ) volume with hfn
  have hsm : ∀ n, ContDiff ℝ ∞ (fn n) := fun n =>
    ((mollBump (d := d) n).hasCompactSupport_normed).contDiff_convolution_left _
      (mollBump (d := d) n).contDiff_normed hf.locallyIntegrable
  have hcs : ∀ n, HasCompactSupport (fn n) := fun n =>
    ((mollBump (d := d) n).hasCompactSupport_normed).convolution _ hfc
  have hbd : ∀ n x, ‖fn n x‖ ≤ B := by
    intro n x
    simp only [hfn]
    rw [convolution_lsmul]
    calc ‖∫ t, moll (d := d) n t • f (x - t)‖ ≤ ∫ t, moll (d := d) n t * B := by
          refine norm_integral_le_of_norm_le ((moll_integrable n).mul_const B)
            (Eventually.of_forall fun t => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (moll_nonneg n t)]
          exact mul_le_mul_of_nonneg_left (hB _) (moll_nonneg n t)
      _ = B := by rw [integral_mul_const, moll_integral, one_mul]
  have hrad : Tendsto (fun n : ℕ => (mollBump (d := d) n).rOut) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine this.congr fun n => ?_
    simp [mollBump, one_div]
  have hpt : ∀ x, Tendsto (fun n => fn n x) atTop (𝓝 (f x)) := fun x =>
    ContDiffBump.convolution_tendsto_right_of_continuous hrad hf x
  have hlimP : Tendsto (fun n => ∫ w, fn n (Z w) ∂P) atTop (𝓝 (∫ w, f (Z w) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun w => hbd n _)
      (Eventually.of_forall fun w => hpt _)
    exact ((hsm n).continuous.measurable.comp hZ).aestronglyMeasurable
  have hlimQ : Tendsto (fun n => ∫ w, fn n (W w) ∂Q) atTop (𝓝 (∫ w, f (W w) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun w => hbd n _)
      (Eventually.of_forall fun w => hpt _)
    exact ((hsm n).continuous.measurable.comp hW).aestronglyMeasurable
  refine tendsto_nhds_unique hlimP ?_
  refine hlimQ.congr fun n => ?_
  exact (h _ (hsm n) (hcs n)).symm

lemma tendsto_cut_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZ : Measurable Z) (f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ w, f (Z w) * cut n (Z w) ∂P) atTop (𝓝 (∫ w, f (Z w) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun w => ?_)
    (Eventually.of_forall fun w => ?_)
  · exact ((f.continuous.mul (contDiff_cut n).continuous).measurable.comp hZ).aestronglyMeasurable
  · rw [norm_mul]
    calc ‖f (Z w)‖ * ‖cut n (Z w)‖ ≤ ‖f‖ * 1 := by
          gcongr
          · exact f.norm_coe_le_norm _
          · rw [Real.norm_eq_abs, abs_of_nonneg (cut_nonneg n _)]; exact cut_le_one n _
      _ = ‖f‖ := mul_one _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [cut_eventually_eq (Z w)] with n hn
    rw [hn.eq_of_nhds, mul_one]

lemma map_eq_of_cpt {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Z : Ω → EuclideanSpace ℝ (Fin d)} {W : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : Measurable Z) (hW : Measurable W)
    (h : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
      ∫ w, f (Z w) ∂P = ∫ w, f (W w) ∂Q) :
    Measure.map Z P = Measure.map W Q := by
  have : IsProbabilityMeasure (Measure.map Z P) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  have : IsProbabilityMeasure (Measure.map W Q) := Measure.isProbabilityMeasure_map hW.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hW.aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_nhds_unique (tendsto_cut_integral (P := P) hZ f) ?_
  refine (tendsto_cut_integral (P := Q) hW f).congr fun n => ?_
  exact (h (fun x => f x * cut n x) (f.continuous.mul (contDiff_cut n).continuous)
    (hasCompactSupport_cut n).mul_left).symm

end

end LevyKS

end KS_Marg


open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff

open LevyKS in
theorem solution (d : ℕ) [NeZero d]
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 < c)
    (hsym₀ : ∀ u v, inner ℝ (a₀ u) v = inner ℝ u (a₀ v))
    (hell₀ : ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (a₀ u)) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))),
      Measurable a → Measurable b → (∃ M : ℝ, ∀ z, ‖b z‖ ≤ M) →
      (∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v)) →
      (∀ z, ‖a z - a₀‖ ≤ ε) →
      (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z)) →
      (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
        Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
        ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M) →
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ z, ∫ y in Metric.closedBall 0 ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) ≤ ε) →
      (∃ R : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), R < ‖x‖ → ν (t, x) = 0) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
      ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
        letI : MeasurableSpace Ω₁ := m₁
        ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
          ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
            EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁ →
            ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
              letI : MeasurableSpace Ω₂ := m₂
              ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                  EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂ →
                  ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ := by
  obtain ⟨p, hp, C₁, C₂, hC₁, hC₂, C, e, hC, he, hJA0⟩ :=
    EthierKurtz.levy_potential_estimates d a₀ c hc hsym₀ hell₀
  have hJA : JAProp d a₀ p C₁ C₂ C e := hJA0
  set ε : ℝ := 1 / (4 * (((d : ℝ) ^ 2 / 2 + 2) * C₂ + 1)) with hεdef
  have hden : 0 < 4 * (((d : ℝ) ^ 2 / 2 + 2) * C₂ + 1) := by positivity
  have hε : 0 < ε := by positivity
  have hεC : (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) * C₂ ≤ 1 / 4 := by
    have e1 : (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) * C₂ = ε * (((d : ℝ) ^ 2 / 2 + 2) * C₂) := by ring
    have e2 : ε * (4 * (((d : ℝ) ^ 2 / 2 + 2) * C₂ + 1)) = 1 := by
      rw [hεdef]; field_simp
    rw [e1]; nlinarith
  refine ⟨ε, hε, ?_⟩
  intro a b ν ha hb ⟨Mb, hMb⟩ _hsym hosc hfin hΓ ⟨ρ, hρ, hsmall⟩ ⟨R, hR⟩ μ _ Ω₁ m₁ P₁ _ X₁ hX₁
    Ω₂ m₂ P₂ _ X₂ hX₂ t
  -- constants from the hypotheses
  obtain ⟨hmeasU, Mw0, hMw0⟩ := hΓ Set.univ MeasurableSet.univ
  have hwM : ∀ q, ∫ y, wt y ∂(ν q) ≤ Mw0 := by
    intro q
    have := hMw0 q
    rw [Measure.restrict_univ] at this
    exact (le_abs_self _).trans this
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0)
  have hMw00 : 0 ≤ Mw0 := (integral_nonneg fun y => wt_nonneg y).trans (hwM 0)
  set ρ' := min ρ 1 with hρ'
  have hρ'pos : 0 < ρ' := lt_min hρ one_pos
  have hsmall' : ∀ q, ∫ y in Metric.closedBall 0 ρ', wt y ∂(ν q) ≤ ε := by
    intro q
    refine le_trans ?_ (hsmall q)
    refine setIntegral_mono_set ((hfin q).integrableOn) (Eventually.of_forall fun y => wt_nonneg y)
      (Metric.closedBall_subset_closedBall (min_le_left ρ 1)).eventuallyLE
  set M := max (‖a₀‖ + ε) (max Mb Mw0) with hM
  have hcoef : CoefHyp a b ν M := by
    refine ⟨ha, hb, fun z => ⟨?_, ?_⟩, ⟨hfin, fun Γ hΓm => (hΓ Γ hΓm).1, ⟨Mw0, hwM⟩⟩, fun z => ?_⟩
    · calc ‖a z‖ = ‖(a z - a₀) + a₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖a z - a₀‖ + ‖a₀‖ := norm_add_le _ _
        _ ≤ ‖a₀‖ + ε := by linarith [hosc z]
        _ ≤ M := le_max_left _ _
    · exact (hMb z).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hwM z).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS : Small a b ν a₀ ε Mb Mw0 ρ' R :=
    ⟨hosc, hMb, hwM, hρ'pos, min_le_right _ _, hsmall', hR⟩
  -- the threshold for the Krylov estimate
  have hw := w0_pos hρ'pos
  set β := Mb + ε + Mw0 / (2 * w0 ρ') with hβ
  have hβ0 : 0 ≤ β := by positivity
  set lam₀ := max 1 ((4 * β * C₁) ^ 2) with hlam₀
  have hsum : ∀ lam, lam₀ ≤ lam → (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) * C₂ +
      (Mb + ε + Mw0 / (2 * w0 ρ')) * (C₁ / Real.sqrt lam) ≤ 1 / 2 := by
    intro lam hlam
    have hl1 : 1 ≤ lam := (le_max_left _ _).trans hlam
    have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.2 (by linarith)
    have h4 : 4 * β * C₁ ≤ Real.sqrt lam :=
      Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hlam)
    have : β * (C₁ / Real.sqrt lam) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hsq]; linarith
    rw [← hβ]; linarith
  -- the decay threshold for horizon T = t + 1
  set T : ℝ := (t : ℝ) + 1 with hT
  have hT0 : 0 < T := by positivity
  set K' := 2 * ((2 * Mw0 / w0 ρ') * C *
    (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal) * Real.exp T with hK'
  have hev : ∀ᶠ x in atTop, K' * x ^ (-e) ≤ 1 / 2 := by
    have h := ((tendsto_rpow_neg_atTop he).const_mul K')
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨lam₁, hlam₁a, hlam₁b⟩ := (hev.and (eventually_ge_atTop lam₀)).exists
  have hlam₁ : 1 ≤ lam₁ := (le_max_left _ _).trans hlam₁b
  have hθ : 2 * ((2 * Mw0 / w0 ρ') * (C * lam₁ ^ (-e)) *
      (eLpNorm (Xi (d := d) R) (ENNReal.ofReal p) volume).toReal) * Real.exp T ≤ 1 / 2 := by
    refine le_trans (le_of_eq ?_) hlam₁a
    rw [hK']; ring
  have hsum₁ : ∀ lam, lam₁ ≤ lam → (((d : ℝ) ^ 2 / 2) * ε + 2 * ε) * C₂ +
      (Mb + ε + Mw0 / (2 * w0 ρ')) * (C₁ / Real.sqrt lam) ≤ 1 / 2 :=
    fun lam hl => hsum lam (hlam₁b.trans hl)
  have hΔ : ∀ φ C', BM φ C' → eLpNorm φ (ENNReal.ofReal p) volume ≠ ⊤ →
      (∀ z, T < z.1 → φ z = 0) → Lam lam₁ P₁ X₁ φ = Lam lam₁ P₂ X₂ φ :=
    fun φ C' hφ hfin' hφT =>
      uniq_zero hcoef hS hp hC₁ hC₂ hC he hJA hlam₁ hsum₁ hθ hX₁ hX₂ φ C' hφ hfin' hφT
  have hsmooth : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ w, f (X₁ t w) ∂P₁ = ∫ w, f (X₂ t w) ∂P₂ :=
    fun f hf hfc => marg_smooth hcoef (by linarith) hT0 hX₁ hX₂ hΔ hf hfc t (by linarith)
  have hZ := measurable_eval' hX₁.1 t
  have hW := measurable_eval' hX₂.1 t
  exact map_eq_of_cpt hZ hW (fun f hf hfc => marg_cpt hZ hW hsmooth hf hfc)
