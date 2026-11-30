-- Prove2me | solution 1 for EthierKurtz.levy_potential_estimates_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:03.971885+00:00
-- url     : https://prove2.me/submissions/0bbb5c8b-b2a4-48ea-8a01-eb5c7c208ab0

import Mathlib
import Theorems.hex_1d.hex_13.Thm_HunterPDE_Sobolev_ball_averaged_oscillation_le
import Theorems.hex_86.hex_9f.Thm_DbarRegularity_maximalFunction_strongType
import Theorems.hex_1a.hex_8c.Thm_EthierKurtz_heat_potential_D2_lp
import Theorems.hex_d0.hex_31.Thm_MeasureTheory_eLpNorm_integral_le_lintegral
import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology
open scoped ContDiff
namespace LevyU
section Avg
variable {α : Type} [MeasurableSpace α] (μ : Measure α)
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
noncomputable def avg (k : α → ℝ) (φ : α → V) (h : V → F) (z : V) : F :=
  ∫ p, k p • h (z + φ p) ∂μ
lemma bdd_of_cs {G : Type} [NormedAddCommGroup G] {g : V → G} (hg : Continuous g)
    (hs : HasCompactSupport g) : ∃ B, 0 ≤ B ∧ ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hs
  exact ⟨max B 0, le_max_right _ _, fun x => (hB x).trans (le_max_left _ _)⟩
lemma norm_avg_le {k : α → ℝ} (hk : Integrable k μ) (φ : α → V) {h : V → F} {B : ℝ}
    (hB : ∀ x, ‖h x‖ ≤ B) (z : V) : ‖avg μ k φ h z‖ ≤ (∫ p, |k p| ∂μ) * B := by
  unfold avg
  calc ‖∫ p, k p • h (z + φ p) ∂μ‖ ≤ ∫ p, |k p| * B ∂μ := by
        refine norm_integral_le_of_norm_le (hk.abs.mul_const B) (Eventually.of_forall fun p => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
    _ = (∫ p, |k p| ∂μ) * B := integral_mul_const _ _
lemma hasFDerivAt_avg {k : α → ℝ} (hk : Integrable k μ) {φ : α → V} (hφ : AEStronglyMeasurable φ μ)
    {h : V → F} (hh : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (z : V) :
    HasFDerivAt (avg μ k φ h) (avg μ k φ (fderiv ℝ h) z) z := by
  obtain ⟨B0, -, hB0⟩ := bdd_of_cs hh.continuous hs
  obtain ⟨B1, -, hB1⟩ := bdd_of_cs (hh.continuous_fderiv one_ne_zero) (hs.fderiv (𝕜 := ℝ))
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hmeas : ∀ w : V, AEStronglyMeasurable (fun p => k p • h (w + φ p)) μ := fun w =>
    hk.aestronglyMeasurable.smul
      (hh.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.add hφ))
  unfold avg
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun w p => k p • fderiv ℝ h (w + φ p))
    (bound := fun p => |k p| * B1) Filter.univ_mem (Eventually.of_forall hmeas) ?_ ?_ ?_
    (hk.abs.mul_const B1) ?_
  · refine Integrable.mono' (hk.abs.mul_const B0) (hmeas z) (Eventually.of_forall fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB0 _) (abs_nonneg _)
  · exact hk.aestronglyMeasurable.smul ((hh.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add hφ))
  · refine Eventually.of_forall fun p w _ => ?_
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB1 _) (abs_nonneg _)
  · refine Eventually.of_forall fun p w _ => ?_
    have h1 : HasFDerivAt (fun w => h (w + φ p)) (fderiv ℝ h (w + φ p)) w := by
      have := (hd (w + φ p)).hasFDerivAt
      simpa [Function.comp_def] using this.comp w ((hasFDerivAt_id w).add_const (φ p))
    exact h1.const_smul (k p)
lemma fderiv_avg {k : α → ℝ} (hk : Integrable k μ) {φ : α → V} (hφ : AEStronglyMeasurable φ μ)
    {h : V → F} (hh : ContDiff ℝ 1 h) (hs : HasCompactSupport h) :
    fderiv ℝ (avg μ k φ h) = avg μ k φ (fderiv ℝ h) :=
  funext fun z => (hasFDerivAt_avg μ hk hφ hh hs z).fderiv
lemma contDiff_avg {k : α → ℝ} (hk : Integrable k μ) {φ : α → V} (hφ : AEStronglyMeasurable φ μ) :
    ∀ n : ℕ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (h : V → F), ContDiff ℝ ∞ h → HasCompactSupport h → ContDiff ℝ n (avg μ k φ h) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ h hh hs
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun z =>
      (hasFDerivAt_avg μ hk hφ (hh.of_le (by exact_mod_cast le_top)) hs z).continuousAt)
  | succ n ih =>
    intro F _ _ _ h hh hs
    show ContDiff ℝ ((n : ℕ) + 1 : ℕ) _
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨avg μ k φ (fderiv ℝ h), ih (fderiv ℝ h) (hh.fderiv_right (by exact_mod_cast le_top))
      (hs.fderiv (𝕜 := ℝ)), fun z => hasFDerivAt_avg μ hk hφ (hh.of_le (by exact_mod_cast le_top)) hs z⟩
lemma contDiff_avg_top {k : α → ℝ} (hk : Integrable k μ) {φ : α → V} (hφ : AEStronglyMeasurable φ μ)
    (h : V → F) (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) : ContDiff ℝ ∞ (avg μ k φ h) :=
  contDiff_infty.2 fun n => contDiff_avg μ hk hφ n h hh hs
end Avg
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
namespace LevyU.Gs
lemma pow_mul_exp_neg_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ^ m * exp (-x) ≤ m.factorial := by
  have h := Real.pow_div_factorial_le_exp _ hx m
  rw [div_le_iff₀ (by positivity)] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos x)]
  linarith
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
lemma cexp_gauss_eq (b : ℝ) (v : V) : Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) = ((exp (-b * ‖v‖ ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; push_cast; ring_nf
lemma integrable_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun v : V => exp (-b * ‖v‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ)) (by simpa using hb) 0 0
  have h2 := h.norm
  refine h2.congr (Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [cexp_gauss_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
lemma integrable_sq_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun v : V => ‖v‖ ^ 2 * exp (-b * ‖v‖ ^ 2)) := by
  refine Integrable.mono' ((integrable_gauss (V := V) (half_pos hb)).const_mul (2 / b))
    (by fun_prop) (Eventually.of_forall fun v => ?_)
  have hx := pow_mul_exp_neg_le 1 (show 0 ≤ b / 2 * ‖v‖ ^ 2 by positivity)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hx
  have he : exp (-b * ‖v‖ ^ 2) = exp (-(b / 2) * ‖v‖ ^ 2) * exp (-(b / 2 * ‖v‖ ^ 2)) := by
    rw [← exp_add]; ring_nf
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), he]
  have h1 : ‖v‖ ^ 2 * exp (-(b / 2 * ‖v‖ ^ 2)) ≤ 2 / b := by
    rw [le_div_iff₀ hb]; nlinarith
  have := exp_pos (-(b / 2) * ‖v‖ ^ 2)
  calc ‖v‖ ^ 2 * (exp (-(b / 2) * ‖v‖ ^ 2) * exp (-(b / 2 * ‖v‖ ^ 2)))
      = (‖v‖ ^ 2 * exp (-(b / 2 * ‖v‖ ^ 2))) * exp (-(b / 2) * ‖v‖ ^ 2) := by ring
    _ ≤ 2 / b * exp (-(b / 2) * ‖v‖ ^ 2) := by gcongr
lemma integrable_norm_gauss {b : ℝ} (hb : 0 < b) : Integrable (fun v : V => ‖v‖ * exp (-b * ‖v‖ ^ 2)) := by
  refine Integrable.mono' ((integrable_gauss (V := V) hb).add (integrable_sq_gauss (V := V) hb))
    (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := exp_pos (-b * ‖v‖ ^ 2)
  have h : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  calc ‖v‖ * exp (-b * ‖v‖ ^ 2) ≤ (1 + ‖v‖ ^ 2) * exp (-b * ‖v‖ ^ 2) := by gcongr
    _ = _ := by simp only [Pi.add_apply]; ring
lemma hasFDerivAt_e (c : ℝ) (w : V) :
    HasFDerivAt (fun w : V => exp (-c * ‖w‖ ^ 2))
      (exp (-c * ‖w‖ ^ 2) • ((-c) • (2 • innerSL ℝ w))) w :=
  ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (-c)).exp
lemma integral_gauss_eq {d : ℕ} {c : ℝ} (hc : 0 < c) :
    ∫ v : EuclideanSpace ℝ (Fin d), exp (-c * ‖v‖ ^ 2) = (π / c) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc, finrank_euclideanSpace_fin]
end LevyU.Gs
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace
namespace LevyU
variable {d : ℕ}
noncomputable def gam (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * π) ^ (-(d : ℝ) / 2) * exp (-(1 / 2) * ‖y‖ ^ 2)
lemma gam_pos (y : EuclideanSpace ℝ (Fin d)) : 0 < gam d y := by
  unfold gam; have := exp_pos (-(1 / 2) * ‖y‖ ^ 2); positivity
lemma integrable_gam : Integrable (gam d) :=
  (Gs.integrable_gauss (V := EuclideanSpace ℝ (Fin d)) (by norm_num : (0:ℝ) < 1 / 2)).const_mul _
lemma integral_gam : ∫ y, gam d y = 1 := by
  unfold gam
  rw [integral_const_mul, Gs.integral_gauss_eq (by norm_num : (0:ℝ) < 1 / 2),
    show π / (1 / 2) = 2 * π by ring, ← rpow_add (by positivity)]
  rw [show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, rpow_zero]
noncomputable def mus (d : ℕ) : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
instance : SFinite (mus d) := by unfold mus; infer_instance
noncomputable def wt (d : ℕ) (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  exp (-(lam * p.1)) * gam d p.2
noncomputable def shf (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ × EuclideanSpace ℝ (Fin d) :=
  (p.1, Real.sqrt p.1 • p.2)
lemma continuous_shf : Continuous (shf d) := by
  unfold shf; fun_prop
lemma integrableOn_exp_Ioi {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun s : ℝ => exp (-(lam * s))) (Set.Ioi 0) := by
  simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hlam
lemma integrable_wt {lam : ℝ} (hlam : 0 < lam) : Integrable (wt d lam) (mus d) :=
  Integrable.mul_prod (f := fun s : ℝ => exp (-(lam * s))) (g := gam d) (integrableOn_exp_Ioi hlam)
    integrable_gam
lemma integral_wt {lam : ℝ} (hlam : 0 < lam) : ∫ p, wt d lam p ∂(mus d) = 1 / lam := by
  unfold wt mus
  rw [integral_prod_mul (f := fun s : ℝ => exp (-(lam * s))) (g := gam d), integral_gam, mul_one]
  have := integral_exp_mul_Ioi (a := -lam) (by linarith) 0
  simp only [mul_zero, exp_zero] at this
  rw [show (fun s : ℝ => exp (-(lam * s))) = fun s => exp (-lam * s) by funext s; ring_nf, this]
  field_simp
lemma wt_nonneg (lam : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : 0 ≤ wt d lam p :=
  mul_nonneg (exp_pos _).le (gam_pos _).le
noncomputable def pot {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (lam : ℝ) (h : ℝ × EuclideanSpace ℝ (Fin d) → F) : ℝ × EuclideanSpace ℝ (Fin d) → F :=
  avg (mus d) (wt d lam) (shf d) h
noncomputable def dir (v : ℝ × EuclideanSpace ℝ (Fin d)) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ g w v
lemma contDiff_dir (v : ℝ × EuclideanSpace ℝ (Fin d)) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dir v g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
lemma hasCompactSupport_dir (v : ℝ × EuclideanSpace ℝ (Fin d)) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (dir v g) :=
  hg.fderiv_apply (𝕜 := ℝ) v
lemma contDiff_pot {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) : ContDiff ℝ ∞ (pot lam g) :=
  contDiff_avg_top _ (integrable_wt hlam) continuous_shf.aestronglyMeasurable g hg hs
lemma dir_pot {lam : ℝ} (hlam : 0 < lam) (v : ℝ × EuclideanSpace ℝ (Fin d))
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    dir v (pot lam g) = pot lam (dir v g) := by
  funext z
  unfold dir pot
  rw [fderiv_avg _ (integrable_wt hlam) continuous_shf.aestronglyMeasurable
    (hg.of_le (by exact_mod_cast le_top)) hs]
  unfold avg
  obtain ⟨B, -, hB⟩ := bdd_of_cs (hg.continuous_fderiv (by simp)) (hs.fderiv (𝕜 := ℝ))
  rw [ContinuousLinearMap.integral_apply]
  · rfl
  · refine Integrable.mono' ((integrable_wt hlam).abs.mul_const B)
      ((integrable_wt hlam).aestronglyMeasurable.smul ((hg.continuous_fderiv (by simp)).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add continuous_shf.aestronglyMeasurable))) (Eventually.of_forall fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
lemma abs_pot_le {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hB : ∀ z, |g z| ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) : |pot lam g z| ≤ B / lam := by
  have h := norm_avg_le (mus d) (integrable_wt hlam) (shf d) (h := g) (B := B) (fun x => hB x) z
  have e : ∫ p, |wt d lam p| ∂(mus d) = 1 / lam := by
    rw [← integral_wt (d := d) hlam]; congr 1; funext p; exact abs_of_nonneg (wt_nonneg _ _)
  rw [e, Real.norm_eq_abs] at h
  unfold pot; linarith [show 1 / lam * B = B / lam by ring]
noncomputable def Fs (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  ∫ y, gam d y * g (z + (s, Real.sqrt s • y))
lemma pot_eq_Fs {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hgc : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    pot lam g z = ∫ s in Set.Ioi 0, exp (-(lam * s)) * Fs g z s := by
  unfold pot avg mus
  have hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => wt d lam p • g (z + shf d p)) (mus d) := by
    refine Integrable.mono' ((integrable_wt hlam).abs.mul_const B)
      ((integrable_wt hlam).aestronglyMeasurable.smul (hgc.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add continuous_shf.aestronglyMeasurable))) (Eventually.of_forall fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  rw [integral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  simp only [wt, shf, smul_eq_mul, Fs]
  rw [← integral_const_mul]; congr 1; funext y; ring
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace
namespace LevyU
variable {d : ℕ}
lemma gauss_ibp (G : EuclideanSpace ℝ (Fin d) → ℝ) (hG : ContDiff ℝ 1 G) {B0 B1 : ℝ}
    (hB0 : ∀ y, |G y| ≤ B0) (hB1 : ∀ y, ‖fderiv ℝ G y‖ ≤ B1) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, gam d y * (⟪y, v⟫ * G y) = ∫ y, gam d y * fderiv ℝ G y v := by
  set c : ℝ := (2 * π) ^ (-(d : ℝ) / 2) with hc
  have hD : ∀ y, HasFDerivAt (gam d) (c • (exp (-(1/2) * ‖y‖ ^ 2) • ((-(1/2 : ℝ)) • (2 • innerSL ℝ y)))) y :=
    fun y => by have := (Gs.hasFDerivAt_e (V := EuclideanSpace ℝ (Fin d)) (1/2) y).const_mul c; exact this
  have hDv : ∀ y, (c • (exp (-(1/2) * ‖y‖ ^ 2) • ((-(1/2 : ℝ)) • (2 • innerSL ℝ y)))) v = -(⟪y, v⟫ * gam d y) := by
    intro y
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, gam, ← hc]
    push_cast; ring
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (fun y => fderiv ℝ G y v) := (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgamc : Continuous (gam d) := by unfold gam; fun_prop
  have i1 : Integrable (fun y => ‖y‖ * gam d y) := by
    have := (Gs.integrable_norm_gauss (V := EuclideanSpace ℝ (Fin d)) (by norm_num : (0:ℝ) < 1 / 2)).const_mul c
    refine this.congr (Eventually.of_forall fun y => ?_); simp [gam, hc]; ring
  have I := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := G) (f' := fderiv ℝ G) (g := gam d) (g' := fun y => c • (exp (-(1/2) * ‖y‖ ^ 2) • ((-(1/2 : ℝ)) • (2 • innerSL ℝ y))))
    (v := v) ?_ ?_ ?_ (fun y _ => ((hG.differentiable one_ne_zero) y).hasFDerivAt) (fun y _ => hD y)
  · simp only [ContinuousLinearMap.mul_apply', hDv] at I
    have e1 : ∫ y, gam d y * (⟪y, v⟫ * G y) = - ∫ y, G y * -(⟪y, v⟫ * gam d y) := by
      rw [← integral_neg]; congr 1; funext y; ring
    have e2 : ∫ y, gam d y * fderiv ℝ G y v = ∫ y, fderiv ℝ G y v * gam d y := by
      congr 1; funext y; ring
    rw [e1, e2, I, neg_neg]
  · simp only [ContinuousLinearMap.mul_apply']
    refine Integrable.mono' (integrable_gam.const_mul B1 |>.mul_const ‖v‖) (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
    have := (fderiv ℝ G y).le_opNorm v
    have h2 : |fderiv ℝ G y v| ≤ B1 * ‖v‖ := (Real.norm_eq_abs _ ▸ this).trans (by gcongr; exact hB1 y)
    nlinarith [gam_pos (d := d) y, abs_nonneg (fderiv ℝ G y v)]
  · simp only [ContinuousLinearMap.mul_apply', hDv]
    refine Integrable.mono' ((i1.mul_const B0).mul_const ‖v‖) (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_pos (gam_pos y)]
    have h1 := abs_real_inner_le_norm y v
    have h0 := hB0 y
    have := gam_pos (d := d) y
    have hB0' : 0 ≤ B0 := (abs_nonneg _).trans h0
    calc |G y| * (|⟪y, v⟫| * gam d y) ≤ B0 * (‖y‖ * ‖v‖ * gam d y) := by gcongr
      _ = ‖y‖ * gam d y * B0 * ‖v‖ := by ring
  · simp only [ContinuousLinearMap.mul_apply']
    refine Integrable.mono' (integrable_gam.const_mul B0) (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
    nlinarith [gam_pos (d := d) y, hB0 y]
end LevyU
namespace LevyU
variable {d : ℕ}
def eT (d : ℕ) : ℝ × EuclideanSpace ℝ (Fin d) := (1, 0)
noncomputable def eX (i : Fin d) : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single i 1)
noncomputable def lapX (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (w : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, dir (eX i) (dir (eX i) g) w
lemma zero_y_eq (y : EuclideanSpace ℝ (Fin d)) :
    ((0 : ℝ), y) = ∑ i, ⟪y, EuclideanSpace.single i (1:ℝ)⟫ • eX i := by
  ext
  · simp [eX, Prod.fst_sum]
  · rename_i j
    simp [eX, EuclideanSpace.inner_single_right, Prod.snd_sum, Pi.single_apply]
lemma fderiv_zero_y (L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    L ((0 : ℝ), y) = ∑ i, ⟪y, EuclideanSpace.single i (1:ℝ)⟫ * L (eX i) := by
  rw [zero_y_eq y, map_sum]; simp [smul_eq_mul]
lemma hasFDerivAt_aff (z : ℝ × EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => z + (s, Real.sqrt s • y))
      (Real.sqrt s • ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) y := by
  have e : (fun y : EuclideanSpace ℝ (Fin d) => z + (s, Real.sqrt s • y)) =
      fun y => (z + (s, 0)) + (Real.sqrt s • ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) y := by
    funext y; ext <;> simp
  rw [e]
  exact (ContinuousLinearMap.hasFDerivAt _).const_add _
lemma continuous_Fs {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hgc : Continuous g) {B : ℝ}
    (hB : ∀ z, |g z| ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) : Continuous (Fs g z) := by
  unfold Fs
  refine continuous_of_dominated (bound := fun y => gam d y * B) (fun s => ?_) (fun s => ?_)
    (integrable_gam.mul_const B) ?_
  · exact ((by unfold gam; fun_prop : Continuous (gam d)).mul
      (hgc.comp (by fun_prop : Continuous (fun y : EuclideanSpace ℝ (Fin d) => z + (s, Real.sqrt s • y))))).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
    exact mul_le_mul_of_nonneg_left (hB _) (gam_pos y).le
  · refine Eventually.of_forall fun y => ?_
    exact continuous_const.mul (hgc.comp (by fun_prop))
lemma abs_Fs_le {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hB : ∀ z, |g z| ≤ B)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) (s : ℝ) : |Fs g z s| ≤ B := by
  unfold Fs
  calc |∫ y, gam d y * g (z + (s, Real.sqrt s • y))| ≤ ∫ y, gam d y * B := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (integrable_gam.mul_const B) (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
        exact mul_le_mul_of_nonneg_left (hB _) (gam_pos y).le
    _ = B := by rw [integral_mul_const, integral_gam, one_mul]
end LevyU
namespace LevyU
variable {d : ℕ}
lemma continuous_gam : Continuous (gam d) := by unfold gam; fun_prop
lemma integrable_gam_mul {G : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous G) {B : ℝ}
    (hB : ∀ y, |G y| ≤ B) : Integrable (fun y => gam d y * G y) := by
  refine Integrable.mono' (integrable_gam.mul_const B) (continuous_gam.mul hc).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
  exact mul_le_mul_of_nonneg_left (hB _) (gam_pos y).le
lemma integrable_norm_gam : Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ * gam d y) := by
  have := (Gs.integrable_norm_gauss (V := EuclideanSpace ℝ (Fin d)) (by norm_num : (0:ℝ) < 1 / 2)).const_mul
    ((2 * π) ^ (-(d : ℝ) / 2))
  refine this.congr (Eventually.of_forall fun y => ?_); simp only [gam]; ring
lemma integrable_gam_mul_inner {G : EuclideanSpace ℝ (Fin d) → ℝ} (hc : Continuous G) {B : ℝ}
    (hB : ∀ y, |G y| ≤ B) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => gam d y * (⟪y, v⟫ * G y)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine Integrable.mono' ((integrable_norm_gam.mul_const ‖v‖).mul_const B)
    (continuous_gam.mul ((continuous_id.inner continuous_const).mul hc)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gam_pos y)]
  have h1 := abs_real_inner_le_norm y v
  have := gam_pos (d := d) y
  calc gam d y * (|⟪y, v⟫| * |G y|) ≤ gam d y * (‖y‖ * ‖v‖ * B) := by gcongr; exact hB y
    _ = ‖y‖ * gam d y * ‖v‖ * B := by ring
lemma bdd_dir {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (v : ℝ × EuclideanSpace ℝ (Fin d)) : ∃ B, ∀ w, |dir v g w| ≤ B := by
  obtain ⟨B, -, hB⟩ := bdd_of_cs (contDiff_dir v hg).continuous (hasCompactSupport_dir v hs)
  exact ⟨B, fun w => (Real.norm_eq_abs _).symm.le.trans (hB w)⟩
lemma bdd_g {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∃ B, ∀ w, |g w| ≤ B := by
  obtain ⟨B, -, hB⟩ := bdd_of_cs hg.continuous hs
  exact ⟨B, fun w => (Real.norm_eq_abs _).symm.le.trans (hB w)⟩
lemma hasDerivAt_Fs {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs0 : 0 < s) :
    HasDerivAt (Fs g z) (Fs (dir (eT d) g) z s + (1 / 2) * Fs (lapX g) z s) s := by
  obtain ⟨B0, -, hB0⟩ := bdd_of_cs hg.continuous hs
  obtain ⟨B1, hB1n, hB1⟩ := bdd_of_cs (hg.continuous_fderiv (by simp)) (hs.fderiv (𝕜 := ℝ))
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hgc : Continuous g := hg.continuous
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  set K0 : ℝ := 1 / (2 * Real.sqrt (s / 2)) with hK0
  have hK0p : 0 < K0 := by have := Real.sqrt_pos.2 (half_pos hs0); positivity
  have hpath : ∀ (y : EuclideanSpace ℝ (Fin d)) (s' : ℝ), 0 < s' →
      HasDerivAt (fun s' : ℝ => z + (s', Real.sqrt s' • y)) ((1 : ℝ), (1 / (2 * Real.sqrt s')) • y) s' := by
    intro y s' hs'
    have h1 := (hasDerivAt_id s').prodMk ((Real.hasDerivAt_sqrt hs'.ne').smul_const y)
    simpa using h1.const_add z
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (F := fun s' y => gam d y * g (z + (s', Real.sqrt s' • y)))
    (F' := fun s' y => gam d y * fderiv ℝ g (z + (s', Real.sqrt s' • y)) ((1 : ℝ), (1 / (2 * Real.sqrt s')) • y))
    (bound := fun y => gam d y * (B1 * (1 + K0 * ‖y‖))) (x₀ := s) (s := Set.Ioi (s / 2))
    (Ioi_mem_nhds (half_lt_self hs0))
    (Eventually.of_forall fun s' => (continuous_gam.mul (hgc.comp (by fun_prop))).aestronglyMeasurable)
    (integrable_gam_mul (hgc.comp (by fun_prop)) (fun y => (Real.norm_eq_abs _).symm.le.trans (hB0 _)))
    ((continuous_gam.mul ((hg'c.comp (by fun_prop)).clm_apply (by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall fun y s' hs' => ?_)
    ((integrable_gam.mul_const B1).add ((integrable_norm_gam.mul_const (B1 * K0))) |>.congr
      (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring))
    (Eventually.of_forall fun y s' hs' => ?_)
  rotate_left
  ·
    have hs'0 : 0 < s' := (half_pos hs0).trans hs'
    have hK : 1 / (2 * Real.sqrt s') ≤ K0 := by
      rw [hK0]; gcongr; exact le_of_lt hs'
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
    refine mul_le_mul_of_nonneg_left ?_ (gam_pos y).le
    refine (le_of_eq (Real.norm_eq_abs _).symm).trans (((fderiv ℝ g _).le_opNorm _).trans ?_)
    refine mul_le_mul (hB1 _) ?_ (norm_nonneg _) hB1n
    rw [Prod.norm_def]
    refine max_le (by simp; linarith [mul_nonneg hK0p.le (norm_nonneg y)]) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [norm_nonneg y]
  ·
    have hs'0 : 0 < s' := (half_pos hs0).trans hs'
    exact ((hgd _).hasFDerivAt.comp_hasDerivAt s' (hpath y s' hs'0)).const_mul (gam d y)
  obtain ⟨-, hD⟩ := key
  refine hD.congr_deriv ?_
  set K : ℝ := 1 / (2 * Real.sqrt s) with hK
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hKs : K * Real.sqrt s = 1 / 2 := by rw [hK]; field_simp
  have split : ∀ y : EuclideanSpace ℝ (Fin d),
      gam d y * fderiv ℝ g (z + (s, Real.sqrt s • y)) ((1 : ℝ), K • y) =
        gam d y * dir (eT d) g (z + (s, Real.sqrt s • y)) +
          K * ∑ i, gam d y * (⟪y, EuclideanSpace.single i (1:ℝ)⟫ *
            dir (eX i) g (z + (s, Real.sqrt s • y))) := by
    intro y
    have e : ((1 : ℝ), K • y) = eT d + K • ((0 : ℝ), y) := by ext <;> simp [eT]
    rw [e, map_add, map_smul, fderiv_zero_y, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, mul_add]
    simp only [dir]
    congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨Bt, hBt⟩ := bdd_dir hg hs (eT d)
  have hGi : ∀ i : Fin d, ∀ y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun y => dir (eX i) g (z + (s, Real.sqrt s • y)))
        ((fderiv ℝ (dir (eX i) g) (z + (s, Real.sqrt s • y))).comp
          (Real.sqrt s • ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) y := by
    intro i y
    exact (((contDiff_dir (eX i) hg).differentiable (by simp)) _).hasFDerivAt.comp y (hasFDerivAt_aff z s y)
  have ibp : ∀ i : Fin d, ∫ y, gam d y * (⟪y, EuclideanSpace.single i (1:ℝ)⟫ *
        dir (eX i) g (z + (s, Real.sqrt s • y))) =
      Real.sqrt s * Fs (dir (eX i) (dir (eX i) g)) z s := by
    intro i
    obtain ⟨Bi, hBi⟩ := bdd_dir hg hs (eX i)
    obtain ⟨Bi', -, hBi'⟩ := bdd_of_cs ((contDiff_dir (eX i) hg).continuous_fderiv (by simp))
      ((hasCompactSupport_dir (eX i) hs).fderiv (𝕜 := ℝ))
    have hC1 : ContDiff ℝ 1 (fun y => dir (eX i) g (z + (s, Real.sqrt s • y))) :=
      ((contDiff_dir (eX i) hg).of_le (by exact_mod_cast le_top)).comp (by fun_prop)
    rw [gauss_ibp _ hC1 (B0 := Bi) (B1 := Bi' * ‖Real.sqrt s • ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))‖)
      (fun y => hBi _) (fun y => by
        rw [(hGi i y).fderiv]
        exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hBi' _) (norm_nonneg _))))]
    unfold Fs
    rw [← integral_const_mul]
    congr 1; funext y
    rw [(hGi i y).fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.inr_apply, map_smul, smul_eq_mul, dir, eX]
    ring
  calc ∫ y, gam d y * fderiv ℝ g (z + (s, Real.sqrt s • y)) ((1 : ℝ), (1 / (2 * Real.sqrt s)) • y)
      = ∫ y, (gam d y * dir (eT d) g (z + (s, Real.sqrt s • y)) +
          K * ∑ i, gam d y * (⟪y, EuclideanSpace.single i (1:ℝ)⟫ *
            dir (eX i) g (z + (s, Real.sqrt s • y)))) := by
        congr 1; funext y; exact split y
    _ = Fs (dir (eT d) g) z s + K * ∑ i, ∫ y, gam d y * (⟪y, EuclideanSpace.single i (1:ℝ)⟫ *
            dir (eX i) g (z + (s, Real.sqrt s • y))) := by
        rw [integral_add, integral_const_mul, integral_finsetSum]
        · rfl
        · intro i _
          obtain ⟨Bi, hBi⟩ := bdd_dir hg hs (eX i)
          exact integrable_gam_mul_inner ((contDiff_dir (eX i) hg).continuous.comp (by fun_prop))
            (fun y => hBi _) _
        · exact integrable_gam_mul ((contDiff_dir (eT d) hg).continuous.comp (by fun_prop)) (fun y => hBt _)
        · refine (integrable_finsetSum _ fun i _ => ?_).const_mul K
          obtain ⟨Bi, hBi⟩ := bdd_dir hg hs (eX i)
          exact integrable_gam_mul_inner ((contDiff_dir (eX i) hg).continuous.comp (by fun_prop))
            (fun y => hBi _) _
    _ = Fs (dir (eT d) g) z s + (1 / 2) * Fs (lapX g) z s := by
        simp_rw [ibp]
        congr 1
        unfold Fs lapX
        rw [← Finset.mul_sum, ← mul_assoc, hKs]
        congr 1
        rw [← integral_finsetSum]
        · congr 1; funext y; rw [Finset.mul_sum]
        · intro i _
          obtain ⟨B, -, hB⟩ := bdd_of_cs (contDiff_dir (eX i) (contDiff_dir (eX i) hg)).continuous
            (hasCompactSupport_dir (eX i) (hasCompactSupport_dir (eX i) hs))
          exact integrable_gam_mul (((contDiff_dir (eX i) (contDiff_dir (eX i) hg)).continuous).comp (by fun_prop))
            (fun y => (Real.norm_eq_abs _).symm.le.trans (hB _))
end LevyU
namespace LevyU
variable {d : ℕ}
lemma contDiff_lapX {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (lapX g) := by
  unfold lapX
  exact ContDiff.sum fun i _ => contDiff_dir (eX i) (contDiff_dir (eX i) hg)
lemma hasCompactSupport_lapX {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hs : HasCompactSupport g) :
    HasCompactSupport (lapX g) := by
  unfold lapX
  have : (fun w => ∑ i, dir (eX i) (dir (eX i) g) w) = ∑ i, dir (eX i) (dir (eX i) g) := by
    funext w; simp
  rw [this]
  exact Finset.sum_induction _ HasCompactSupport (fun a b ha hb => ha.add hb) HasCompactSupport.zero
    (fun i _ => hasCompactSupport_dir (eX i) (hasCompactSupport_dir (eX i) hs))
lemma integrableOn_expFs {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hgc : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun s => exp (-(lam * s)) * Fs g z s) (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_Ioi hlam).mul_const B)
    ((by fun_prop : Continuous (fun s : ℝ => exp (-(lam * s)))).mul (continuous_Fs hgc hB z)).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_Fs_le hB z s) (exp_pos _).le
theorem pot_pde {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    pot lam (dir (eT d) g) z + (1 / 2) * pot lam (lapX g) z - lam * pot lam g z = -g z := by
  obtain ⟨B, hB⟩ := bdd_g hg hs
  obtain ⟨Bt, hBt⟩ := bdd_dir hg hs (eT d)
  obtain ⟨Bl, hBl⟩ := bdd_g (contDiff_lapX hg) (hasCompactSupport_lapX hs)
  have hc := hg.continuous
  have hct := (contDiff_dir (eT d) hg).continuous
  have hcl := (contDiff_lapX hg).continuous
  rw [pot_eq_Fs hlam hct hBt, pot_eq_Fs hlam hcl hBl, pot_eq_Fs hlam hc hB]
  have i1 := integrableOn_expFs hlam hct hBt z
  have i2 := integrableOn_expFs hlam hcl hBl z
  have i3 := integrableOn_expFs hlam hc hB z
  have hderiv : ∀ s ∈ Set.Ioi (0:ℝ), HasDerivAt (fun s => exp (-(lam * s)) * Fs g z s)
      (exp (-(lam * s)) * Fs (dir (eT d) g) z s + (1 / 2) * (exp (-(lam * s)) * Fs (lapX g) z s) -
        lam * (exp (-(lam * s)) * Fs g z s)) s := by
    intro s hs0
    have he : HasDerivAt (fun s : ℝ => exp (-(lam * s))) (exp (-(lam * s)) * (-lam)) s := by
      have := ((hasDerivAt_id s).const_mul lam).neg.exp
      simpa using this
    refine (he.mul (hasDerivAt_Fs hg hs z hs0)).congr_deriv ?_
    ring
  have hint : IntegrableOn (fun s => exp (-(lam * s)) * Fs (dir (eT d) g) z s +
      (1 / 2) * (exp (-(lam * s)) * Fs (lapX g) z s) - lam * (exp (-(lam * s)) * Fs g z s)) (Set.Ioi 0) :=
    (i1.add (i2.const_mul _)).sub (i3.const_mul _)
  have hcont : ContinuousWithinAt (fun s => exp (-(lam * s)) * Fs g z s) (Set.Ici 0) 0 :=
    ((by fun_prop : Continuous (fun s : ℝ => exp (-(lam * s)))).mul (continuous_Fs hc hB z)).continuousWithinAt
  have hlim : Tendsto (fun s => exp (-(lam * s)) * Fs g z s) atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => exp (-(lam * s)) * B) atTop (𝓝 0) := by
      have : Tendsto (fun s : ℝ => exp (-(lam * s))) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)
        simpa [Function.comp_def] using this
      simpa using this.mul_const B
    refine squeeze_zero_norm (fun s => ?_) h0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_Fs_le hB z s) (exp_pos _).le
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  have hF0 : Fs g z 0 = g z := by
    unfold Fs
    simp only [Real.sqrt_zero, zero_smul, Prod.mk_zero_zero, add_zero]
    rw [integral_mul_const, integral_gam, one_mul]
  have j1 : IntegrableOn (fun s => exp (-(lam * s)) * Fs (dir (eT d) g) z s +
      (1 / 2) * (exp (-(lam * s)) * Fs (lapX g) z s)) (Set.Ioi 0) := i1.add (i2.const_mul _)
  have j2 : IntegrableOn (fun s => lam * (exp (-(lam * s)) * Fs g z s)) (Set.Ioi 0) := i3.const_mul _
  have j3 : IntegrableOn (fun s => (1 / 2) * (exp (-(lam * s)) * Fs (lapX g) z s)) (Set.Ioi 0) :=
    i2.const_mul _
  rw [integral_sub j1 j2, integral_add i1 j3, integral_const_mul, integral_const_mul] at hF
  rw [hF, hF0]; simp
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real Metric
open scoped ContDiff NNReal ENNReal
namespace LevyU
variable {d : ℕ}
noncomputable def gpow (p : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((‖fderiv ℝ F w‖ ^ p : ℝ) : ℂ)
lemma norm_gradient_eq (F : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖gradient F w‖ = ‖fderiv ℝ F w‖ := by
  unfold gradient; exact LinearIsometryEquiv.norm_map _ _
lemma enorm_gpow {p : ℝ} (hp : 0 ≤ p) (F : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    ‖gpow p F w‖ₑ = ‖fderiv ℝ F w‖ₑ ^ p := by
  unfold gpow
  rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← ofReal_norm_eq_enorm (fderiv ℝ F w), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
noncomputable def maxQ (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (_ : (0 : ℝ) < q), (volume (ball x (q : ℝ)))⁻¹ * ∫⁻ y in ball x (q : ℝ), ‖f y‖ₑ
lemma maxQ_le (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    maxQ f x ≤ DbarRegularity.maximalFunction f x := by
  unfold maxQ DbarRegularity.maximalFunction
  exact iSup₂_le fun q hq => le_iSup₂_of_le (q : ℝ) hq le_rfl
theorem morrey_max {p : ℝ} (hd : 0 < d) (hdp : (d : ℝ) < p) :
    ∃ K : ℝ≥0, ∀ F : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 F → ∀ x z : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal |F (x + z) - F x| ≤
        K * ENNReal.ofReal ‖z‖ * maxQ (gpow p F) x ^ (1 / p) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : NeZero d := ⟨hd.ne'⟩; infer_instance
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg d) hdp
  obtain ⟨C, hC⟩ := HunterPDE.Sobolev.ball_averaged_oscillation_le hd hdp
  set om := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hom : om ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨(2 * C * om ^ (1 / p) * ENNReal.ofReal (6 ^ ((d : ℝ) / p)) * 2).toNNReal, fun F hF x z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * ‖z‖ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  set B := ball x r
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume x hr0).ne'
  have hBt : volume B ≠ ⊤ := measure_ball_lt_top.ne
  set N := eLpNorm (fun w => ‖gradient F w‖) (ENNReal.ofReal p) (volume.restrict (ball x (3 * r)))
  have hxB : x ∈ B := mem_ball_self hr0
  have hxzB : x + z ∈ B := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rw [hr]; linarith [norm_pos_iff.2 hz]
  have h1 := hC F hF x r hr0 x hxB
  have h2 := hC F hF x r hr0 (x + z) hxzB
  have step1 : ENNReal.ofReal |F (x + z) - F x| ≤ 2 * C * N * ENNReal.ofReal (r ^ (1 - (d : ℝ) / p)) := by
    have hle : volume B * ENNReal.ofReal |F (x + z) - F x| ≤
        volume B * (2 * C * N * ENNReal.ofReal (r ^ (1 - (d : ℝ) / p))) := by
      calc volume B * ENNReal.ofReal |F (x + z) - F x| = ∫⁻ w in B, ENNReal.ofReal |F (x + z) - F x| := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ w in B, (ENNReal.ofReal |F (x + z) - F w| + ENNReal.ofReal |F x - F w|) := by
            refine lintegral_mono fun w => ?_
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc |F (x + z) - F x| = |(F (x + z) - F w) - (F x - F w)| := by ring_nf
              _ ≤ |F (x + z) - F w| + |F x - F w| := abs_sub _ _
        _ = (∫⁻ w in B, ENNReal.ofReal |F (x + z) - F w|) + ∫⁻ w in B, ENNReal.ofReal |F x - F w| :=
            lintegral_add_left' (by
              refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
              exact (measurable_const.sub (hF.continuous.measurable)).abs) _
        _ ≤ volume B * C * N * ENNReal.ofReal (r ^ (1 - (d : ℝ) / p)) +
              volume B * C * N * ENNReal.ofReal (r ^ (1 - (d : ℝ) / p)) := add_le_add h2 h1
        _ = volume B * (2 * C * N * ENNReal.ofReal (r ^ (1 - (d : ℝ) / p))) := by ring
    exact (ENNReal.mul_le_mul_iff_right hB0 hBt).mp hle
  have step2 : N ≤ (ENNReal.ofReal ((6 * r) ^ d) * om) ^ (1 / p) * maxQ (gpow p F) x ^ (1 / p) := by
    have hr3 : (0:ℝ) < 3 * r := by positivity
    obtain ⟨ρq, hρ1, hρ2⟩ := exists_rat_btwn (show 3 * r < 6 * r by linarith)
    have hρ0 : (0:ℝ) < ρq := hr3.trans hρ1
    have hvol6 : volume (ball x (6 * r)) = ENNReal.ofReal ((6 * r) ^ d) * om := by
      rw [Measure.addHaar_ball _ _ (by positivity), finrank_euclideanSpace_fin]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← hvol6]
    have hN : N = (∫⁻ w in ball x (3 * r), ‖fderiv ℝ F w‖ₑ ^ p) ^ (1 / p) := by
      simp only [N]
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; exact hp0) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le]
      congr 1
      refine lintegral_congr fun w => ?_
      rw [norm_gradient_eq, enorm_norm]
    rw [hN]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hM : (volume (ball x (ρq : ℝ)))⁻¹ * ∫⁻ w in ball x (ρq : ℝ), ‖gpow p F w‖ₑ ≤ maxQ (gpow p F) x := by
      unfold maxQ
      exact le_iSup₂_of_le ρq hρ0 le_rfl
    have hV0 : volume (ball x (ρq : ℝ)) ≠ 0 := (measure_ball_pos volume x hρ0).ne'
    have hVt : volume (ball x (ρq : ℝ)) ≠ ⊤ := measure_ball_lt_top.ne
    calc ∫⁻ w in ball x (3 * r), ‖fderiv ℝ F w‖ₑ ^ p ≤ ∫⁻ w in ball x (ρq : ℝ), ‖fderiv ℝ F w‖ₑ ^ p :=
          lintegral_mono_set (ball_subset_ball hρ1.le)
      _ = volume (ball x (ρq : ℝ)) * ((volume (ball x (ρq : ℝ)))⁻¹ * ∫⁻ w in ball x (ρq : ℝ), ‖gpow p F w‖ₑ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hV0 hVt, one_mul]
          exact lintegral_congr fun w => (enorm_gpow hp0.le F w).symm
      _ ≤ volume (ball x (6 * r)) * maxQ (gpow p F) x := by
          gcongr
  set M := maxQ (gpow p F) x
  have e3 : (ENNReal.ofReal ((6 * r) ^ d) * om) ^ (1 / p) * ENNReal.ofReal (r ^ (1 - (d : ℝ) / p)) =
      om ^ (1 / p) * ENNReal.ofReal (6 ^ ((d : ℝ) / p)) * ENNReal.ofReal r := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    rw [mul_comm (ENNReal.ofReal _) (om ^ (1 / p)), mul_assoc, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← rpow_natCast, ← rpow_mul (by positivity), mul_rpow (by norm_num) hr0.le, mul_assoc,
      ← rpow_add hr0]
    congr 1
    · ring_nf
    · rw [show (d : ℝ) * (1 / p) + (1 - (d : ℝ) / p) = 1 by ring, rpow_one]
  have hK : ((2 * C * om ^ (1 / p) * ENNReal.ofReal (6 ^ ((d : ℝ) / p)) * 2).toNNReal : ℝ≥0∞) =
      2 * C * om ^ (1 / p) * ENNReal.ofReal (6 ^ ((d : ℝ) / p)) * 2 := by
    refine ENNReal.coe_toNNReal ?_
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) ?_) ENNReal.ofReal_ne_top) (by simp)
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hom
  rw [hK]
  calc ENNReal.ofReal |F (x + z) - F x| ≤ 2 * C * N * ENNReal.ofReal (r ^ (1 - (d : ℝ) / p)) := step1
    _ ≤ 2 * C * ((ENNReal.ofReal ((6 * r) ^ d) * om) ^ (1 / p) * M ^ (1 / p)) *
          ENNReal.ofReal (r ^ (1 - (d : ℝ) / p)) := by gcongr
    _ = 2 * C * ((ENNReal.ofReal ((6 * r) ^ d) * om) ^ (1 / p) * ENNReal.ofReal (r ^ (1 - (d : ℝ) / p))) *
          M ^ (1 / p) := by ring
    _ = 2 * C * (om ^ (1 / p) * ENNReal.ofReal (6 ^ ((d : ℝ) / p)) * ENNReal.ofReal r) * M ^ (1 / p) := by
          rw [e3]
    _ = 2 * C * om ^ (1 / p) * ENNReal.ofReal (6 ^ ((d : ℝ) / p)) * 2 * ENNReal.ofReal ‖z‖ * M ^ (1 / p) := by
          rw [hr, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real Metric
open scoped ContDiff NNReal ENNReal
namespace LevyU
variable {d : ℕ}
noncomputable abbrev ee (j : Fin d) : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
lemma norm_clm_le_sum (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ‖L‖ ≤ ∑ j, |L (ee j)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ j, v j • ee j := by
    ext i; simp [ee, Pi.single_apply]
  calc ‖L v‖ = |∑ j, v j * L (ee j)| := by
        conv_lhs => rw [hv]
        rw [map_sum, Real.norm_eq_abs]; simp [map_smul, smul_eq_mul]
    _ ≤ ∑ j, |v j * L (ee j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖v‖ * |L (ee j)| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        gcongr
        have := PiLp.norm_apply_le v j
        simpa [Real.norm_eq_abs] using this
    _ = (∑ j, |L (ee j)|) * ‖v‖ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
noncomputable def morT (p : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∑ j, maxQ (gpow p (fun w => fderiv ℝ f w (ee j))) x ^ (1 / p)
theorem taylor_morrey {p : ℝ} (hd : 0 < d) (hdp : (d : ℝ) < p) :
    ∃ K : ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 f → ∀ x y : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal |f (x + y) - f x - fderiv ℝ f x y| ≤
        ENNReal.ofReal (‖y‖ ^ 2) * (K * morT p f x) := by
  obtain ⟨K, hK⟩ := morrey_max (p := p) hd hdp
  refine ⟨K, fun f hf x y => ?_⟩
  set S := (K : ℝ≥0∞) * morT p f x with hS
  rcases eq_or_ne S ⊤ with hSt | hSt
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [hSt, ENNReal.mul_top (by simp [hy])]; exact le_top
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hFj : ∀ j, ContDiff ℝ 1 (fun w => fderiv ℝ f w (ee j)) := fun j =>
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hincE : ∀ w, ENNReal.ofReal ‖fderiv ℝ f w - fderiv ℝ f x‖ ≤ ENNReal.ofReal ‖w - x‖ * S := by
    intro w
    calc ENNReal.ofReal ‖fderiv ℝ f w - fderiv ℝ f x‖
        ≤ ENNReal.ofReal (∑ j, |(fderiv ℝ f w - fderiv ℝ f x) (ee j)|) :=
          ENNReal.ofReal_le_ofReal (norm_clm_le_sum _)
      _ = ∑ j, ENNReal.ofReal |fderiv ℝ f (x + (w - x)) (ee j) - fderiv ℝ f x (ee j)| := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
          simp
      _ ≤ ∑ j, (K : ℝ≥0∞) * ENNReal.ofReal ‖w - x‖ *
            maxQ (gpow p (fun w => fderiv ℝ f w (ee j))) x ^ (1 / p) :=
          Finset.sum_le_sum fun j _ => hK _ (hFj j) x (w - x)
      _ = ENNReal.ofReal ‖w - x‖ * S := by
          rw [hS, morT, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hinc : ∀ w ∈ segment ℝ x (x + y), ‖fderiv ℝ f w - fderiv ℝ f x‖ ≤ ‖y‖ * S.toReal := by
    intro w hw
    have h1 := hincE w
    rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSt),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
    refine h1.trans ?_
    gcongr
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := (segment_eq_image' ℝ x (x + y)) ▸ hw
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ0]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ1
  have hmvt := (convex_segment x (x + y)).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => hdiff w) hinc (left_mem_segment ℝ x (x + y)) (right_mem_segment ℝ x (x + y))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
  calc ENNReal.ofReal |f (x + y) - f x - fderiv ℝ f x y| ≤ ENNReal.ofReal (‖y‖ * S.toReal * ‖y‖) :=
        ENNReal.ofReal_le_ofReal hmvt
    _ = ENNReal.ofReal (‖y‖ ^ 2) * S := by
        rw [show ‖y‖ * S.toReal * ‖y‖ = ‖y‖ ^ 2 * S.toReal by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hSt]
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace
namespace LevyU
variable {d : ℕ}
lemma slice_hasFDerivAt {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u (t, x)) :
    HasFDerivAt (fun y => u (t, y))
      ((fderiv ℝ u (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ((t, y) : ℝ × _))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x := hasFDerivAt_prodMk_right t x
  exact hu.hasFDerivAt.comp x h1
lemma slice_fderiv {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : Differentiable ℝ u) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => u (t, y)) x v = dir ((0 : ℝ), v) u (t, x) := by
  rw [(slice_hasFDerivAt (hu (t, x))).fderiv]; rfl
lemma slice_fderiv_fun {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : Differentiable ℝ u) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (fun y => fderiv ℝ (fun y' => u (t, y')) y v) = fun y => dir ((0 : ℝ), v) u (t, y) := by
  funext y; exact slice_fderiv hu t y v
lemma slice_fderiv2 {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ)
    (x v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => u (t, y')) y v) x w =
      dir ((0 : ℝ), w) (dir ((0 : ℝ), v) u) (t, x) := by
  rw [slice_fderiv_fun (hu.differentiable (by norm_num)) t v]
  have hd : Differentiable ℝ (dir ((0 : ℝ), v) u) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num)
  exact slice_fderiv hd t x w
lemma time_deriv {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : Differentiable ℝ u) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => u (s, x)) t = dir (eT d) u (t, x) := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × EuclideanSpace ℝ (Fin d))) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h2 := (hu (t, x)).hasFDerivAt.comp_hasDerivAt t h1
  exact h2.deriv
lemma eX_eq (i : Fin d) : eX i = ((0 : ℝ), ee i) := rfl
lemma bilin_le (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    |B v w| ≤ ‖v‖ * ‖w‖ * ∑ k, ∑ l, |B (ee k) (ee l)| := by
  have h1 : ‖B v‖ ≤ ∑ l, |B v (ee l)| := norm_clm_le_sum (B v)
  have h2 : ∀ l, |B v (ee l)| ≤ ‖v‖ * ∑ k, |B (ee k) (ee l)| := by
    intro l
    have := norm_clm_le_sum ((ContinuousLinearMap.apply ℝ ℝ (ee l)).comp B)
    have h3 := ((ContinuousLinearMap.apply ℝ ℝ (ee l)).comp B).le_opNorm v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, Real.norm_eq_abs] at h3 this
    calc |B v (ee l)| ≤ ‖(ContinuousLinearMap.apply ℝ ℝ (ee l)).comp B‖ * ‖v‖ := h3
      _ ≤ (∑ k, |B (ee k) (ee l)|) * ‖v‖ := by gcongr
      _ = ‖v‖ * ∑ k, |B (ee k) (ee l)| := mul_comm _ _
  calc |B v w| = ‖B v w‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖B v‖ * ‖w‖ := (B v).le_opNorm w
    _ ≤ (∑ l, ‖v‖ * ∑ k, |B (ee k) (ee l)|) * ‖w‖ := by
        gcongr; exact h1.trans (Finset.sum_le_sum fun l _ => h2 l)
    _ = ‖v‖ * ‖w‖ * ∑ k, ∑ l, |B (ee k) (ee l)| := by
        rw [← Finset.mul_sum, Finset.sum_comm]; ring
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real Metric
open scoped ContDiff NNReal ENNReal
namespace LevyU
variable {d : ℕ}
lemma measurable_maxQ {G : ℝ × EuclideanSpace ℝ (Fin d) → ℂ} (hG : Measurable G) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) => maxQ (fun y => G (z.1, y)) z.2) := by
  unfold maxQ
  refine Measurable.iSup fun q => Measurable.iSup fun _ => ?_
  have hc : ∀ x : EuclideanSpace ℝ (Fin d), volume (ball x (q : ℝ)) = volume (ball (0 : EuclideanSpace ℝ (Fin d)) (q : ℝ)) :=
    fun x => Measure.addHaar_ball_center volume x (q : ℝ)
  simp_rw [hc]
  refine measurable_const.mul ?_
  have hset : MeasurableSet {w : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) | dist w.2 w.1.2 < (q : ℝ)} :=
    (isOpen_lt (continuous_snd.dist (continuous_snd.comp continuous_fst)) continuous_const).measurableSet
  have hf : Measurable (fun w : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      Set.indicator {w : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) | dist w.2 w.1.2 < (q : ℝ)}
        (fun w => ‖G (w.1.1, w.2)‖ₑ) w) :=
    (Measurable.enorm (hG.comp (measurable_fst.fst.prodMk measurable_snd))).indicator hset
  have := hf.lintegral_prod_right' (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have e : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ∫⁻ y in ball z.2 (q : ℝ), ‖G (z.1, y)‖ₑ) =
      fun z => ∫⁻ y, Set.indicator {w : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        dist w.2 w.1.2 < (q : ℝ)} (fun w => ‖G (w.1.1, w.2)‖ₑ) (z, y) := by
    funext z
    rw [← lintegral_indicator measurableSet_ball]; rfl
  rw [e]; exact this
lemma lintegral_maxQ_le {p' r : ℝ} (hp' : 0 < p') (hr : 1 < r) :
    ∃ A : ℝ≥0, ∀ F : EuclideanSpace ℝ (Fin d) → ℝ, Continuous (fun w => fderiv ℝ F w) →
      ∫⁻ x, maxQ (gpow p' F) x ^ r ≤ A * ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ (p' * r) := by
  obtain ⟨A, hA⟩ := DbarRegularity.maximalFunction_strongType d (ENNReal.ofReal r)
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hr)
  refine ⟨(A + 1) ^ r, fun F hF => ?_⟩
  have hr0 : 0 < r := by linarith
  have hgm : AEStronglyMeasurable (gpow p' F) volume := by
    unfold gpow
    exact (Complex.continuous_ofReal.comp ((hF.norm).rpow_const fun _ => Or.inr hp'.le)).aestronglyMeasurable
  have hrw : ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ (p' * r) = ∫⁻ x, ‖gpow p' F x‖ₑ ^ r := by
    refine lintegral_congr fun x => ?_
    rw [enorm_gpow hp'.le, ← ENNReal.rpow_mul]
  have hEL : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, eLpNorm f (ENNReal.ofReal r) volume = (∫⁻ x, f x ^ r) ^ (1 / r) := by
    intro f
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le]
    simp
  have hEL' : eLpNorm (gpow p' F) (ENNReal.ofReal r) volume = (∫⁻ x, ‖gpow p' F x‖ₑ ^ r) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr0.le]
  rw [hrw]
  by_cases hm : MemLp (gpow p' F) (ENNReal.ofReal r) volume
  · obtain ⟨-, hb⟩ := hA _ hm
    rw [hEL, hEL'] at hb
    have hb' : ((∫⁻ x, DbarRegularity.maximalFunction (gpow p' F) x ^ r) ^ (1 / r)) ^ r ≤
        ((A : ℝ≥0∞) * (∫⁻ x, ‖gpow p' F x‖ₑ ^ r) ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow hb hr0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
      ENNReal.rpow_one] at hb'
    calc ∫⁻ x, maxQ (gpow p' F) x ^ r ≤ ∫⁻ x, DbarRegularity.maximalFunction (gpow p' F) x ^ r :=
          lintegral_mono fun x => ENNReal.rpow_le_rpow (maxQ_le _ x) hr0.le
      _ ≤ (A : ℝ≥0∞) ^ r * ∫⁻ x, ‖gpow p' F x‖ₑ ^ r := hb'
      _ ≤ ((A + 1 : ℝ≥0) : ℝ≥0∞) ^ r * ∫⁻ x, ‖gpow p' F x‖ₑ ^ r := by
          gcongr; exact_mod_cast le_self_add
      _ = _ := by rw [ENNReal.coe_rpow_of_nonneg _ hr0.le]
  · have htop : eLpNorm (gpow p' F) (ENNReal.ofReal r) volume = ⊤ := by
      by_contra h; exact hm ⟨hgm, lt_top_iff_ne_top.2 h⟩
    rw [hEL'] at htop
    have : ∫⁻ x, ‖gpow p' F x‖ₑ ^ r = ⊤ := by
      by_contra h
      exact (ENNReal.rpow_ne_top_of_nonneg (by positivity) h) htop
    rw [this, ENNReal.mul_top]
    · exact le_top
    · exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos (by positivity)).ne'
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology
open scoped ContDiff
namespace LevyU
section
variable {α : Type} [MeasurableSpace α] (μ : Measure α)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma avg_comp_lie {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : F ≃ₗᵢ[ℝ] G) (k : α → ℝ) (φ : α → V) (h : V → F) :
    avg μ k φ (L ∘ h) = L ∘ avg μ k φ h := by
  funext z
  unfold avg
  simp only [Function.comp_apply]
  calc ∫ p, k p • L (h (z + φ p)) ∂μ = ∫ p, L.toLinearIsometry (k p • h (z + φ p)) ∂μ := by
        congr 1; funext p; simp
    _ = L (∫ p, k p • h (z + φ p) ∂μ) := L.toLinearIsometry.integral_comp_comm _
lemma iteratedFDeriv_avg {k : α → ℝ} (hk : Integrable k μ) {φ : α → V} (hφ : AEStronglyMeasurable φ μ)
    (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (h : V → F), ContDiff ℝ ∞ h → HasCompactSupport h →
      iteratedFDeriv ℝ n (avg μ k φ h) = avg μ k φ (iteratedFDeriv ℝ n h) := by
  induction n with
  | zero =>
    intro F _ _ _ h hh hs
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, avg_comp_lie]
  | succ n ih =>
    intro F _ _ _ h hh hs
    have hD : ContDiff ℝ 1 (iteratedFDeriv ℝ n h) :=
      hh.iteratedFDeriv_right (m := 1) (i := n) (by rw [← Nat.cast_one, ← Nat.cast_add]; exact_mod_cast le_top)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih h hh hs,
      fderiv_avg μ hk hφ hD (hs.iteratedFDeriv n)]
    exact (avg_comp_lie μ (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) F).symm k φ
      (fderiv ℝ (iteratedFDeriv ℝ n h))).symm
lemma norm_iteratedFDeriv_avg_le {k : α → ℝ} (hk : Integrable k μ) {φ : α → V}
    (hφ : AEStronglyMeasurable φ μ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : V → F) (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (n : ℕ) :
    ∃ B, ∀ z, ‖iteratedFDeriv ℝ n (avg μ k φ h) z‖ ≤ B := by
  obtain ⟨B, -, hB⟩ := bdd_of_cs (hh.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top))
    (hs.iteratedFDeriv n)
  exact ⟨(∫ p, |k p| ∂μ) * B, fun z => by
    rw [iteratedFDeriv_avg μ hk hφ n h hh hs]; exact norm_avg_le μ hk φ hB z⟩
end
variable {d : ℕ}
lemma pot_iteratedFDeriv_bdd {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (N : ℕ) :
    ∃ B, ∀ k : ℕ, k ≤ N → ∀ z, ‖iteratedFDeriv ℝ k (pot lam g) z‖ ≤ B := by
  have hφ : AEStronglyMeasurable (shf d) (mus d) := continuous_shf.aestronglyMeasurable
  choose B hB using fun k : ℕ => norm_iteratedFDeriv_avg_le (mus d) (integrable_wt hlam) hφ g hg hs k
  refine ⟨∑ k ∈ Finset.range (N + 1), |B k|, fun k hk z => ?_⟩
  calc ‖iteratedFDeriv ℝ k (pot lam g) z‖ ≤ B k := hB k z
    _ ≤ |B k| := le_abs_self _
    _ ≤ ∑ k ∈ Finset.range (N + 1), |B k| :=
        Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real Metric
open scoped ContDiff NNReal ENNReal
namespace LevyU
variable {d : ℕ}
noncomputable def D2s (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (k l : Fin d) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ (fun y' => u (t, y')) y (ee l)) x (ee k)
lemma contDiff_pot2 {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) : ContDiff ℝ 2 (pot lam g) :=
  (contDiff_pot hlam hg hs).of_le (by norm_cast)
lemma grad_slice_pot {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    fderiv ℝ (fun y => pot lam g (t, y)) x (ee l) = pot lam (dir (eX l) g) (t, x) := by
  rw [slice_fderiv ((contDiff_pot2 hlam hg hs).differentiable (by norm_num)), ← eX_eq, dir_pot hlam _ hg hs]
lemma D2s_pot {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k l : Fin d) :
    D2s (pot lam g) t x k l = pot lam (dir (eX k) (dir (eX l) g)) (t, x) := by
  unfold D2s
  rw [slice_fderiv2 (contDiff_pot2 hlam hg hs), ← eX_eq, ← eX_eq, dir_pot hlam _ hg hs,
    dir_pot hlam _ (contDiff_dir _ hg) (hasCompactSupport_dir _ hs)]
lemma pot_sum {lam : ℝ} (hlam : 0 < lam) {ι : Type} (s : Finset ι) (f : ι → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ i, Continuous (f i)) (hB : ∀ i, ∃ B, ∀ w, |f i w| ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    pot lam (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, pot lam (f i) z := by
  unfold pot avg
  simp_rw [Finset.smul_sum]
  refine integral_finsetSum s fun i _ => ?_
  obtain ⟨B, hB⟩ := hB i
  refine Integrable.mono' ((integrable_wt hlam).mul_const B) ?_ (Eventually.of_forall fun p => ?_)
  · exact (integrable_wt hlam).aestronglyMeasurable.smul
      ((hf i).comp_aestronglyMeasurable (aestronglyMeasurable_const.add continuous_shf.aestronglyMeasurable))
  · rw [norm_smul, Real.norm_of_nonneg (wt_nonneg _ _), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _) (wt_nonneg _ _)
theorem pot_pde_slice {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => pot lam g (s, x)) t + (1 / 2) * ∑ k, D2s (pot lam g) t x k k -
      lam * pot lam g (t, x) = - g (t, x) := by
  have h := pot_pde hlam hg hs (t, x)
  rw [time_deriv ((contDiff_pot2 hlam hg hs).differentiable (by norm_num)), dir_pot hlam _ hg hs]
  simp_rw [D2s_pot hlam hg hs]
  have hl : pot lam (lapX g) (t, x) = ∑ k, pot lam (dir (eX k) (dir (eX k) g)) (t, x) := by
    unfold lapX
    exact pot_sum hlam Finset.univ (fun k => dir (eX k) (dir (eX k) g))
      (fun k => (contDiff_dir _ (contDiff_dir _ hg)).continuous)
      (fun k => bdd_dir (contDiff_dir _ hg) (hasCompactSupport_dir _ hs) (eX k)) (t, x)
  rw [← hl]; exact h
lemma maxQ_le_of_bound {F : EuclideanSpace ℝ (Fin d) → ℝ} {p' B : ℝ} (hp' : 0 ≤ p')
    (hB : ∀ w, ‖fderiv ℝ F w‖ ≤ B) (x : EuclideanSpace ℝ (Fin d)) :
    maxQ (gpow p' F) x ≤ ENNReal.ofReal (B ^ p') := by
  unfold maxQ
  refine iSup₂_le fun q hq => ?_
  have hV0 : volume (ball x (q : ℝ)) ≠ 0 := (measure_ball_pos volume x hq).ne'
  have hVt : volume (ball x (q : ℝ)) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : ∫⁻ y in ball x (q : ℝ), ‖gpow p' F y‖ₑ ≤ volume (ball x (q : ℝ)) * ENNReal.ofReal (B ^ p') := by
    calc ∫⁻ y in ball x (q : ℝ), ‖gpow p' F y‖ₑ ≤ ∫⁻ y in ball x (q : ℝ), ENNReal.ofReal (B ^ p') := by
          refine lintegral_mono fun y => ?_
          rw [enorm_gpow hp', ← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp']
          exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) (hB y) hp')
      _ = _ := by rw [setLIntegral_const, mul_comm]
  calc (volume (ball x (q : ℝ)))⁻¹ * ∫⁻ y in ball x (q : ℝ), ‖gpow p' F y‖ₑ
      ≤ (volume (ball x (q : ℝ)))⁻¹ * (volume (ball x (q : ℝ)) * ENNReal.ofReal (B ^ p')) := by gcongr
    _ = ENNReal.ofReal (B ^ p') := by rw [← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
lemma fderiv_grad_slice_bdd {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (j : Fin d) :
    ∃ B, ∀ t w, ‖fderiv ℝ (fun y => fderiv ℝ (fun y' => pot lam g (t, y')) y (ee j)) w‖ ≤ B := by
  choose B hB using fun k : Fin d => bdd_dir (contDiff_dir _ hg) (hasCompactSupport_dir _ hs) (eX k)
  refine ⟨∑ k, |B k| / lam, fun t w => ?_⟩
  refine (norm_clm_le_sum _).trans (Finset.sum_le_sum fun k _ => ?_)
  have := D2s_pot hlam hg hs t w k j
  unfold D2s at this
  rw [this]
  exact (abs_pot_le hlam (fun z => (hB k z).trans (le_abs_self _)) _)
lemma morT_ne_top {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) {p' : ℝ} (hp' : 0 < p') (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : morT p' (fun y => pot lam g (t, y)) x ≠ ⊤ := by
  unfold morT
  refine ENNReal.sum_ne_top.2 fun j _ => ?_
  obtain ⟨B, hB⟩ := fderiv_grad_slice_bdd hlam hg hs j
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B ^ p')) (maxQ_le_of_bound hp'.le (fun w => hB t w) x))
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace NNReal ENNReal
namespace LevyU
variable {d : ℕ}
theorem pot_D2_lp (a b : Fin d) (p : ℝ) (hp : 1 < p) : ∃ A : ℝ≥0, ∀ lam : ℝ, 0 < lam →
    ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      eLpNorm (pot lam (dir (eX b) (dir (eX a) g))) (ENNReal.ofReal p) volume ≤
        A * eLpNorm g (ENNReal.ofReal p) volume :=
  EthierKurtz.heat_potential_D2_lp d a b p hp
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace NNReal ENNReal
namespace LevyU
variable {d : ℕ}
lemma eLpNorm_avg_le {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {k : α → ℝ} (hk : Integrable k μ) {φ : α → ℝ × EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ z, |g z| ≤ B)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    eLpNorm (avg μ k φ g) q volume ≤ (∫⁻ p, ‖k p‖ₑ ∂μ) * eLpNorm g q volume := by
  have hF : AEStronglyMeasurable (Function.uncurry fun (x : ℝ × EuclideanSpace ℝ (Fin d)) (p : α) =>
      k p * g (x + φ p)) ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).prod μ) := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact hk.aestronglyMeasurable.comp_snd
    · exact (hg.measurable.comp (measurable_fst.add (hφ.comp measurable_snd))).aestronglyMeasurable
  have hFi : ∀ᵐ x ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))), Integrable (fun p => k p * g (x + φ p)) μ := by
    refine Eventually.of_forall fun x => Integrable.mono' (hk.abs.mul_const B)
      (hk.aestronglyMeasurable.mul (hg.measurable.comp (measurable_const.add hφ)).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  have h := MeasureTheory.eLpNorm_integral_le_lintegral volume μ hq hqt _ hF hFi
  have e1 : avg μ k φ g = fun x => ∫ p, k p * g (x + φ p) ∂μ := by
    funext x; unfold avg; simp [smul_eq_mul]
  rw [e1]
  refine h.trans (le_of_eq ?_)
  haveI : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [← lintegral_mul_const'' _ hk.aestronglyMeasurable.enorm]
  refine lintegral_congr fun p => ?_
  have e2 : (fun x => k p * g (x + φ p)) = k p • (g ∘ fun x => x + φ p) := by
    funext x; simp [smul_eq_mul]
  rw [e2, eLpNorm_const_smul, eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
    (measurePreserving_add_right volume (φ p))]
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace NNReal ENNReal
namespace LevyU
variable {d : ℕ}
noncomputable def kgrad (lam : ℝ) (i : Fin d) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (p.1 ^ ((1 / 2 : ℝ) - 1) * exp (-(lam * p.1))) * (gam d p.2 * ⟪p.2, EuclideanSpace.single i (1:ℝ)⟫)
lemma integrableOn_rpow_exp {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun s : ℝ => s ^ ((1 / 2 : ℝ) - 1) * exp (-(lam * s))) (Set.Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)
  have h2 : IntegrableOn (fun s : ℝ => s ^ ((1 / 2 : ℝ) - 1) * exp (-(lam * s))) (Set.Ioi 0) := by
    have := (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := lam) (by norm_num) hlam)
    by_contra hc
    rw [integral_undef hc] at this
    have hg := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1 / 2)
    have : (0:ℝ) < (1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by positivity
    linarith
  exact h2
lemma integrable_gam_inner (i : Fin d) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) => gam d y * ⟪y, EuclideanSpace.single i (1:ℝ)⟫) := by
  refine Integrable.mono' integrable_norm_gam
    (continuous_gam.mul (continuous_id.inner continuous_const)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gam_pos y)]
  have := abs_real_inner_le_norm y (EuclideanSpace.single i (1:ℝ))
  rw [PiLp.norm_single, norm_one, mul_one] at this
  nlinarith [gam_pos (d := d) y]
lemma integrable_kgrad {lam : ℝ} (hlam : 0 < lam) (i : Fin d) : Integrable (kgrad lam i) (mus d) :=
  Integrable.mul_prod (f := fun s : ℝ => s ^ ((1 / 2 : ℝ) - 1) * exp (-(lam * s)))
    (integrableOn_rpow_exp hlam) (integrable_gam_inner i)
lemma lintegral_kgrad_le {lam : ℝ} (hlam : 0 < lam) (i : Fin d) :
    ∫⁻ p, ‖kgrad lam i p‖ₑ ∂(mus d) ≤
      ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) * ∫ y, ‖y‖ * gam d y) := by
  rw [← ofReal_integral_norm_eq_lintegral_enorm (integrable_kgrad hlam i)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (fun p => ‖kgrad lam i p‖) = fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      |p.1 ^ ((1 / 2 : ℝ) - 1) * exp (-(lam * p.1))| * |gam d p.2 * ⟪p.2, EuclideanSpace.single i (1:ℝ)⟫| := by
    funext p; rw [Real.norm_eq_abs, kgrad, abs_mul]
  rw [e]; unfold mus
  rw [integral_prod_mul (f := fun s : ℝ => |s ^ ((1 / 2 : ℝ) - 1) * exp (-(lam * s))|)
    (g := fun y => |gam d y * ⟪y, EuclideanSpace.single i (1:ℝ)⟫|)]
  have h1 : ∫ s in Set.Ioi 0, |s ^ ((1 / 2 : ℝ) - 1) * exp (-(lam * s))| = (1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hlam]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs' : (0:ℝ) < s := hs
    exact abs_of_nonneg (mul_nonneg (rpow_nonneg hs'.le _) (exp_pos _).le)
  have h2 : ∫ y, |gam d y * ⟪y, EuclideanSpace.single i (1:ℝ)⟫| ≤ ∫ y, ‖y‖ * gam d y := by
    refine integral_mono (integrable_gam_inner i).abs integrable_norm_gam (fun y => ?_)
    rw [abs_mul, abs_of_pos (gam_pos y)]
    have := abs_real_inner_le_norm y (EuclideanSpace.single i (1:ℝ))
    rw [PiLp.norm_single, norm_one, mul_one] at this
    nlinarith [gam_pos (d := d) y]
  rw [h1]
  have : 0 ≤ (1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1 / 2); positivity
  calc (1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) * ∫ y, |gam d y * ⟪y, EuclideanSpace.single i (1:ℝ)⟫|
      ≤ (1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) * ∫ y, ‖y‖ * gam d y := by gcongr
end LevyU
namespace LevyU
variable {d : ℕ}
lemma grad_pot_eq {lam : ℝ} (hlam : 0 < lam) (i : Fin d) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    dir (eX i) (pot lam g) = avg (mus d) (kgrad lam i) (shf d) g := by
  rw [dir_pot hlam _ hg hs]
  funext z
  obtain ⟨B, hB⟩ := bdd_g hg hs
  obtain ⟨Bi, hBi⟩ := bdd_dir hg hs (eX i)
  rw [pot_eq_Fs hlam (contDiff_dir _ hg).continuous hBi]
  unfold avg mus
  have hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => kgrad lam i p • g (z + shf d p)) (mus d) := by
    refine Integrable.mono' ((integrable_kgrad hlam i).abs.mul_const B)
      ((integrable_kgrad hlam i).aestronglyMeasurable.smul (hg.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add continuous_shf.aestronglyMeasurable))) (Eventually.of_forall fun p => ?_)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  rw [integral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs0 => ?_)
  have hs' : (0:ℝ) < s := hs0
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs'
  have hC1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) => g (z + (s, Real.sqrt s • y))) :=
    (hg.of_le (by norm_cast)).comp (by fun_prop)
  obtain ⟨B1, -, hB1⟩ := bdd_of_cs (hg.continuous_fderiv (by simp)) (hs.fderiv (𝕜 := ℝ))
  have hD : ∀ y, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => g (z + (s, Real.sqrt s • y)))
      ((fderiv ℝ g (z + (s, Real.sqrt s • y))).comp
        (Real.sqrt s • ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) y := fun y =>
    ((hg.differentiable (by simp)) _).hasFDerivAt.comp y (hasFDerivAt_aff z s y)
  have ibp := gauss_ibp _ hC1 (B0 := B)
    (B1 := B1 * ‖Real.sqrt s • ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))‖)
    (fun y => hB _) (fun y => by
      rw [(hD y).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hB1 _) (norm_nonneg _)))
    (EuclideanSpace.single i (1:ℝ))
  have e2 : ∫ y, gam d y * fderiv ℝ (fun y => g (z + (s, Real.sqrt s • y))) y (EuclideanSpace.single i 1) =
      Real.sqrt s * Fs (dir (eX i) g) z s := by
    unfold Fs; rw [← integral_const_mul]; congr 1; funext y
    rw [(hD y).fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, ContinuousLinearMap.inr_apply, map_smul, smul_eq_mul, dir, eX]
    ring
  rw [e2] at ibp
  simp only [kgrad, shf, smul_eq_mul]
  have e3 : ∫ y, s ^ ((1 / 2 : ℝ) - 1) * exp (-(lam * s)) * (gam d y * ⟪y, EuclideanSpace.single i (1:ℝ)⟫) *
      g (z + (s, Real.sqrt s • y)) = s ^ ((1 / 2 : ℝ) - 1) * exp (-(lam * s)) *
        ∫ y, gam d y * (⟪y, EuclideanSpace.single i (1:ℝ)⟫ * g (z + (s, Real.sqrt s • y))) := by
    rw [← integral_const_mul]; congr 1; funext y; ring
  rw [e3, ibp]
  have e4 : s ^ ((1 / 2 : ℝ) - 1) * Real.sqrt s = 1 := by
    rw [Real.sqrt_eq_rpow, ← rpow_add hs']; norm_num
  calc exp (-(lam * s)) * Fs (dir (eX i) g) z s
      = (s ^ ((1 / 2 : ℝ) - 1) * Real.sqrt s) * exp (-(lam * s)) * Fs (dir (eX i) g) z s := by rw [e4]; ring
    _ = _ := by ring
theorem pot_grad_lp {lam : ℝ} (hlam : 0 < lam) (i : Fin d) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤) :
    eLpNorm (dir (eX i) (pot lam g)) q volume ≤
      ENNReal.ofReal ((1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) * ∫ y, ‖y‖ * gam d y) *
        eLpNorm g q volume := by
  obtain ⟨B, hB⟩ := bdd_g hg hs
  rw [grad_pot_eq hlam i hg hs]
  exact (eLpNorm_avg_le (mus d) (integrable_kgrad hlam i) continuous_shf.measurable hg.continuous hB hq hqt).trans
    (by gcongr; exact lintegral_kgrad_le hlam i)
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace NNReal ENNReal
namespace LevyU
variable {d : ℕ}
lemma ae_mus_pos : ∀ᵐ p ∂(mus d), 0 < p.1 := by
  unfold mus
  exact Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst)
    (ae_restrict_mem measurableSet_Ioi) |>.mono fun p hp => hp
lemma lintegral_comp_smul_E {c : ℝ} (hc : 0 < c) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f (c • y) = ENNReal.ofReal (c ^ d)⁻¹ * ∫⁻ y, f y := by
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) => c • y) := measurable_const_smul c
  rw [← lintegral_map hf hm, Measure.map_addHaar_smul _ hc.ne', lintegral_smul_measure,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]
lemma lintegral_jac_le (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hg : Continuous g) {q : ℝ} (hq : 0 < q)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ∫⁻ p, ENNReal.ofReal (p.1 ^ ((d : ℝ) / 2)) * ‖g (z + shf d p)‖ₑ ^ q ∂(mus d) ≤
      ∫⁻ w, ‖g w‖ₑ ^ q := by
  have hmeas : Measurable (fun w : ℝ × EuclideanSpace ℝ (Fin d) => ‖g w‖ₑ ^ q) :=
    (hg.measurable.enorm).pow_const q
  unfold mus
  rw [lintegral_prod _ (by
    refine (Measurable.aemeasurable ?_)
    exact (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
      (hmeas.comp (measurable_const.add continuous_shf.measurable)))]
  have inner : ∀ s : ℝ, 0 < s → ∫⁻ y, ENNReal.ofReal (s ^ ((d : ℝ) / 2)) * ‖g (z + shf d (s, y))‖ₑ ^ q =
      ∫⁻ v, ‖g (z.1 + s, v)‖ₑ ^ q := by
    intro s hs
    have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hf : Measurable (fun v : EuclideanSpace ℝ (Fin d) => ‖g (z.1 + s, z.2 + v)‖ₑ ^ q) :=
      hmeas.comp (by fun_prop)
    have e1 : (fun y => ‖g (z + shf d (s, y))‖ₑ ^ q) = fun y => (fun v => ‖g (z.1 + s, z.2 + v)‖ₑ ^ q) (Real.sqrt s • y) := by
      funext y; simp only [shf]; rfl
    rw [e1, lintegral_comp_smul_E hsq hf, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have e2 : s ^ ((d : ℝ) / 2) * (Real.sqrt s ^ d)⁻¹ = 1 := by
      rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hs.le]; field_simp
    rw [e2, ENNReal.ofReal_one, one_mul]
    exact lintegral_add_left_eq_self (fun v => ‖g (z.1 + s, v)‖ₑ ^ q) z.2
  calc ∫⁻ s in Set.Ioi 0, ∫⁻ y, ENNReal.ofReal ((s, y).1 ^ ((d : ℝ) / 2)) * ‖g (z + shf d (s, y))‖ₑ ^ q
      = ∫⁻ s in Set.Ioi 0, ∫⁻ v, ‖g (z.1 + s, v)‖ₑ ^ q :=
        setLIntegral_congr_fun measurableSet_Ioi (fun s hs => inner s hs)
    _ ≤ ∫⁻ s, ∫⁻ v, ‖g (z.1 + s, v)‖ₑ ^ q := setLIntegral_le_lintegral _ _
    _ = ∫⁻ s, ∫⁻ v, ‖g (s, v)‖ₑ ^ q :=
        lintegral_add_left_eq_self (fun s => ∫⁻ v, ‖g (s, v)‖ₑ ^ q) z.1
    _ = ∫⁻ w, ‖g w‖ₑ ^ q := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
lemma gam_le (y : EuclideanSpace ℝ (Fin d)) : gam d y ≤ (2 * π) ^ (-(d : ℝ) / 2) := by
  unfold gam
  have : exp (-(1 / 2) * ‖y‖ ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y‖])
  have h0 : 0 ≤ (2 * π) ^ (-(d : ℝ) / 2) := by positivity
  nlinarith
lemma lintegral_gam_rpow_le {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ y, ENNReal.ofReal (gam d y ^ r) ≤ ENNReal.ofReal (((2 * π) ^ (-(d : ℝ) / 2)) ^ (r - 1)) := by
  set K := (2 * π) ^ (-(d : ℝ) / 2)
  calc ∫⁻ y, ENNReal.ofReal (gam d y ^ r) ≤ ∫⁻ y, ENNReal.ofReal (K ^ (r - 1)) * ENNReal.ofReal (gam d y) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hg := gam_pos (d := d) y
        have e : gam d y ^ r = gam d y ^ (r - 1) * gam d y := by
          rw [← rpow_add_one hg.ne']; ring_nf
        rw [e]
        gcongr
        exact gam_le y
    _ = ENNReal.ofReal (K ^ (r - 1)) * ENNReal.ofReal (∫ y, gam d y) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal integrable_gam (Eventually.of_forall fun y => (gam_pos y).le)]
    _ = ENNReal.ofReal (K ^ (r - 1)) := by rw [integral_gam, ENNReal.ofReal_one, mul_one]
lemma lintegral_rpow_exp_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal (s ^ (a - 1) * exp (-(b * s))) =
      ENNReal.ofReal ((1 / b) ^ a * Real.Gamma a) := by
  have hI : IntegrableOn (fun s : ℝ => s ^ (a - 1) * exp (-(b * s))) (Set.Ioi 0) := by
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb
    by_contra hc
    rw [integral_undef hc] at this
    have hg := Real.Gamma_pos_of_pos ha
    have : (0:ℝ) < (1 / b) ^ a * Real.Gamma a := by positivity
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hI, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_nonneg (rpow_nonneg (le_of_lt hs) _) (exp_pos _).le
theorem pot_sup_le {q : ℝ} (hq1 : 1 < q) (hqd : (d : ℝ) + 2 < 2 * q) {lam : ℝ} (hlam : 0 < lam)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖pot lam g z‖ₑ ≤
      (ENNReal.ofReal ((1 / (lam * (q / (q - 1)))) ^ (1 - (d : ℝ) / (2 * (q - 1))) *
          Real.Gamma (1 - (d : ℝ) / (2 * (q - 1)))) *
        ENNReal.ofReal (((2 * π) ^ (-(d : ℝ) / 2)) ^ (q / (q - 1) - 1))) ^ (1 / (q / (q - 1))) *
      eLpNorm g (ENNReal.ofReal q) volume := by
  set r := q / (q - 1) with hr
  have hq0 : 0 < q := by linarith
  have hq1' : 0 < q - 1 := by linarith
  have hconj : r.HolderConjugate q := (Real.HolderConjugate.conjExponent hq1).symm
  have hr1 : 1 < r := hconj.lt
  set a := (d : ℝ) / (2 * q) with ha
  have ha0 : 0 ≤ a := by positivity
  set a' := 1 - (d : ℝ) / (2 * (q - 1)) with ha'
  have hara : a * r = (d : ℝ) / (2 * (q - 1)) := by
    rw [ha, hr]; field_simp
  have ha'pos : 0 < a' := by
    rw [ha', sub_pos, div_lt_one (by positivity)]; linarith
  have hA : ‖pot lam g z‖ₑ ≤ ∫⁻ p, ENNReal.ofReal (wt d lam p) * ‖g (z + shf d p)‖ₑ ∂(mus d) := by
    unfold pot avg
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun p => ?_
    rw [enorm_smul, Real.enorm_of_nonneg (wt_nonneg lam p)]
  set F1 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p => ENNReal.ofReal (wt d lam p * p.1 ^ (-a))
  set F2 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p => ENNReal.ofReal (p.1 ^ a) * ‖g (z + shf d p)‖ₑ
  have hmeasw : Measurable (wt d lam) := by unfold wt gam; fun_prop
  have hF1m : AEMeasurable F1 (mus d) := by
    refine (ENNReal.measurable_ofReal.comp (hmeasw.mul (measurable_fst.pow_const _))).aemeasurable
  have hF2m : AEMeasurable F2 (mus d) := by
    refine ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
      (hg.measurable.enorm.comp (measurable_const.add continuous_shf.measurable))).aemeasurable
  have hB : ∫⁻ p, ENNReal.ofReal (wt d lam p) * ‖g (z + shf d p)‖ₑ ∂(mus d) = ∫⁻ p, (F1 * F2) p ∂(mus d) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mus_pos] with p hp
    simp only [Pi.mul_apply, F1, F2]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (wt_nonneg lam p) (rpow_nonneg hp.le _)), mul_assoc,
      ← rpow_add hp, neg_add_cancel, rpow_zero, mul_one]
  have hC := ENNReal.lintegral_mul_le_Lp_mul_Lq (mus d) hconj hF1m hF2m
  have hD : ∫⁻ p, F2 p ^ q ∂(mus d) ≤ ∫⁻ w, ‖g w‖ₑ ^ q := by
    refine le_trans (le_of_eq ?_) (lintegral_jac_le g hg hq0 z)
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mus_pos] with p hp
    simp only [F2]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg hp.le _) hq0.le,
      ← rpow_mul hp.le, ha]
    congr 3; field_simp
  have hDn : (∫⁻ w, ‖g w‖ₑ ^ q) ^ (1 / q) = eLpNorm g (ENNReal.ofReal q) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le]
  have hE : ∫⁻ p, F1 p ^ r ∂(mus d) ≤
      ENNReal.ofReal ((1 / (lam * r)) ^ a' * Real.Gamma a') *
        ENNReal.ofReal (((2 * π) ^ (-(d : ℝ) / 2)) ^ (r - 1)) := by
    have e1 : ∫⁻ p, F1 p ^ r ∂(mus d) = ∫⁻ p, ENNReal.ofReal (p.1 ^ (a' - 1) * exp (-((lam * r) * p.1))) *
        ENNReal.ofReal (gam d p.2 ^ r) ∂(mus d) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_mus_pos] with p hp
      simp only [F1]
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (wt_nonneg lam p) (rpow_nonneg hp.le _)) (by linarith),
        ← ENNReal.ofReal_mul (mul_nonneg (rpow_nonneg hp.le _) (exp_pos _).le)]
      congr 1
      unfold wt
      rw [mul_rpow (mul_nonneg (exp_pos _).le (gam_pos _).le) (rpow_nonneg hp.le _),
        mul_rpow (exp_pos _).le (gam_pos _).le, ← exp_mul, ← rpow_mul hp.le]
      have : -a * r = a' - 1 := by rw [ha']; linarith [hara]
      rw [this]; ring_nf
    rw [e1]
    unfold mus
    rw [lintegral_prod_mul (f := fun s : ℝ => ENNReal.ofReal (s ^ (a' - 1) * exp (-((lam * r) * s))))
      (g := fun y => ENNReal.ofReal (gam d y ^ r)) (by fun_prop) (by unfold gam; fun_prop),
      lintegral_rpow_exp_Ioi ha'pos (by positivity)]
    gcongr
    exact lintegral_gam_rpow_le hr1.le
  calc ‖pot lam g z‖ₑ ≤ _ := hA
    _ = _ := hB
    _ ≤ _ := hC
    _ ≤ (ENNReal.ofReal ((1 / (lam * r)) ^ a' * Real.Gamma a') *
          ENNReal.ofReal (((2 * π) ^ (-(d : ℝ) / 2)) ^ (r - 1))) ^ (1 / r) *
        (∫⁻ w, ‖g w‖ₑ ^ q) ^ (1 / q) := by
        gcongr
    _ = _ := by rw [hDn]
theorem pot_sup_le' {q : ℝ} (hq1 : 1 < q) (hqd : (d : ℝ) + 2 < 2 * q) :
    ∃ C e : ℝ, 0 ≤ C ∧ 0 < e ∧ ∀ lam : ℝ, 0 < lam → ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous g → ∀ z, ‖pot lam g z‖ₑ ≤ ENNReal.ofReal (C * lam ^ (-e)) * eLpNorm g (ENNReal.ofReal q) volume := by
  set r := q / (q - 1) with hr
  have hq1' : 0 < q - 1 := by linarith
  have hr0 : 0 < r := by positivity
  set a' := 1 - (d : ℝ) / (2 * (q - 1)) with ha'
  have ha'pos : 0 < a' := by
    rw [ha', sub_pos, div_lt_one (by positivity)]; linarith
  set Y := ((2 * π) ^ (-(d : ℝ) / 2)) ^ (r - 1)
  have hY : 0 ≤ Y := by positivity
  have hG := Real.Gamma_pos_of_pos ha'pos
  refine ⟨((1 / r) ^ a' * Real.Gamma a' * Y) ^ (1 / r), a' / r, by positivity, by positivity, fun lam hlam g hg z => ?_⟩
  refine (pot_sup_le hq1 hqd hlam hg z).trans (le_of_eq ?_)
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  have e1 : (1 / (lam * r)) ^ a' = (1 / r) ^ a' * lam ^ (-a') := by
    rw [show 1 / (lam * r) = (1 / r) * lam⁻¹ by field_simp, mul_rpow (by positivity) (by positivity),
      inv_rpow hlam.le, rpow_neg hlam.le]
  rw [e1, show (1 / r) ^ a' * lam ^ (-a') * Real.Gamma a' * Y = ((1 / r) ^ a' * Real.Gamma a' * Y) * lam ^ (-a') by ring,
    mul_rpow (by positivity) (by positivity), ← rpow_mul hlam.le]
  congr 2; rw [hr]; field_simp
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real Metric
open scoped ContDiff NNReal ENNReal
namespace LevyU
variable {d : ℕ}
noncomputable def Hdom (p' : ℝ) (K : ℝ≥0) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ k, ∑ l, |D2s u z.1 z.2 k l|) + ((K : ℝ≥0∞) * morT p' (fun y => u (z.1, y)) z.2).toReal
lemma Hdom_nonneg (p' : ℝ) (K : ℝ≥0) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (z) : 0 ≤ Hdom p' K u z :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ENNReal.toReal_nonneg
lemma D2s_le_Hdom (p' : ℝ) (K : ℝ≥0) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t x) :
    ∑ k, ∑ l, |D2s u t x k l| ≤ Hdom p' K u (t, x) :=
  le_add_of_nonneg_right ENNReal.toReal_nonneg
lemma slice_contDiff2 {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (t : ℝ) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => pot lam g (t, y)) :=
  (contDiff_pot2 hlam hg hs).comp (contDiff_prodMk_right t)
theorem taylor_Hdom {p' : ℝ} (hd : 0 < d) (hdp : (d : ℝ) < p') :
    ∃ K : ℝ≥0, ∀ lam : ℝ, 0 < lam → ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g →
      HasCompactSupport g → ∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)),
        |pot lam g (t, x + y) - pot lam g (t, x) - fderiv ℝ (fun x' => pot lam g (t, x')) x y| ≤
          ‖y‖ ^ 2 * Hdom p' K (pot lam g) (t, x) := by
  obtain ⟨K, hK⟩ := taylor_morrey (p := p') hd hdp
  refine ⟨K, fun lam hlam g hg hs t x y => ?_⟩
  have hp' : 0 < p' := lt_of_le_of_lt (Nat.cast_nonneg d) hdp
  have h1 := hK _ (slice_contDiff2 hlam hg hs t) x y
  have hfin : (K : ℝ≥0∞) * morT p' (fun y => pot lam g (t, y)) x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (morT_ne_top hlam hg hs hp' t x)
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  refine h2.trans ?_
  gcongr
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
lemma fderiv_grad_slice_eq {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (j : Fin d)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => u (t, y')) y (ee j)) w =
      (fderiv ℝ (dir (eX j) u) (t, w)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := by
  rw [slice_fderiv_fun (hu.differentiable (by norm_num)) t (ee j), ← eX_eq]
  have hd : Differentiable ℝ (dir (eX j) u) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num)
  exact (slice_hasFDerivAt (hd (t, w))).fderiv
lemma continuous_fderiv_grad_slice {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ ∞ u) (j : Fin d) :
    Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun y => fderiv ℝ (fun y' => u (z.1, y')) y (ee j)) z.2) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_cast)
  simp_rw [fderiv_grad_slice_eq hu2 j]
  have hc : Continuous (fderiv ℝ (dir (eX j) u)) :=
    (contDiff_dir (eX j) hu).continuous_fderiv (by simp)
  exact Continuous.clm_comp (hc.comp (continuous_fst.prodMk continuous_snd)) continuous_const
lemma measurable_Hdom {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) {p' : ℝ} (hp' : 0 < p') (K : ℝ≥0) :
    Measurable (Hdom p' K (pot lam g)) := by
  unfold Hdom
  refine Measurable.add ?_ ?_
  · refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => ?_
    have : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => |D2s (pot lam g) z.1 z.2 k l|) =
        fun z => |pot lam (dir (eX k) (dir (eX l) g)) z| := by
      funext z; rw [D2s_pot hlam hg hs]
    rw [this]
    exact (contDiff_pot hlam (contDiff_dir _ (contDiff_dir _ hg))
      (hasCompactSupport_dir _ (hasCompactSupport_dir _ hs))).continuous.abs.measurable
  · refine ENNReal.measurable_toReal.comp (measurable_const.mul ?_)
    unfold morT
    refine Finset.measurable_sum _ fun j _ => (Measurable.pow_const ?_ _)
    have hG := continuous_fderiv_grad_slice (contDiff_pot hlam hg hs) j
    have := measurable_maxQ (d := d) (G := fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      ((‖fderiv ℝ (fun y => fderiv ℝ (fun y' => pot lam g (z.1, y')) y (ee j)) z.2‖ ^ p' : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp ((hG.norm).rpow_const fun _ => Or.inr hp'.le)).measurable
    exact this
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real Metric
open scoped ContDiff NNReal ENNReal
namespace LevyU
variable {d : ℕ}
lemma eLpNorm_fsum_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {ι : Type} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i, AEStronglyMeasurable (f i) μ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun z => ∑ i ∈ s, f i z) q μ ≤ ∑ i ∈ s, eLpNorm (f i) q μ := by
  have : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by funext z; simp [Finset.sum_apply]
  rw [this]; exact eLpNorm_sum_le (fun i _ => hf i) hq
lemma eLpNorm_abs_le' {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun z => |f z|) q μ ≤ eLpNorm f q μ :=
  eLpNorm_mono fun z => by simp
lemma pot_D2_lp_unif (p : ℝ) (hp : 1 < p) : ∃ A : ℝ≥0, ∀ (a b : Fin d) (lam : ℝ), 0 < lam →
    ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      eLpNorm (pot lam (dir (eX b) (dir (eX a) g))) (ENNReal.ofReal p) volume ≤
        A * eLpNorm g (ENNReal.ofReal p) volume := by
  choose A hA using fun ab : Fin d × Fin d => pot_D2_lp (d := d) ab.1 ab.2 p hp
  refine ⟨∑ ab, A ab, fun a b lam hlam g hg hs => (hA (a, b) lam hlam g hg hs).trans ?_⟩
  gcongr
  exact_mod_cast Finset.single_le_sum (f := A) (fun _ _ => zero_le) (Finset.mem_univ (a, b))
lemma hp1 {p : ℝ} (hp : 1 < p) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
theorem grad_slice_lp {p : ℝ} (hp : 1 < p) {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (fun x => pot lam g (z.1, x)) z.2‖)
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (d * (Real.Gamma (1 / 2) * ∫ y, ‖y‖ * gam d y) / Real.sqrt lam) *
        eLpNorm g (ENNReal.ofReal p) volume := by
  set c : ℝ := (1 / lam) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) * ∫ y, ‖y‖ * gam d y with hc
  have hc0 : 0 ≤ Real.Gamma (1 / 2) * ∫ y, ‖y‖ * gam d y :=
    mul_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le
      (integral_nonneg fun y => mul_nonneg (norm_nonneg _) (gam_pos y).le)
  have hceq : c = (Real.Gamma (1 / 2) * ∫ y, ‖y‖ * gam d y) / Real.sqrt lam := by
    rw [hc, Real.sqrt_eq_rpow, Real.div_rpow zero_le_one hlam.le, Real.one_rpow]; ring
  calc eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (fun x => pot lam g (z.1, x)) z.2‖)
        (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun z => ∑ l, |dir (eX l) (pot lam g) z|) (ENNReal.ofReal p) volume := by
        refine eLpNorm_mono_real fun z => ?_
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        refine (norm_clm_le_sum _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [grad_slice_pot hlam hg hs, dir_pot hlam _ hg hs]
    _ ≤ ∑ l, eLpNorm (fun z => |dir (eX l) (pot lam g) z|) (ENNReal.ofReal p) volume :=
        eLpNorm_fsum_le _ _ (fun l => (((contDiff_dir (eX l) (contDiff_pot hlam hg hs)).continuous).abs).aestronglyMeasurable) (hp1 hp)
    _ ≤ ∑ _l : Fin d, ENNReal.ofReal c * eLpNorm g (ENNReal.ofReal p) volume := by
        refine Finset.sum_le_sum fun l _ => (eLpNorm_abs_le' _ _).trans ?_
        exact pot_grad_lp hlam l hg hs (hp1 hp) ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (d * (Real.Gamma (1 / 2) * ∫ y, ‖y‖ * gam d y) / Real.sqrt lam) *
          eLpNorm g (ENNReal.ofReal p) volume := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [hceq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
theorem D2_part_lp {p : ℝ} (hp : 1 < p) {A : ℝ≥0}
    (hA : ∀ (a b : Fin d) (lam : ℝ), 0 < lam →
      ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        eLpNorm (pot lam (dir (eX b) (dir (eX a) g))) (ENNReal.ofReal p) volume ≤
          A * eLpNorm g (ENNReal.ofReal p) volume)
    {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (j : Fin d) :
    eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ∑ k, |D2s (pot lam g) z.1 z.2 k j|) (ENNReal.ofReal p) volume ≤
      (d * A : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume := by
  have e : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ∑ k, |D2s (pot lam g) z.1 z.2 k j|) =
      fun z => ∑ k, |pot lam (dir (eX k) (dir (eX j) g)) z| := by
    funext z; simp_rw [D2s_pot hlam hg hs]
  rw [e]
  calc eLpNorm (fun z => ∑ k, |pot lam (dir (eX k) (dir (eX j) g)) z|) (ENNReal.ofReal p) volume
      ≤ ∑ k, eLpNorm (fun z => |pot lam (dir (eX k) (dir (eX j) g)) z|) (ENNReal.ofReal p) volume :=
        eLpNorm_fsum_le _ _ (fun k => ((contDiff_pot hlam (contDiff_dir _ (contDiff_dir _ hg))
          (hasCompactSupport_dir _ (hasCompactSupport_dir _ hs))).continuous.abs).aestronglyMeasurable) (hp1 hp)
    _ ≤ ∑ _k : Fin d, (A : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume :=
        Finset.sum_le_sum fun k _ => (eLpNorm_abs_le' _ _).trans (hA j k lam hlam g hg hs)
    _ = (d * A : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real Metric
open scoped ContDiff NNReal ENNReal
namespace LevyU
variable {d : ℕ}
lemma eLpNorm_toReal_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ≥0∞)
    (hf : ∀ z, f z ≠ ⊤) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun z => (f z).toReal) (ENNReal.ofReal p) μ = (∫⁻ z, f z ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; exact hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf z)]
theorem max_part_lp {p p' : ℝ} (hp : 1 < p) (hp'0 : 0 < p') (hp'p : p' < p) {A AM K : ℝ≥0}
    (hA : ∀ (a b : Fin d) (lam : ℝ), 0 < lam →
      ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
        eLpNorm (pot lam (dir (eX b) (dir (eX a) g))) (ENNReal.ofReal p) volume ≤
          A * eLpNorm g (ENNReal.ofReal p) volume)
    (hAM : ∀ F : EuclideanSpace ℝ (Fin d) → ℝ, Continuous (fun w => fderiv ℝ F w) →
      ∫⁻ x, maxQ (gpow p' F) x ^ (p / p') ≤ AM * ∫⁻ x, ‖fderiv ℝ F x‖ₑ ^ (p' * (p / p')))
    {lam : ℝ} (hlam : 0 < lam) {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
        ((K : ℝ≥0∞) * morT p' (fun y => pot lam g (z.1, y)) z.2).toReal) (ENNReal.ofReal p) volume ≤
      (d * (K * AM ^ (1 / p) * (d * A)) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = pot lam g := ⟨_, rfl⟩
  rw [← hu]
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞, m = fun j z =>
    maxQ (gpow p' (fun w => fderiv ℝ (fun y' => u (z.1, y')) w (ee j))) z.2 ^ (1 / p') := ⟨_, rfl⟩
  have hmfin : ∀ j z, m j z ≠ ⊤ := by
    intro j z
    rw [hm, hu]
    obtain ⟨B, hB⟩ := fderiv_grad_slice_bdd hlam hg hs j
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B ^ p')) (maxQ_le_of_bound hp'0.le (fun w => hB z.1 w) z.2))
  have hsplit : (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      ((K : ℝ≥0∞) * morT p' (fun y => u (z.1, y)) z.2).toReal) = fun z => ∑ j, ((K : ℝ≥0∞) * m j z).toReal := by
    funext z
    have hf := fun j => hmfin j z
    rw [hm] at hf ⊢
    rw [morT, Finset.mul_sum, ENNReal.toReal_sum fun j _ => ENNReal.mul_ne_top ENNReal.coe_ne_top (hf j)]
  have hGc : ∀ j, Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      ((‖fderiv ℝ (fun y => fderiv ℝ (fun y' => u (z.1, y')) y (ee j)) z.2‖ ^ p' : ℝ) : ℂ)) := fun j =>
    Complex.continuous_ofReal.comp (((continuous_fderiv_grad_slice ((hu ▸ contDiff_pot hlam hg hs)) j).norm).rpow_const
      fun _ => Or.inr hp'0.le)
  have hMm : ∀ j, Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      maxQ (gpow p' (fun w => fderiv ℝ (fun y' => u (z.1, y')) w (ee j))) z.2) := fun j =>
    measurable_maxQ (d := d) (G := fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      ((‖fderiv ℝ (fun y => fderiv ℝ (fun y' => u (z.1, y')) y (ee j)) z.2‖ ^ p' : ℝ) : ℂ)) (hGc j).measurable
  have hj : ∀ j, eLpNorm (fun z => ((K : ℝ≥0∞) * m j z).toReal) (ENNReal.ofReal p) volume ≤
      (K * AM ^ (1 / p) * (d * A) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume := by
    intro j
    rw [eLpNorm_toReal_eq _ (fun z => ENNReal.mul_ne_top ENNReal.coe_ne_top (hmfin j z)) hp0]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hI : ∫⁻ z, m j z ^ p ≤ (AM : ℝ≥0∞) * ((d * A : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume) ^ p := by
      have e1 : ∀ z, m j z ^ p = maxQ (gpow p' (fun w => fderiv ℝ (fun y' => u (z.1, y')) w (ee j))) z.2 ^ (p / p') := by
        intro z; rw [hm]; dsimp only; rw [← ENNReal.rpow_mul]; congr 1; field_simp
      simp_rw [e1]
      have hF : ∀ t, Continuous (fun w => fderiv ℝ (fun y => fderiv ℝ (fun y' => u (t, y')) y (ee j)) w) := by
        intro t
        exact (continuous_fderiv_grad_slice ((hu ▸ contDiff_pot hlam hg hs)) j).comp (continuous_const.prodMk continuous_id)
      have hT : ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d),
          maxQ (gpow p' (fun w => fderiv ℝ (fun y' => u (z.1, y')) w (ee j))) z.2 ^ (p / p') ≤
          AM * ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d),
            ‖fderiv ℝ (fun y => fderiv ℝ (fun y' => u (z.1, y')) y (ee j)) z.2‖ₑ ^ p := by
        rw [Measure.volume_eq_prod, lintegral_prod _ ((hMm j).pow_const _).aemeasurable,
          lintegral_prod _ (((continuous_fderiv_grad_slice ((hu ▸ contDiff_pot hlam hg hs)) j).enorm.measurable).pow_const _).aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        refine lintegral_mono fun t => ?_
        have := hAM _ (hF t)
        rw [show p' * (p / p') = p by field_simp] at this
        exact this
      refine hT.trans ?_
      gcongr
      have hle : ∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun y => fderiv ℝ (fun y' => u (z.1, y')) y (ee j)) z.2‖ₑ ^ p ≤
          (eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ∑ k, |D2s u z.1 z.2 k j|) (ENNReal.ofReal p) volume) ^ p := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; exact hp0) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        refine lintegral_mono fun z => ENNReal.rpow_le_rpow ?_ hp0.le
        rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        exact norm_clm_le_sum _
      refine hle.trans ?_
      exact ENNReal.rpow_le_rpow (hu ▸ D2_part_lp hp hA hlam hg hs j) hp0.le
    have key : (∫⁻ z, m j z ^ p) ^ (1 / p) ≤ (AM : ℝ≥0∞) ^ (1 / p) * ((d * A : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume) := by
      calc (∫⁻ z, m j z ^ p) ^ (1 / p) ≤ ((AM : ℝ≥0∞) * ((d * A : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hI (by positivity)
        _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    calc (K : ℝ≥0∞) * (∫⁻ z, m j z ^ p) ^ (1 / p) ≤
        K * ((AM : ℝ≥0∞) ^ (1 / p) * ((d * A : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume)) := by gcongr
      _ = _ := by ring
  rw [hsplit]
  calc eLpNorm (fun z => ∑ j, ((K : ℝ≥0∞) * m j z).toReal) (ENNReal.ofReal p) volume
      ≤ ∑ j, eLpNorm (fun z => ((K : ℝ≥0∞) * m j z).toReal) (ENNReal.ofReal p) volume := by
        refine eLpNorm_fsum_le _ _ (fun j => ?_) (hp1 hp)
        refine Measurable.aestronglyMeasurable ?_
        rw [hm]; exact (measurable_const.mul ((hMm j).pow_const _)).ennreal_toReal
    _ ≤ ∑ _j : Fin d, (K * AM ^ (1 / p) * (d * A) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume :=
        Finset.sum_le_sum fun j _ => hj j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace
namespace LevyU
variable {d : ℕ}
lemma trace_inv {ι κ : Type} [Fintype ι] [Fintype κ]
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (L1 L2 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d))) (w : OrthonormalBasis κ ℝ (EuclideanSpace ℝ (Fin d))) :
    ∑ j, B (L1 (v j)) (L2 (v j)) = ∑ k, B (L1 (w k)) (L2 (w k)) := by
  calc ∑ j, B (L1 (v j)) (L2 (v j)) = ∑ j, ∑ k, ⟪w k, v j⟫ * B (L1 (v j)) (L2 (w k)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := congrArg L2 (w.sum_repr' (v j))
        rw [map_sum] at h
        rw [← h, map_sum]
        simp only [map_smul, smul_eq_mul]
    _ = ∑ k, ∑ j, ⟪w k, v j⟫ * B (L1 (v j)) (L2 (w k)) := Finset.sum_comm
    _ = ∑ k, B (L1 (w k)) (L2 (w k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h := congrArg L1 (v.sum_repr' (w k))
        rw [map_sum] at h
        rw [← h, map_sum, ContinuousLinearMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, real_inner_comm]
lemma ee_basis (i : Fin d) : EuclideanSpace.basisFun (Fin d) ℝ i = ee i := by
  rw [EuclideanSpace.basisFun_apply]
lemma exists_T (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 < c)
    (hsym₀ : ∀ u v, inner ℝ (a₀ u) v = inner ℝ u (a₀ v))
    (hell₀ : ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (a₀ u)) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
        ∑ i, ∑ j, (a₀ (ee j)) i * B (T (ee i)) (T (ee j)) = ∑ k, B (ee k) (ee k) := by
  have hS : (a₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric := fun x y => hsym₀ x y
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  set v := hS.eigenvectorBasis hn
  set μ := hS.eigenvalues hn
  have hav : ∀ k, a₀ (v k) = μ k • v k := by
    intro k; have := hS.apply_eigenvectorBasis hn k; rw [RCLike.ofReal_real_eq_id, id] at this; exact this
  have hμ : ∀ k, 0 < μ k := by
    intro k
    have h1 := hell₀ (v k)
    rw [hav, inner_smul_right, real_inner_self_eq_norm_sq, v.orthonormal.1 k] at h1
    nlinarith
  let Tl : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ k, (μ k ^ (-(1 / 2 : ℝ))) • (innerSL ℝ (v k)).smulRight (v k)
  let Sl : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ k, (μ k ^ (1 / 2 : ℝ)) • (innerSL ℝ (v k)).smulRight (v k)
  have hTl : ∀ x, Tl x = ∑ k, (μ k ^ (-(1 / 2 : ℝ)) * ⟪v k, x⟫) • v k := by
    intro x; simp [Tl, ContinuousLinearMap.sum_apply, mul_smul]
  have hSl : ∀ x, Sl x = ∑ k, (μ k ^ (1 / 2 : ℝ) * ⟪v k, x⟫) • v k := by
    intro x; simp [Sl, ContinuousLinearMap.sum_apply, mul_smul]
  have hTS : ∀ x, Tl (Sl x) = x := by
    intro x
    rw [hTl, hSl]
    conv_rhs => rw [← v.sum_repr' x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v.orthonormal.inner_right_fintype, ← mul_assoc, ← Real.rpow_add (hμ k)]
    norm_num
  have hST : ∀ x, Sl (Tl x) = x := by
    intro x
    rw [hSl, hTl]
    conv_rhs => rw [← v.sum_repr' x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v.orthonormal.inner_right_fintype, ← mul_assoc, ← Real.rpow_add (hμ k)]
    norm_num
  let T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.equivOfInverse Tl Sl hST hTS
  have hTv : ∀ k, T (v k) = μ k ^ (-(1 / 2 : ℝ)) • v k := by
    intro k
    show Tl (v k) = _
    rw [hTl]
    simp_rw [v.inner_eq_ite]
    simp
  refine ⟨T, fun B => ?_⟩
  have h1 : ∀ j, ∑ i, (a₀ (ee j)) i * B (T (ee i)) (T (ee j)) = B (T (a₀ (ee j))) (T (ee j)) := by
    intro j
    have h := congrArg T ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (a₀ (ee j)))
    rw [map_sum] at h
    rw [← h, map_sum, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, ee_basis, EuclideanSpace.inner_single_left]
    simp
  rw [Finset.sum_comm]
  simp_rw [h1]
  have e1 := trace_inv B ((T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).comp a₀)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (EuclideanSpace.basisFun (Fin d) ℝ) v
  have e2 := trace_inv B (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _)
    (EuclideanSpace.basisFun (Fin d) ℝ) v
  simp only [ContinuousLinearMap.coe_comp', ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    ContinuousLinearMap.id_apply, ee_basis] at e1 e2
  rw [e1, e2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hav, map_smul, hTv, smul_smul, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, ← mul_assoc]
  have : μ k ^ (-(1 / 2 : ℝ)) * (μ k * μ k ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [mul_comm (μ k), ← mul_assoc, ← Real.rpow_add (hμ k),
      show (-(1 / 2 : ℝ)) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, inv_mul_cancel₀ (hμ k).ne']
  rw [this, one_mul]
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff NNReal ENNReal
namespace LevyU
variable {d : ℕ}
lemma eLpNorm_comp_equiv (Ψ : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)))
    {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    ∃ c : ℝ≥0, ∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable f →
      eLpNorm (f ∘ Ψ) q volume ≤ c * eLpNorm f q volume := by
  have hdet : LinearMap.det (Ψ.toLinearEquiv : (ℝ × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] _) ≠ 0 :=
    (LinearEquiv.isUnit_det' Ψ.toLinearEquiv).ne_zero
  set c' : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (Ψ.toLinearEquiv : (ℝ × EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] _))⁻¹|
  have hmap : Measure.map Ψ volume = c' • (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) := by
    rw [Measure.volume_eq_prod]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet
  have hfin : c' ^ (1 / q).toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨(c' ^ (1 / q).toReal).toNNReal, fun f hf => le_of_eq ?_⟩
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable Ψ.continuous.measurable.aemeasurable, hmap,
    eLpNorm_smul_measure_of_ne_top hq, smul_eq_mul, ENNReal.coe_toNNReal hfin]
lemma fderiv_apply_const {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (z q r : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun w => fderiv ℝ f w q) z r = fderiv ℝ (fderiv ℝ f) z r q := by
  have hc : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  rw [fderiv_clm_apply hc (differentiableAt_const q)]
  simp
lemma fderiv2_comp_T {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (x q r : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ (f ∘ T) y q) x r = fderiv ℝ (fderiv ℝ f) (T x) (T r) (T q) := by
  have h1 : (fun y => fderiv ℝ (f ∘ T) y q) = (fun w => fderiv ℝ f w (T q)) ∘ T := by
    funext y; rw [T.comp_right_fderiv]; rfl
  rw [h1, T.comp_right_fderiv]
  exact fderiv_apply_const hf (T x) (T q) (T r)
lemma D2s_eq_fderiv2 {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k l : Fin d) :
    D2s u t x k l = fderiv ℝ (fderiv ℝ (fun y => u (t, y))) x (ee k) (ee l) :=
  fderiv_apply_const (hu.comp (contDiff_prodMk_right t)) x (ee l) (ee k)
end LevyU
end
section
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Real
open scoped ContDiff NNReal ENNReal
namespace LevyEK
open LevyU
theorem ja_main_explicit (d : ℕ) [NeZero d]
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 < c)
    (hsym₀ : ∀ u v, inner ℝ (a₀ u) v = inner ℝ u (a₀ v))
    (hell₀ : ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (a₀ u)) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∃ C e : ℝ, 0 ≤ C ∧ 0 < e ∧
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
        ENNReal.ofReal (C * lam ^ (-e)) * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume) ∧
      eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖)
          (ENNReal.ofReal ((d : ℝ) + 3)) volume ≤
        ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume ∧
      ∃ H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable H ∧ (∀ z, 0 ≤ H z) ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
          |fderiv ℝ (fun y => fderiv ℝ (fun y' => u (t, y')) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)| ≤ H (t, x)) ∧
        (∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ 1 →
          |u (t, x + y) - u (t, x) - fderiv ℝ (fun x' => u (t, x')) x y| ≤ ‖y‖ ^ 2 * H (t, x)) ∧
        eLpNorm H (ENNReal.ofReal ((d : ℝ) + 3)) volume ≤ ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨T, hT⟩ := exists_T a₀ c hc hsym₀ hell₀
  let Ψ : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr T
  have hΨ : ∀ z, Ψ z = (z.1, T z.2) := fun z => rfl
  have hΨs : ∀ z, Ψ.symm z = (z.1, T.symm z.2) := fun z => rfl
  set p : ℝ := d + 3 with hpdef
  set p' : ℝ := d + 1 with hp'def
  have hp1 : 1 < p := by rw [hpdef]; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hp0 : 0 < p := by linarith
  have hpd : (d : ℝ) + 2 < 2 * p := by rw [hpdef]; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hp'0 : 0 < p' := by rw [hp'def]; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hdp' : (d : ℝ) < p' := by rw [hp'def]; linarith
  have hp'p : p' < p := by rw [hp'def, hpdef]; linarith
  have hpp' : 1 < p / p' := (one_lt_div hp'0).2 hp'p
  obtain ⟨C0, e, hC0, he, hsup⟩ := pot_sup_le' (d := d) hp1 hpd
  obtain ⟨A, hA⟩ := pot_D2_lp_unif (d := d) p hp1
  obtain ⟨AM, hAM⟩ := lintegral_maxQ_le (d := d) hp'0 hpp'
  obtain ⟨K, hK⟩ := taylor_Hdom (d := d) hd hdp'
  obtain ⟨cP, hcP⟩ := eLpNorm_comp_equiv Ψ (q := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  obtain ⟨cQ, hcQ⟩ := eLpNorm_comp_equiv Ψ.symm (q := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  set nT : ℝ := ‖(T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ with hnT
  have hnT0 : 0 ≤ nT := norm_nonneg _
  set Cg : ℝ := d * (Real.Gamma (1 / 2) * ∫ y, ‖y‖ * gam d y) with hCg
  have hCg0 : 0 ≤ Cg :=
    mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le
      (integral_nonneg fun y => mul_nonneg (norm_nonneg _) (gam_pos y).le))
  set CH : ℝ≥0∞ := ENNReal.ofReal (nT ^ 2) * cP * (cQ * ((d * (d * A) : ℝ≥0∞) +
      (d * (K * AM ^ (1 / p) * (d * A)) : ℝ≥0∞))) with hCH
  have hCHfin : CH ≠ ⊤ := by
    have h1 : (AM : ℝ≥0∞) ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
    rw [hCH]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩))
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.coe_ne_top)
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top h1) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.coe_ne_top))
  refine ⟨nT * cP * cQ * Cg, CH.toReal, by positivity, ENNReal.toReal_nonneg, C0 * cQ, e,
    by positivity, he, fun lam hlam h hh hs => ?_⟩
  have hlam0 : 0 < lam := by linarith
  set g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := h ∘ Ψ.symm with hgdef
  have hg : ContDiff ℝ ∞ g := hh.comp Ψ.symm.contDiff
  have hgs : HasCompactSupport g := hs.comp_homeomorph Ψ.symm.toHomeomorph
  have hgn : eLpNorm g (ENNReal.ofReal p) volume ≤ cQ * eLpNorm h (ENNReal.ofReal p) volume :=
    hcQ h hh.continuous.measurable
  set v := pot lam g with hvdef
  have hv : ContDiff ℝ ∞ v := contDiff_pot hlam0 hg hgs
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_cast)
  have hf0 : ∀ t, ContDiff ℝ 2 (fun y => v (t, y)) := fun t => hv2.comp (contDiff_prodMk_right t)
  have hslice : ∀ t, (fun y => (v ∘ Ψ) (t, y)) = (fun y => v (t, y)) ∘ T := fun t => rfl
  refine ⟨v ∘ Ψ, hv.comp Ψ.contDiff, ?_, ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨Bv, hBv⟩ := pot_iteratedFDeriv_bdd hlam0 hg hgs 3
    have hB0 : 0 ≤ Bv := (norm_nonneg _).trans (hBv 0 (by norm_num) 0)
    set L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) := Ψ.toContinuousLinearMap
    refine ⟨Bv * (max 1 ‖L‖) ^ 3, fun k hk z => ?_⟩
    have hc : v ∘ Ψ = v ∘ L := rfl
    rw [hc, L.iteratedFDeriv_comp_right hv z (i := k) (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ‖iteratedFDeriv ℝ k v (L z)‖ * ‖L‖ ^ k ≤ Bv * (max 1 ‖L‖) ^ k :=
          mul_le_mul (hBv k hk _) (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) k) (by positivity) hB0
      _ ≤ Bv * (max 1 ‖L‖) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) hk) hB0
  ·
    intro t x
    have hts : (fun s => (v ∘ Ψ) (s, x)) = fun s => v (s, T x) := rfl
    rw [hts, hslice t]
    have hpde := pot_pde_slice hlam0 hg hgs t (T x)
    rw [← hvdef] at hpde
    have hgx : g (t, T x) = h (t, x) := by
      rw [hgdef, Function.comp_apply, hΨs]; simp
    rw [hgx] at hpde
    rw [← hpde]
    unfold EthierKurtz.diffusionOperator
    have hT' := hT (fderiv ℝ (fderiv ℝ (fun y => v (t, y))) (T x))
    simp_rw [fderiv2_comp_T (hf0 t) T x, hT', map_zero, add_zero]
    have hD : ∀ k, D2s v t (T x) k k = fderiv ℝ (fderiv ℝ (fun y => v (t, y))) (T x) (ee k) (ee k) :=
      fun k => D2s_eq_fderiv2 hv2 t (T x) k k
    simp_rw [hD]
    rfl
  ·
    intro z
    rw [← Real.enorm_eq_ofReal_abs]
    refine (hsup lam hlam0 g hg.continuous (Ψ z)).trans ?_
    calc ENNReal.ofReal (C0 * lam ^ (-e)) * eLpNorm g (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal (C0 * lam ^ (-e)) * (cQ * eLpNorm h (ENNReal.ofReal p) volume) := by gcongr
      _ = ENNReal.ofReal (C0 * cQ * lam ^ (-e)) * eLpNorm h (ENNReal.ofReal p) volume := by
        have : ENNReal.ofReal (C0 * cQ * lam ^ (-e)) = ENNReal.ofReal (C0 * lam ^ (-e)) * cQ := by
          rw [show C0 * cQ * lam ^ (-e) = (C0 * lam ^ (-e)) * cQ by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
        rw [this]; ring
  ·
    set Gv : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun w => ‖fderiv ℝ (fun x => v (w.1, x)) w.2‖ with hGvdef
    have hgrad : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (fun x => (v ∘ Ψ) (z.1, x)) z.2‖ ≤ nT * Gv (Ψ z) := by
      intro z
      rw [hslice z.1, T.comp_right_fderiv]
      calc _ ≤ ‖fderiv ℝ (fun y => v (z.1, y)) (T z.2)‖ * nT := ContinuousLinearMap.opNorm_comp_le _ _
        _ = _ := by rw [mul_comm]; rfl
    have hGv : Measurable Gv := by
      have : Gv = fun w => ‖(fderiv ℝ v w).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))‖ := by
        funext w
        rw [hGvdef]; dsimp only
        rw [(slice_hasFDerivAt ((hv.differentiable (by simp)) (w.1, w.2))).fderiv]
      rw [this]
      exact ((hv.continuous_fderiv (by simp)).clm_comp continuous_const).norm.measurable
    have hc1 : ENNReal.ofReal (nT * cP * cQ * Cg / Real.sqrt lam) =
        ENNReal.ofReal nT * cP * cQ * ENNReal.ofReal (Cg / Real.sqrt lam) := by
      rw [show nT * cP * cQ * Cg / Real.sqrt lam = nT * cP * cQ * (Cg / Real.sqrt lam) by ring]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    calc eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (fun x => (v ∘ Ψ) (z.1, x)) z.2‖)
          (ENNReal.ofReal p) volume
        ≤ eLpNorm (nT • (Gv ∘ Ψ)) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono_real fun z => ?_
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hgrad z
      _ = ENNReal.ofReal nT * eLpNorm (Gv ∘ Ψ) (ENNReal.ofReal p) volume := by
          rw [eLpNorm_const_smul, Real.enorm_of_nonneg hnT0]
      _ ≤ ENNReal.ofReal nT * (cP * eLpNorm Gv (ENNReal.ofReal p) volume) := by
          gcongr; exact hcP Gv hGv
      _ ≤ ENNReal.ofReal nT * (cP * (ENNReal.ofReal (Cg / Real.sqrt lam) * (cQ * eLpNorm h (ENNReal.ofReal p) volume))) := by
          gcongr
          exact (grad_slice_lp hp1 hlam0 hg hgs).trans (by gcongr)
      _ = ENNReal.ofReal (nT * cP * cQ * Cg / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal p) volume := by
          rw [hc1]; ring
  ·
    have hHm : Measurable (Hdom p' K v) := measurable_Hdom hlam0 hg hgs hp'0 K
    refine ⟨fun z => nT ^ 2 * Hdom p' K v (Ψ z),
      measurable_const.mul (hHm.comp Ψ.continuous.measurable),
      fun z => mul_nonneg (by positivity) (Hdom_nonneg _ _ _ _), ?_, ?_, ?_⟩
    · intro t x i j
      rw [hslice t, fderiv2_comp_T (hf0 t) T x]
      refine (bilin_le _ _ _).trans ?_
      have hTe : ∀ i : Fin d, ‖T (EuclideanSpace.single i 1)‖ ≤ nT := fun i => by
        have := (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm (EuclideanSpace.single i 1)
        rw [EuclideanSpace.norm_single, norm_one, mul_one] at this
        exact this
      have hB : ∑ k, ∑ l, |fderiv ℝ (fderiv ℝ (fun y => v (t, y))) (T x) (ee k) (ee l)| ≤ Hdom p' K v (Ψ (t, x)) := by
        simp_rw [← D2s_eq_fderiv2 hv2 t (T x)]
        exact D2s_le_Hdom p' K v t (T x)
      calc ‖T (EuclideanSpace.single i 1)‖ * ‖T (EuclideanSpace.single j 1)‖ *
            ∑ k, ∑ l, |fderiv ℝ (fderiv ℝ (fun y => v (t, y))) (T x) (ee k) (ee l)|
          ≤ nT * nT * Hdom p' K v (Ψ (t, x)) :=
            mul_le_mul (mul_le_mul (hTe i) (hTe j) (norm_nonneg _) hnT0) hB
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = nT ^ 2 * Hdom p' K v (Ψ (t, x)) := by ring
    · intro t x y _
      have h1 := hK lam hlam0 g hg hgs t (T x) (T y)
      rw [hslice t, T.comp_right_fderiv]
      show |v (t, T (x + y)) - v (t, T x) - ((fderiv ℝ (fun y => v (t, y)) (T x)).comp
        (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) y| ≤ _
      rw [map_add, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      refine h1.trans ?_
      have hTy : ‖T y‖ ≤ nT * ‖y‖ := (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm y
      have hH0 := Hdom_nonneg p' K v (Ψ (t, x))
      calc ‖T y‖ ^ 2 * Hdom p' K (pot lam g) (t, T x) ≤ (nT * ‖y‖) ^ 2 * Hdom p' K v (Ψ (t, x)) := by
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hTy 2) hH0
        _ = ‖y‖ ^ 2 * (nT ^ 2 * Hdom p' K v (Ψ (t, x))) := by ring
    · have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
      have hcol : ∀ l : Fin d, Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ∑ k, |D2s v z.1 z.2 k l|) := by
        intro l
        refine Finset.measurable_sum _ fun k _ => ?_
        have : (fun z : ℝ × EuclideanSpace ℝ (Fin d) => |D2s v z.1 z.2 k l|) =
            fun z => |pot lam (dir (eX k) (dir (eX l) g)) z| := by
          funext z; rw [hvdef, D2s_pot hlam0 hg hgs]
        rw [this]
        exact (contDiff_pot hlam0 (contDiff_dir _ (contDiff_dir _ hg))
          (hasCompactSupport_dir _ (hasCompactSupport_dir _ hgs))).continuous.abs.measurable
      set D2f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => ∑ k, ∑ l, |D2s v z.1 z.2 k l| with hD2f
      set MXf : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
        ((K : ℝ≥0∞) * morT p' (fun y => v (z.1, y)) z.2).toReal with hMXf
      have hsplitH : Hdom p' K v = D2f + MXf := rfl
      have hD2m : Measurable D2f := by
        have : D2f = fun z => ∑ l, ∑ k, |D2s v z.1 z.2 k l| := by
          funext z; rw [hD2f]; exact Finset.sum_comm
        rw [this]; exact Finset.measurable_sum _ fun l _ => hcol l
      have hMXm : Measurable MXf := by
        have : MXf = Hdom p' K v - D2f := by rw [hsplitH]; funext z; simp
        rw [this]; exact hHm.sub hD2m
      have hD2 : eLpNorm D2f (ENNReal.ofReal p) volume ≤
          (d * (d * A) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume := by
        have : D2f = fun z => ∑ l, ∑ k, |D2s v z.1 z.2 k l| := by
          funext z; rw [hD2f]; exact Finset.sum_comm
        rw [this]
        refine (eLpNorm_fsum_le _ _ (fun l => (hcol l).aestronglyMeasurable) hq1).trans ?_
        calc ∑ l, eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ∑ k, |D2s v z.1 z.2 k l|) (ENNReal.ofReal p) volume
            ≤ ∑ _l : Fin d, (d * A : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume :=
              Finset.sum_le_sum fun l _ => D2_part_lp hp1 hA hlam0 hg hgs l
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      have hMX : eLpNorm MXf (ENNReal.ofReal p) volume ≤
          (d * (K * AM ^ (1 / p) * (d * A)) : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal p) volume :=
        max_part_lp hp1 hp'0 hp'p hA hAM hlam0 hg hgs
      have hHv : eLpNorm (Hdom p' K v) (ENNReal.ofReal p) volume ≤
          ((d * (d * A) : ℝ≥0∞) + (d * (K * AM ^ (1 / p) * (d * A)) : ℝ≥0∞)) *
            (cQ * eLpNorm h (ENNReal.ofReal p) volume) := by
        rw [hsplitH]
        refine (eLpNorm_add_le hD2m.aestronglyMeasurable hMXm.aestronglyMeasurable hq1).trans ?_
        rw [add_mul]
        gcongr
        · exact hD2.trans (by gcongr)
        · exact hMX.trans (by gcongr)
      have hfun : (fun z => nT ^ 2 * Hdom p' K v (Ψ z)) = (nT ^ 2) • (Hdom p' K v ∘ Ψ) := rfl
      rw [hfun, eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_toReal hCHfin]
      calc ENNReal.ofReal (nT ^ 2) * eLpNorm (Hdom p' K v ∘ Ψ) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal (nT ^ 2) * (cP * eLpNorm (Hdom p' K v) (ENNReal.ofReal p) volume) := by
            gcongr; exact hcP _ hHm
        _ ≤ ENNReal.ofReal (nT ^ 2) * (cP * (((d * (d * A) : ℝ≥0∞) + (d * (K * AM ^ (1 / p) * (d * A)) : ℝ≥0∞)) *
            (cQ * eLpNorm h (ENNReal.ofReal p) volume))) := by gcongr
        _ = CH * eLpNorm h (ENNReal.ofReal p) volume := by rw [hCH]; ring
end LevyEK
end

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

theorem solution (d : ℕ) [NeZero d]
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 < c)
    (hsym₀ : ∀ u v, inner ℝ (a₀ u) v = inner ℝ u (a₀ v))
    (hell₀ : ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (a₀ u)) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∃ C e : ℝ, 0 ≤ C ∧ 0 < e ∧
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
        ENNReal.ofReal (C * lam ^ (-e)) * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume) ∧
      eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖)
          (ENNReal.ofReal ((d : ℝ) + 3)) volume ≤
        ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume ∧
      ∃ H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable H ∧ (∀ z, 0 ≤ H z) ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
          |fderiv ℝ (fun y => fderiv ℝ (fun y' => u (t, y')) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)| ≤ H (t, x)) ∧
        (∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ 1 →
          |u (t, x + y) - u (t, x) - fderiv ℝ (fun x' => u (t, x')) x y| ≤ ‖y‖ ^ 2 * H (t, x)) ∧
        eLpNorm H (ENNReal.ofReal ((d : ℝ) + 3)) volume ≤ ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume :=
  LevyEK.ja_main_explicit d a₀ c hc hsym₀ hell₀
