-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.theorem_13_ate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:36:56.591867+00:00
-- url     : https://prove2.me/submissions/30f21b35-7fe2-44fd-9c91-e86f310ac001

import Definitions.hex_64.hex_de.Def_TFIMPhaseDiagram_Classical_entropy
import Definitions.hex_6f.hex_c9.Def_PhiSobBayes_IsStronglyLogConcave
import Definitions.hex_c0.hex_ce.Def_PhiSobBayes_LogSobolev
import Theorems.hex_e0.hex_cd.Thm_GaussianMatrix_entropy_tensorization
import Theorems.hex_b0.hex_59.Thm_PhiSobBayes_fact_A_22
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace
noncomputable section

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical

def ent {α : Type*} [MeasurableSpace α] (m : Measure α) (h : α → ℝ) : ℝ :=
  ∫ x, h x * Real.log (h x) ∂m - (∫ x, h x ∂m) * Real.log (∫ x, h x ∂m)

abbrev Ez (n N : ℕ) := EuclideanSpace ℝ (Fin (n * N))

section Setup
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))

def yv (x : Fin n → Sphere N) : Ez n N :=
  WithLp.toLp 2 (fun k => ∑ i, B (finProdFinEquiv.symm k).1 i * (x i).val (finProdFinEquiv.symm k).2)

def wv (z : Ez n N) (i : Fin n) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun b => ∑ a, B a i * z (finProdFinEquiv (a, b)))

def Phi (z : Ez n N) : ℝ := ∫ x, Real.exp ⟪z, yv B x⟫ ∂(Measure.pi μ)

def nuz (z : Ez n N) : Measure (Fin n → Sphere N) := tilt (Measure.pi μ) (fun x => ⟪z, yv B x⟫)

def tz (z : Ez n N) (i : Fin n) : Measure (Sphere N) := tilt (μ i) (fun t => dot (wv B z i) t.val)

def Fz (f : (Fin n → Sphere N) → ℝ) (z : Ez n N) : ℝ := ∫ x, f x ∂(nuz B μ z)

def c0 : ℝ := ∫ z, Real.exp (-(‖z‖ ^ 2 / 2)) * Phi B μ z

def Wpot (z : Ez n N) : ℝ := ‖z‖ ^ 2 / 2 - Real.log (Phi B μ z) + Real.log (c0 B μ)

def piz : Measure (Ez n N) := volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-Wpot B μ z)))

def Vint (x : Fin n → Sphere N) : ℝ := sphereInteraction (B.transpose * B) x

def nu : Measure (Fin n → Sphere N) := tilt (Measure.pi μ) (Vint B)

def varz (z v : Ez n N) : ℝ :=
  ∫ x, ⟪v, yv B x⟫ ^ 2 ∂(nuz B μ z) - (∫ x, ⟪v, yv B x⟫ ∂(nuz B μ z)) ^ 2

end Setup

section Stubs
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

def Bdd (f : (Fin n → Sphere N) → ℝ) (δ M : ℝ) : Prop :=
  Measurable f ∧ 0 < δ ∧ ∀ x, δ ≤ f x ∧ f x ≤ M

def OpBd (lam : ℝ) : Prop := ∀ v : Fin n → ℝ, ∑ a, (∑ i, B a i * v i) ^ 2 ≤ lam * ∑ i, v i ^ 2

def CovBd (ρ : ℝ) : Prop := ∀ i (w : EuclideanSpace ℝ (Fin N)), sphereCovNorm (tilt (μ i) (fun x => dot w x.val)) ≤ ρ

end Stubs

end TFIMPhaseDiagram.Classical.A13

end
end

section

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal RealInnerProductSpace
noncomputable section

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical

section Generic
variable {α : Type*} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma f1_hasFDerivAt_exp_smul (u : E) (c : G) (z : E) :
    HasFDerivAt (fun z => Real.exp ⟪z, u⟫ • c) (Real.exp ⟪z, u⟫ • (innerSL ℝ u).smulRight c) z := by
  have h1 : HasFDerivAt (fun z : E => ⟪z, u⟫) (innerSL ℝ u) z := by
    have := (innerSL ℝ u).hasFDerivAt (x := z)
    convert this using 1
    funext w; simp [real_inner_comm]
  have h2 := (h1.exp).smul_const c
  convert h2 using 1
  ext v; simp [smul_smul]

lemma f1_meas_srl (u : α → E) (hu : AEStronglyMeasurable u m) (h : α → G)
    (hh : AEStronglyMeasurable h m) :
    AEStronglyMeasurable (fun a => (innerSL ℝ (u a)).smulRight (h a)) m := by
  have : (fun a => (innerSL ℝ (u a)).smulRight (h a)) =
      fun a => ContinuousLinearMap.smulRightL ℝ E G (innerSL ℝ (u a)) (h a) := by
    funext a; rfl
  rw [this]
  exact (ContinuousLinearMap.smulRightL ℝ E G).aestronglyMeasurable_comp₂
    ((innerSL ℝ).continuous.comp_aestronglyMeasurable hu) hh

lemma f1_meas_exp (u : α → E) (hu : AEStronglyMeasurable u m) (z : E) :
    AEStronglyMeasurable (fun a => Real.exp ⟪z, u a⟫) m :=
  (Real.continuous_exp.comp (continuous_const.inner continuous_id)).comp_aestronglyMeasurable hu

lemma f1_exp_le (u : E) (R : ℝ) (hR : ‖u‖ ≤ R) (z : E) : Real.exp ⟪z, u⟫ ≤ Real.exp (‖z‖ * R) := by
  apply Real.exp_le_exp.2
  calc ⟪z, u⟫ ≤ ‖z‖ * ‖u‖ := real_inner_le_norm z u
    _ ≤ ‖z‖ * R := mul_le_mul_of_nonneg_left hR (norm_nonneg _)

lemma f1_int_lap (u : α → E) (hu : AEStronglyMeasurable u m) (R : ℝ) (hR : ∀ a, ‖u a‖ ≤ R)
    (h : α → G) (hh : AEStronglyMeasurable h m) (K : ℝ) (hK : ∀ a, ‖h a‖ ≤ K) (z : E) :
    Integrable (fun a => Real.exp ⟪z, u a⟫ • h a) m := by
  refine Integrable.of_bound (C := Real.exp (‖z‖ * R) * K)
    ((f1_meas_exp m u hu z).smul hh) (Eventually.of_forall fun a => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (f1_exp_le (u a) R (hR a) z) (hK a) (norm_nonneg _) (Real.exp_pos _).le

lemma f1_hasFDerivAt_lap [CompleteSpace G] (u : α → E) (hu : AEStronglyMeasurable u m) (R : ℝ)
    (hR : ∀ a, ‖u a‖ ≤ R)
    (h : α → G) (hh : AEStronglyMeasurable h m) (K : ℝ) (hK : ∀ a, ‖h a‖ ≤ K) (z : E) :
    HasFDerivAt (fun z => ∫ a, Real.exp ⟪z, u a⟫ • h a ∂m)
      (∫ a, Real.exp ⟪z, u a⟫ • (innerSL ℝ (u a)).smulRight (h a) ∂m) z := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ => Real.exp ((‖z‖ + 1) * R) * (R * K)) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun z' => ((f1_meas_exp m u hu z').smul hh))
    (f1_int_lap m u hu R hR h hh K hK z)
    ((f1_meas_exp m u hu z).smul (f1_meas_srl m u hu h hh))
    (ae_of_all _ fun a z' hz' => ?_) (integrable_const _)
    (ae_of_all _ fun a z' _ => f1_hasFDerivAt_exp_smul (u a) (h a) z')
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR a)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
  have hz : ‖z'‖ ≤ ‖z‖ + 1 := by
    have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hz')
    have h2 : ‖z'‖ ≤ ‖z‖ + ‖z' - z‖ := by
      calc ‖z'‖ = ‖z + (z' - z)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [Metric.mem_ball, dist_eq_norm] at hz'
    linarith
  apply mul_le_mul _ (mul_le_mul (hR a) (hK a) (norm_nonneg _) hR0) (by positivity) (Real.exp_pos _).le
  calc Real.exp ⟪z', u a⟫ ≤ Real.exp (‖z'‖ * R) := f1_exp_le (u a) R (hR a) z'
    _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hz hR0)

end Generic

section Tilt
variable {α : Type} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]

lemma f1_lint_exp (V : α → ℝ) (hV : Measurable V) (hVi : Integrable (fun x => Real.exp (V x)) m) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (V x)) ∂m = ENNReal.ofReal (∫ x, Real.exp (V x) ∂m) :=
  (ofReal_integral_eq_lintegral_ofReal hVi (ae_of_all _ fun x => (Real.exp_pos _).le)).symm

lemma f1_integral_tilt (V : α → ℝ) (hV : Measurable V) (hVi : Integrable (fun x => Real.exp (V x)) m)
    (g : α → ℝ) :
    ∫ x, g x ∂(tilt m V) = (∫ x, Real.exp (V x) * g x ∂m) / ∫ x, Real.exp (V x) ∂m := by
  unfold tilt
  rw [integral_smul_measure, f1_lint_exp m V hV hVi,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpos : 0 < ∫ x, Real.exp (V x) ∂m := integral_exp_pos hVi
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma f1_tilt_prob (V : α → ℝ) (hV : Measurable V) (hVi : Integrable (fun x => Real.exp (V x)) m) :
    IsProbabilityMeasure (tilt m V) := by
  constructor
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
  have h0 : ∫⁻ x, ENNReal.ofReal (Real.exp (V x)) ∂m ≠ 0 := by
    rw [f1_lint_exp m V hV hVi]; exact ENNReal.ofReal_ne_zero_iff.2 (integral_exp_pos hVi)
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (V x)) ∂m ≠ ∞ := by
    rw [f1_lint_exp m V hV hVi]; exact ENNReal.ofReal_ne_top
  exact ENNReal.inv_mul_cancel h0 h1

end Tilt

section Spec
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)

lemma f1_yv_cont : Continuous (yv (N := N) B) := by
  unfold yv
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).comp
    (continuous_subtype_val.comp (continuous_apply i))

instance f1_sphere_compact : CompactSpace (Sphere N) := by
  have : IsCompact {x : EuclideanSpace ℝ (Fin N) | ‖x‖ = 1} := by
    have e : {x : EuclideanSpace ℝ (Fin N) | ‖x‖ = 1} = Metric.sphere 0 1 := by
      ext x; simp
    rw [e]; exact isCompact_sphere _ _
  exact isCompact_iff_compactSpace.mp this

lemma f1_yv_bd : ∃ R : ℝ, ∀ x : Fin n → Sphere N, ‖yv B x‖ ≤ R := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Fin n → Sphere N)).exists_bound_of_continuousOn
    (f1_yv_cont B).continuousOn
  exact ⟨C, fun x => hC x (Set.mem_univ _)⟩

lemma f1_yv_meas : Measurable (yv (N := N) B) := (f1_yv_cont B).measurable

end Spec

section Phi
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

def f1_D1 (z : Ez n N) : Ez n N →L[ℝ] ℝ :=
  ∫ x, Real.exp ⟪z, yv B x⟫ • innerSL ℝ (yv B x) ∂(Measure.pi μ)

def f1_D2 (z : Ez n N) : Ez n N →L[ℝ] Ez n N →L[ℝ] ℝ :=
  ∫ x, Real.exp ⟪z, yv B x⟫ • (innerSL ℝ (yv B x)).smulRight (innerSL ℝ (yv B x)) ∂(Measure.pi μ)

lemma f1_ys : AEStronglyMeasurable (yv (N := N) B) (Measure.pi μ) :=
  (f1_yv_meas B).aestronglyMeasurable

lemma f1_V_meas (z : Ez n N) : Measurable (fun x : Fin n → Sphere N => ⟪z, yv B x⟫) :=
  (continuous_const.inner (f1_yv_cont B)).measurable

lemma f1_exp_int (z : Ez n N) :
    Integrable (fun x => Real.exp ⟪z, yv B x⟫) (Measure.pi μ) := by
  obtain ⟨R, hR⟩ := f1_yv_bd B (N := N)
  have := f1_int_lap (Measure.pi μ) (yv B) (f1_ys B μ) R hR (fun _ => (1 : ℝ))
    aestronglyMeasurable_const 1 (fun _ => by simp) z
  simpa using this

lemma f1_Phi_hasFDeriv (z : Ez n N) : HasFDerivAt (Phi B μ) (f1_D1 B μ z) z := by
  obtain ⟨R, hR⟩ := f1_yv_bd B (N := N)
  have h := f1_hasFDerivAt_lap (Measure.pi μ) (yv B) (f1_ys B μ) R hR (fun _ => (1 : ℝ))
    aestronglyMeasurable_const 1 (fun _ => by simp) z
  have e1 : (fun z => ∫ x, Real.exp ⟪z, yv B x⟫ • (1 : ℝ) ∂(Measure.pi μ)) = Phi B μ := by
    funext z; simp [Phi]
  have e2 : (fun x => Real.exp ⟪z, yv B x⟫ • (innerSL ℝ (yv B x)).smulRight (1 : ℝ)) =
      fun x => Real.exp ⟪z, yv B x⟫ • innerSL ℝ (yv B x) := by
    funext x; congr 1; ext v; simp
  rw [e1, e2] at h
  exact h

lemma f1_D1_hasFDeriv (z : Ez n N) : HasFDerivAt (f1_D1 B μ) (f1_D2 B μ z) z := by
  obtain ⟨R, hR⟩ := f1_yv_bd B (N := N)
  exact f1_hasFDerivAt_lap (Measure.pi μ) (yv B) (f1_ys B μ) R hR (fun x => innerSL ℝ (yv B x))
    ((innerSL ℝ).continuous.comp_aestronglyMeasurable (f1_ys B μ)) R
    (fun x => by rw [innerSL_apply_norm]; exact hR x) z

lemma f1_D1_apply (z v : Ez n N) :
    f1_D1 B μ z v = ∫ x, Real.exp ⟪z, yv B x⟫ * ⟪v, yv B x⟫ ∂(Measure.pi μ) := by
  obtain ⟨R, hR⟩ := f1_yv_bd B (N := N)
  have hi := f1_int_lap (Measure.pi μ) (yv B) (f1_ys B μ) R hR (fun x => innerSL ℝ (yv B x))
    ((innerSL ℝ).continuous.comp_aestronglyMeasurable (f1_ys B μ)) R
    (fun x => by rw [innerSL_apply_norm]; exact hR x) z
  unfold f1_D1
  rw [ContinuousLinearMap.integral_apply hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [real_inner_comm]

lemma f1_D2_apply (z v w : Ez n N) :
    f1_D2 B μ z v w = ∫ x, Real.exp ⟪z, yv B x⟫ * (⟪v, yv B x⟫ * ⟪w, yv B x⟫) ∂(Measure.pi μ) := by
  obtain ⟨R, hR⟩ := f1_yv_bd B (N := N)
  have hi := f1_int_lap (Measure.pi μ) (yv B) (f1_ys B μ) R hR
    (fun x => (innerSL ℝ (yv B x)).smulRight (innerSL ℝ (yv B x)))
    (f1_meas_srl _ (yv B) (f1_ys B μ) _ ((innerSL ℝ).continuous.comp_aestronglyMeasurable (f1_ys B μ)))
    (R * R) (fun x => by
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
      exact mul_le_mul (hR x) (hR x) (norm_nonneg _) (le_trans (norm_nonneg _) (hR x))) z
  unfold f1_D2
  rw [ContinuousLinearMap.integral_apply hi, ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap v)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [real_inner_comm]

theorem Phi_pos' (z : Ez n N) : 0 < Phi B μ z := integral_exp_pos (f1_exp_int B μ z)

lemma f1_int_nuz (z : Ez n N) (g : (Fin n → Sphere N) → ℝ) :
    ∫ x, g x ∂(nuz B μ z) = (∫ x, Real.exp ⟪z, yv B x⟫ * g x ∂(Measure.pi μ)) / Phi B μ z :=
  f1_integral_tilt (Measure.pi μ) _ (f1_V_meas B z) (f1_exp_int B μ z) g

lemma f1_nuz_prob (z : Ez n N) : IsProbabilityMeasure (nuz B μ z) :=
  f1_tilt_prob (Measure.pi μ) _ (f1_V_meas B z) (f1_exp_int B μ z)

end Phi

section W
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

def f1_W1 (z : Ez n N) : Ez n N →L[ℝ] ℝ := innerSL ℝ z - (Phi B μ z)⁻¹ • f1_D1 B μ z

def f1_T : Ez n N →L[ℝ] Ez n N →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => innerSL ℝ z
      map_add' := fun a b => by ext v; simp [inner_add_left]
      map_smul' := fun c a => by ext v; simp [real_inner_smul_left] } 1
    (fun z => by simp [innerSL_apply_norm])

def f1_W2 (z : Ez n N) : Ez n N →L[ℝ] Ez n N →L[ℝ] ℝ :=
  f1_T - ((Phi B μ z)⁻¹ • f1_D2 B μ z + ((-(Phi B μ z ^ 2)⁻¹) • f1_D1 B μ z).smulRight (f1_D1 B μ z))

lemma f1_inv_hasFDeriv (z : Ez n N) :
    HasFDerivAt (fun z => (Phi B μ z)⁻¹) ((-(Phi B μ z ^ 2)⁻¹) • f1_D1 B μ z) z :=
  (hasDerivAt_inv (Phi_pos' B μ z).ne').comp_hasFDerivAt z (f1_Phi_hasFDeriv B μ z)

lemma f1_W_hasFDeriv (z : Ez n N) : HasFDerivAt (Wpot B μ) (f1_W1 B μ z) z := by
  have h1 := ((hasFDerivAt_id z).norm_sq).const_smul (1 / 2 : ℝ)
  have h2 := (f1_Phi_hasFDeriv B μ z).log (Phi_pos' B μ z).ne'
  have h3 := (h1.sub h2).add_const (Real.log (c0 B μ))
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
  · simp [Wpot, smul_eq_mul]; ring
  · ext v
    simp only [f1_W1, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, id_eq, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    rw [two_smul]
    ring

lemma f1_W1_hasFDeriv (z : Ez n N) : HasFDerivAt (f1_W1 B μ) (f1_W2 B μ z) z := by
  have h1 := (f1_T (n := n) (N := N)).hasFDerivAt (x := z)
  have h2 := (f1_inv_hasFDeriv B μ z).smul (f1_D1_hasFDeriv B μ z)
  exact h1.sub h2

lemma f1_fderiv_W : fderiv ℝ (Wpot B μ) = f1_W1 B μ := funext fun z => (f1_W_hasFDeriv B μ z).fderiv

theorem W_fderiv' (z v : Ez n N) :
    fderiv ℝ (Wpot B μ) z v = ⟪z, v⟫ - ∫ x, ⟪v, yv B x⟫ ∂(nuz B μ z) := by
  rw [f1_fderiv_W, f1_int_nuz]
  simp only [f1_W1, ContinuousLinearMap.sub_apply, innerSL_apply_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, f1_D1_apply]
  rw [div_eq_inv_mul]

theorem W_calc' : Differentiable ℝ (Wpot B μ) ∧ Differentiable ℝ (fderiv ℝ (Wpot B μ)) ∧
    ∀ z v, fderiv ℝ (fderiv ℝ (Wpot B μ)) z v v = ‖v‖ ^ 2 - varz B μ z v := by
  refine ⟨fun z => (f1_W_hasFDeriv B μ z).differentiableAt, ?_, fun z v => ?_⟩
  · rw [f1_fderiv_W]; exact fun z => (f1_W1_hasFDeriv B μ z).differentiableAt
  · rw [f1_fderiv_W, (f1_W1_hasFDeriv B μ z).fderiv]
    have hP := (Phi_pos' B μ z).ne'
    simp only [f1_W2, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, f1_T,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, f1_D1_apply, f1_D2_apply, varz, f1_int_nuz, real_inner_self_eq_norm_sq]
    have e : (fun x => Real.exp ⟪z, yv B x⟫ * ⟪v, yv B x⟫ ^ 2) =
        fun x => Real.exp ⟪z, yv B x⟫ * (⟪v, yv B x⟫ * ⟪v, yv B x⟫) := by funext x; ring
    rw [e]
    field_simp
    ring

end W

section F
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

def f1_Nf (f : (Fin n → Sphere N) → ℝ) (z : Ez n N) : ℝ :=
  ∫ x, Real.exp ⟪z, yv B x⟫ • f x ∂(Measure.pi μ)

def f1_N1 (f : (Fin n → Sphere N) → ℝ) (z : Ez n N) : Ez n N →L[ℝ] ℝ :=
  ∫ x, Real.exp ⟪z, yv B x⟫ • (innerSL ℝ (yv B x)).smulRight (f x) ∂(Measure.pi μ)

variable (f : (Fin n → Sphere N) → ℝ) (hf : Measurable f) (K : ℝ) (hK : ∀ x, |f x| ≤ K)
include hf hK

lemma f1_Nf_hasFDeriv (z : Ez n N) : HasFDerivAt (f1_Nf B μ f) (f1_N1 B μ f z) z := by
  obtain ⟨R, hR⟩ := f1_yv_bd B (N := N)
  exact f1_hasFDerivAt_lap (Measure.pi μ) (yv B) (f1_ys B μ) R hR f hf.aestronglyMeasurable K
    (fun x => by rw [Real.norm_eq_abs]; exact hK x) z

lemma f1_N1_cont : Continuous (f1_N1 B μ f) := by
  obtain ⟨R, hR⟩ := f1_yv_bd B (N := N)
  refine continuous_iff_continuousAt.2 fun z => (f1_hasFDerivAt_lap (Measure.pi μ) (yv B) (f1_ys B μ) R hR
    (fun x => (innerSL ℝ (yv B x)).smulRight (f x))
    (f1_meas_srl _ (yv B) (f1_ys B μ) _ hf.aestronglyMeasurable) (R * K) (fun x => ?_) z).continuousAt
  rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, Real.norm_eq_abs]
  exact mul_le_mul (hR x) (hK x) (abs_nonneg _) (le_trans (norm_nonneg _) (hR x))

lemma f1_N1_apply (z v : Ez n N) :
    f1_N1 B μ f z v = ∫ x, Real.exp ⟪z, yv B x⟫ * (f x * ⟪v, yv B x⟫) ∂(Measure.pi μ) := by
  obtain ⟨R, hR⟩ := f1_yv_bd B (N := N)
  have hi := f1_int_lap (Measure.pi μ) (yv B) (f1_ys B μ) R hR
    (fun x => (innerSL ℝ (yv B x)).smulRight (f x))
    (f1_meas_srl _ (yv B) (f1_ys B μ) _ hf.aestronglyMeasurable) (R * K) (fun x => by
      rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, Real.norm_eq_abs]
      exact mul_le_mul (hR x) (hK x) (abs_nonneg _) (le_trans (norm_nonneg _) (hR x))) z
  unfold f1_N1
  rw [ContinuousLinearMap.integral_apply hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [real_inner_comm]; ring

omit hf hK in
lemma f1_Fz_eq : Fz B μ f = fun z => f1_Nf B μ f z * (Phi B μ z)⁻¹ := by
  funext z; rw [Fz, f1_int_nuz]; simp [f1_Nf, div_eq_mul_inv]

def f1_F1 (z : Ez n N) : Ez n N →L[ℝ] ℝ :=
  f1_Nf B μ f z • ((-(Phi B μ z ^ 2)⁻¹) • f1_D1 B μ z) + (Phi B μ z)⁻¹ • f1_N1 B μ f z

lemma f1_F_hasFDeriv (z : Ez n N) : HasFDerivAt (Fz B μ f) (f1_F1 B μ f z) z := by
  rw [f1_Fz_eq]
  exact (f1_Nf_hasFDeriv B μ f hf K hK z).mul (f1_inv_hasFDeriv B μ z)

theorem F_calc' :
    Differentiable ℝ (Fz B μ f) ∧ Continuous (fderiv ℝ (Fz B μ f)) ∧
    (∃ C, ∀ z, ‖fderiv ℝ (Fz B μ f) z‖ ≤ C) ∧
    ∀ z v, fderiv ℝ (Fz B μ f) z v =
      ∫ x, f x * ⟪v, yv B x⟫ ∂(nuz B μ z) - Fz B μ f z * ∫ x, ⟪v, yv B x⟫ ∂(nuz B μ z) := by
  have hfd : fderiv ℝ (Fz B μ f) = f1_F1 B μ f := funext fun z => (f1_F_hasFDeriv B μ f hf K hK z).fderiv
  have hform : ∀ z v, fderiv ℝ (Fz B μ f) z v =
      ∫ x, f x * ⟪v, yv B x⟫ ∂(nuz B μ z) - Fz B μ f z * ∫ x, ⟪v, yv B x⟫ ∂(nuz B μ z) := by
    intro z v
    have hP := (Phi_pos' B μ z).ne'
    rw [hfd, f1_Fz_eq, f1_int_nuz, f1_int_nuz]
    simp only [f1_F1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      f1_D1_apply, f1_N1_apply B μ f hf K hK]
    field_simp
    ring
  obtain ⟨R, hR⟩ := f1_yv_bd B (N := N)
  refine ⟨fun z => (f1_F_hasFDeriv B μ f hf K hK z).differentiableAt, ?_, ⟨2 * |K| * |R|, fun z => ?_⟩, hform⟩
  · rw [hfd]
    have hPc : Continuous (Phi B μ) := continuous_iff_continuousAt.2 fun z => (f1_Phi_hasFDeriv B μ z).continuousAt
    have hNc : Continuous (f1_Nf B μ f) :=
      continuous_iff_continuousAt.2 fun z => (f1_Nf_hasFDeriv B μ f hf K hK z).continuousAt
    have hD1c : Continuous (f1_D1 B μ) :=
      continuous_iff_continuousAt.2 fun z => (f1_D1_hasFDeriv B μ z).continuousAt
    have hPi : Continuous fun z => (Phi B μ z)⁻¹ := hPc.inv₀ fun z => (Phi_pos' B μ z).ne'
    have hPi2 : Continuous fun z => (Phi B μ z ^ 2)⁻¹ :=
      (hPc.pow 2).inv₀ fun z => pow_ne_zero 2 (Phi_pos' B μ z).ne'
    exact (hNc.smul (hPi2.neg.smul hD1c)).add (hPi.smul (f1_N1_cont B μ f hf K hK))
  · haveI := f1_nuz_prob B μ z
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hform, Real.norm_eq_abs]
    have hy : ∀ x, |⟪v, yv B x⟫| ≤ ‖v‖ * |R| := fun x =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hR x).trans (le_abs_self R)) (norm_nonneg _))
    have b1 : ‖∫ x, f x * ⟪v, yv B x⟫ ∂(nuz B μ z)‖ ≤ |K| * (‖v‖ * |R|) := by
      have := norm_integral_le_of_norm_le_const (μ := nuz B μ z) (C := |K| * (‖v‖ * |R|))
        (f := fun x => f x * ⟪v, yv B x⟫) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hK x).trans (le_abs_self K)) (hy x) (abs_nonneg _) (abs_nonneg _))
      simpa using this
    have b2 : ‖∫ x, ⟪v, yv B x⟫ ∂(nuz B μ z)‖ ≤ ‖v‖ * |R| := by
      have := norm_integral_le_of_norm_le_const (μ := nuz B μ z) (C := ‖v‖ * |R|)
        (f := fun x => ⟪v, yv B x⟫) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hy x)
      simpa using this
    have b3 : |Fz B μ f z| ≤ |K| := by
      have := norm_integral_le_of_norm_le_const (μ := nuz B μ z) (C := |K|)
        (f := f) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hK x).trans (le_abs_self K))
      simpa [Fz] using this
    rw [Real.norm_eq_abs] at b1 b2
    calc |∫ x, f x * ⟪v, yv B x⟫ ∂(nuz B μ z) - Fz B μ f z * ∫ x, ⟪v, yv B x⟫ ∂(nuz B μ z)|
        ≤ |∫ x, f x * ⟪v, yv B x⟫ ∂(nuz B μ z)| + |Fz B μ f z| * |∫ x, ⟪v, yv B x⟫ ∂(nuz B μ z)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ |K| * (‖v‖ * |R|) + |K| * (‖v‖ * |R|) :=
          add_le_add b1 (mul_le_mul b3 b2 (abs_nonneg _) (abs_nonneg _))
      _ = 2 * |K| * |R| * ‖v‖ := by ring

end F

section Fbds
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

theorem Fz_bds' (f : (Fin n → Sphere N) → ℝ) (δ M : ℝ) (hf : Bdd f δ M) (z : Ez n N) :
    δ ≤ Fz B μ f z ∧ Fz B μ f z ≤ M := by
  obtain ⟨hfm, -, hfb⟩ := hf
  have := f1_nuz_prob B μ z
  have hint : Integrable f (nuz B μ z) := by
    refine Integrable.of_bound (C := |δ| + |M|) hfm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> cases abs_cases δ <;> cases abs_cases M <;> linarith [(hfb x).1, (hfb x).2]
  constructor
  · have := integral_mono (integrable_const δ) hint (fun x => (hfb x).1)
    simpa [Fz] using this
  · have := integral_mono hint (integrable_const M) (fun x => (hfb x).2)
    simpa [Fz] using this

end Fbds

end TFIMPhaseDiagram.Classical.A13

end
end

section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace
noncomputable section

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical

lemma f2_dot_eq_inner {N : ℕ} (w x : EuclideanSpace ℝ (Fin N)) : dot w x = ⟪w, x⟫ := by
  simp [dot, PiLp.inner_apply, mul_comm]

lemma f2_dot_bound {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (t : Sphere N) : |dot w t.val| ≤ ‖w‖ := by
  rw [f2_dot_eq_inner]
  have := abs_real_inner_le_norm w t.val
  rwa [t.2, mul_one] at this

lemma f2_dot_meas {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) : Measurable (fun t : Sphere N => dot w t.val) := by
  have : (fun t : Sphere N => dot w t.val) = fun t => ⟪w, t.val⟫ := funext fun t => f2_dot_eq_inner _ _
  rw [this]
  exact (continuous_const.inner continuous_subtype_val).measurable

lemma f2_inner_yv {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (z : Ez n N) (x : Fin n → Sphere N) :
    ⟪z, yv B x⟫ = ∑ i, dot (wv B z i) (x i).val := by
  simp only [yv, wv, dot, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← (finProdFinEquiv (m := n) (n := N)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

lemma f2_exp_int {A : Type} [MeasurableSpace A] (m : Measure A) [IsFiniteMeasure m]
    (U : A → ℝ) (hU : Measurable U) (C : ℝ) (hC : ∀ x, |U x| ≤ C) :
    Integrable (fun x => Real.exp (U x)) m := by
  refine Integrable.of_bound (C := Real.exp C) (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC x))

lemma f2_exp_int_pos {A : Type} [MeasurableSpace A] (m : Measure A) [IsProbabilityMeasure m]
    (U : A → ℝ) (hU : Measurable U) (C : ℝ) (hC : ∀ x, |U x| ≤ C) :
    0 < ∫ x, Real.exp (U x) ∂m := by
  have h1 : ∫ _x, Real.exp (-C) ∂m ≤ ∫ x, Real.exp (U x) ∂m := by
    refine integral_mono (integrable_const _) (f2_exp_int m U hU C hC) fun x => ?_
    exact Real.exp_le_exp.2 (by have := (abs_le.1 (hC x)).1; linarith)
  rw [integral_const, probReal_univ, one_smul] at h1
  exact lt_of_lt_of_le (Real.exp_pos _) h1

lemma f2_tilt_apply {A : Type} [MeasurableSpace A] (m : Measure A) [IsProbabilityMeasure m]
    (U : A → ℝ) (hU : Measurable U) (C : ℝ) (hC : ∀ x, |U x| ≤ C)
    (S : Set A) (hS : MeasurableSet S) :
    tilt m U S = ENNReal.ofReal ((∫ x, S.indicator (fun x => Real.exp (U x)) x ∂m) /
      ∫ x, Real.exp (U x) ∂m) := by
  have hint := f2_exp_int m U hU C hC
  have hpos := f2_exp_int_pos m U hU C hC
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ hS, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le),
    integral_indicator hS, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv, mul_comm]

lemma f2_tilt_isProb {A : Type} [MeasurableSpace A] (m : Measure A) [IsProbabilityMeasure m]
    (U : A → ℝ) (hU : Measurable U) (C : ℝ) (hC : ∀ x, |U x| ≤ C) :
    IsProbabilityMeasure (tilt m U) := by
  constructor
  rw [f2_tilt_apply m U hU C hC _ MeasurableSet.univ, Set.indicator_univ,
    div_self (f2_exp_int_pos m U hU C hC).ne', ENNReal.ofReal_one]

lemma f2_tilt_prod {n : ℕ} {A : Type} [MeasurableSpace A] (m : Fin n → Measure A)
    [∀ i, IsProbabilityMeasure (m i)] (h : Fin n → A → ℝ) (hh : ∀ i, Measurable (h i)) (C : ℝ)
    (hC : ∀ i t, |h i t| ≤ C) :
    tilt (Measure.pi m) (fun x => ∑ i, h i (x i)) = Measure.pi (fun i => tilt (m i) (h i)) := by
  have : ∀ i, IsProbabilityMeasure (tilt (m i) (h i)) := fun i => f2_tilt_isProb _ _ (hh i) C (hC i)
  have hSm : Measurable (fun x : Fin n → A => ∑ i, h i (x i)) :=
    Finset.measurable_sum _ fun i _ => (hh i).comp (measurable_pi_apply i)
  have hSb : ∀ x : Fin n → A, |∑ i, h i (x i)| ≤ n * C := by
    intro x
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hC i (x i)).trans ?_
    simp
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [f2_tilt_apply _ _ hSm _ hSb _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin n → A, (Set.univ.pi s).indicator (fun x => Real.exp (∑ i, h i (x i))) x =
      ∏ i, (s i).indicator (fun t => Real.exp (h i t)) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hind, Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun i t => (s i).indicator (fun t => Real.exp (h i t)) t),
    integral_fintype_prod_eq_prod (f := fun i t => Real.exp (h i t)), ← Finset.prod_div_distrib,
    ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [f2_tilt_apply _ _ (hh i) C (hC i) _ (hs i)]
  · intro i _
    refine div_nonneg (integral_nonneg fun t => ?_) (integral_nonneg fun t => (Real.exp_pos _).le)
    exact Set.indicator_nonneg (fun t _ => (Real.exp_pos _).le) t

lemma f2_sq_int_le {N : ℕ} (m : Measure (Sphere N)) [IsProbabilityMeasure m]
    (u : EuclideanSpace ℝ (Fin N)) (hu : ‖u‖ = 1) :
    m[(fun t : Sphere N => dot u t.val) ^ 2] ≤ 1 := by
  have h1 : ∀ t : Sphere N, ((fun t : Sphere N => dot u t.val) ^ 2) t ≤ 1 := by
    intro t
    have := f2_dot_bound u t
    rw [hu] at this
    simp only [Pi.pow_apply]
    exact (sq_le_one_iff_abs_le_one _).2 this
  calc m[(fun t : Sphere N => dot u t.val) ^ 2] ≤ ∫ _t, (1 : ℝ) ∂m :=
        integral_mono_of_nonneg (f := (fun t : Sphere N => dot u t.val) ^ 2)
          (Filter.Eventually.of_forall fun t => by simp only [Pi.pow_apply]; positivity)
          (integrable_const _) (Filter.Eventually.of_forall h1)
    _ = 1 := by simp

lemma f2_var_le_cov {N : ℕ} (m : Measure (Sphere N)) [IsProbabilityMeasure m]
    (w : EuclideanSpace ℝ (Fin N)) :
    Var[fun t : Sphere N => dot w t.val; m] ≤ sphereCovNorm m * ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · subst hw
    have : (fun t : Sphere N => dot 0 t.val) = 0 := by funext t; simp [dot]
    rw [this, variance_zero]; simp
  set u : EuclideanSpace ℝ (Fin N) := ‖w‖⁻¹ • w with hu_def
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  have hdot : (fun t : Sphere N => dot w t.val) = fun t => ‖w‖ * dot u t.val := by
    funext t
    rw [f2_dot_eq_inner, f2_dot_eq_inner, hu_def, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ hwn.ne', one_mul]
  rw [hdot, variance_const_mul]
  have hbdd : BddAbove {r | ∃ u : EuclideanSpace ℝ (Fin N), ‖u‖ = 1 ∧
      r = ∫ x, (dot u x.val - ∫ y, dot u y.val ∂m) ^ 2 ∂m} := by
    refine ⟨1, ?_⟩
    rintro r ⟨u', hu', rfl⟩
    rw [← variance_eq_integral (f2_dot_meas u').aemeasurable]
    exact (variance_le_expectation_sq (f2_dot_meas u').aestronglyMeasurable).trans (f2_sq_int_le m u' hu')
  have hmem := le_csSup hbdd ⟨u, hu, rfl⟩
  rw [← variance_eq_integral (f2_dot_meas u).aemeasurable] at hmem
  unfold sphereCovNorm
  nlinarith [sq_nonneg ‖w‖]

lemma f2_covNorm_nonneg {N : ℕ} (m : Measure (Sphere N)) : 0 ≤ sphereCovNorm m := by
  unfold sphereCovNorm
  refine Real.sSup_nonneg fun r hr => ?_
  obtain ⟨u, -, rfl⟩ := hr
  exact integral_nonneg fun x => sq_nonneg _

section Main
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

lemma f2_site_bound (z : Ez n N) (i : Fin n) (t : Sphere N) :
    |dot (wv B z i) t.val| ≤ ∑ j, ‖wv B z j‖ :=
  (f2_dot_bound _ t).trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

theorem nuz_eq_pi' (z : Ez n N) : nuz B μ z = Measure.pi (fun i => tz B μ z i) := by
  unfold nuz tz
  simp_rw [f2_inner_yv]
  exact f2_tilt_prod μ (fun i t => dot (wv B z i) t.val) (fun i => f2_dot_meas _) _
    (fun i t => f2_site_bound B z i t)

lemma f2_transpose_bound (lam : ℝ) (hlam : OpBd B lam) (hl : 0 ≤ lam) (u : Fin n → ℝ) :
    ∑ i, (∑ a, B a i * u a) ^ 2 ≤ lam * ∑ a, u a ^ 2 := by
  set s : Fin n → ℝ := fun i => ∑ a, B a i * u a with hs
  set S := ∑ i, s i ^ 2 with hS
  have hT := hlam s
  have hSe : S = ∑ a, u a * (∑ i, B a i * s i) := by
    rw [hS]
    simp_rw [sq, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [show s i * s i = s i * ∑ a, B a i * u a from rfl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun a => ∑ i, B a i * s i)
  rw [← hSe] at hCS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hU0 : 0 ≤ ∑ a, u a ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  change S ≤ lam * ∑ a, u a ^ 2
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : S * S ≤ (lam * ∑ a, u a ^ 2) * S := by
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ (∑ a, u a ^ 2) * ∑ a, (∑ i, B a i * s i) ^ 2 := hCS
        _ ≤ (∑ a, u a ^ 2) * (lam * S) := mul_le_mul_of_nonneg_left hT hU0
        _ = (lam * ∑ a, u a ^ 2) * S := by ring
    exact le_of_mul_le_mul_right this hpos

lemma f2_wv_bound (lam : ℝ) (hlam : OpBd B lam) (hl : 0 ≤ lam) (v : Ez n N) :
    ∑ i, ‖wv B v i‖ ^ 2 ≤ lam * ‖v‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  simp only [wv, PiLp.toLp_apply]
  rw [Finset.sum_comm]
  rw [← (finProdFinEquiv (m := n) (n := N)).sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ =>
    f2_transpose_bound B lam hlam hl (fun a => v (finProdFinEquiv (a, b)))

theorem varz_le' (lam ρ : ℝ) (hlam : OpBd B lam) (hρ : CovBd μ ρ) (z v : Ez n N) :
    varz B μ z v ≤ lam * ρ * ‖v‖ ^ 2 := by
  have : ∀ i, IsProbabilityMeasure (tz B μ z i) := fun i =>
    f2_tilt_isProb _ _ (f2_dot_meas _) _ (fun t => f2_site_bound B z i t)
  set k : Fin n → Sphere N → ℝ := fun i t => dot (wv B v i) t.val with hk
  have hg : (fun x => ⟪v, yv B x⟫) = ∑ i, fun x : Fin n → Sphere N => k i (x i) := by
    funext x; rw [Finset.sum_apply]; exact f2_inner_yv B v x
  have hmem : ∀ i, MemLp (k i) 2 (tz B μ z i) := fun i =>
    MemLp.of_bound (f2_dot_meas _).aestronglyMeasurable ‖wv B v i‖
      (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact f2_dot_bound _ t)
  have hgm : Measurable (fun x : Fin n → Sphere N => ⟪v, yv B x⟫) := by
    have : (fun x : Fin n → Sphere N => ⟪v, yv B x⟫) = fun x => ∑ i, k i (x i) :=
      funext fun x => f2_inner_yv B v x
    rw [this]
    exact Finset.measurable_sum _ fun i _ => (f2_dot_meas _).comp (measurable_pi_apply i)
  have hX : MemLp (fun x => ⟪v, yv B x⟫) 2 (Measure.pi (tz B μ z)) :=
    MemLp.of_bound hgm.aestronglyMeasurable (∑ i, ‖wv B v i‖) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, f2_inner_yv]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => f2_dot_bound _ _))
  have e : varz B μ z v = Var[fun x => ⟪v, yv B x⟫; Measure.pi (tz B μ z)] := by
    rw [variance_eq_sub hX]; unfold varz; rw [nuz_eq_pi']; rfl
  rw [e, hg, variance_sum_pi hmem]
  have hsite : ∀ i, Var[k i; tz B μ z i] ≤ ρ * ‖wv B v i‖ ^ 2 := fun i =>
    (f2_var_le_cov _ _).trans (mul_le_mul_of_nonneg_right (hρ i (wv B z i)) (sq_nonneg _))
  refine (Finset.sum_le_sum fun i _ => hsite i).trans ?_
  rw [← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : IsEmpty (Fin (0 * N)) := by rw [zero_mul]; infer_instance
    have hv : ‖v‖ = 0 := by
      have h := EuclideanSpace.real_norm_sq_eq v
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    simp [hv]
  · let i0 : Fin n := ⟨0, hn⟩
    have hr : 0 ≤ ρ := (f2_covNorm_nonneg _).trans (hρ i0 0)
    have hl : 0 ≤ lam := by
      have h := hlam (Pi.single i0 1)
      have h1 : ∑ i, (Pi.single i0 (1 : ℝ) : Fin n → ℝ) i ^ 2 = 1 := by
        simp [Pi.single_apply]
      rw [h1, mul_one] at h
      exact (Finset.sum_nonneg fun a _ => sq_nonneg _).trans h
    have := f2_wv_bound B lam hlam hl v
    nlinarith

end Main

end TFIMPhaseDiagram.Classical.A13

end
end

section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped BigOperators ENNReal RealInnerProductSpace Convolution ContDiff
noncomputable section

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical

section F3
variable {d : ℕ}

lemma f3_abs_mul_log_le (t : ℝ) (ht : 0 ≤ t) : |t * Real.log t| ≤ 1 + t ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have h1 := Real.log_le_sub_one_of_pos ht
  have h2 := Real.one_sub_inv_le_log_of_pos ht
  rw [abs_le]; constructor
  · have h3 : t * (1 - t⁻¹) ≤ t * Real.log t := mul_le_mul_of_nonneg_left h2 ht.le
    have e : t * (1 - t⁻¹) = t - 1 := by field_simp
    nlinarith
  · nlinarith

lemma f3_limit (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π] (C : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (b K' : ℝ)
    (hfm : ∀ k, Continuous (f k)) (hb : ∀ k x, 0 ≤ f k x ∧ f k x ≤ b)
    (hgm : ∀ k, Continuous (fun x => ‖fderiv ℝ (f k) x‖))
    (hgb : ∀ k x, ‖fderiv ℝ (f k) x‖ ≤ K')
    (hlim : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (G x)))
    (hglim : ∀ x, Tendsto (fun k => ‖fderiv ℝ (f k) x‖) atTop (𝓝 ‖fderiv ℝ G x‖))
    (hineq : ∀ k, ent π (fun x => f k x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ (f k) x‖ ^ 2 ∂π) :
    ent π (fun x => G x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ G x‖ ^ 2 ∂π := by
  have hml : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
  
  have hA : Tendsto (fun k => ∫ x, f k x ^ 2 * Real.log (f k x ^ 2) ∂π) atTop
      (𝓝 (∫ x, G x ^ 2 * Real.log (G x ^ 2) ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1 + (b ^ 2) ^ 2) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact (hml.comp ((hfm k).pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine (f3_abs_mul_log_le _ (sq_nonneg _)).trans ?_
      have h0 := hb k x
      have : f k x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ h0.1 h0.2 2
      nlinarith [sq_nonneg (f k x)]
    · exact (hml.tendsto _).comp ((hlim x).pow 2)
  have hB : Tendsto (fun k => ∫ x, f k x ^ 2 ∂π) atTop (𝓝 (∫ x, G x ^ 2 ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => b ^ 2) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact ((hfm k).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hb k x).1 (hb k x).2 2
    · exact (hlim x).pow 2
  have hR : Tendsto (fun k => ∫ x, ‖fderiv ℝ (f k) x‖ ^ 2 ∂π) atTop
      (𝓝 (∫ x, ‖fderiv ℝ G x‖ ^ 2 ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K' ^ 2) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact ((hgm k).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgb k x) 2
    · exact (hglim x).pow 2
  have hL : Tendsto (fun k => ent π (fun x => f k x ^ 2)) atTop (𝓝 (ent π (fun x => G x ^ 2))) := by
    unfold ent
    exact hA.sub ((hml.tendsto _).comp hB)
  exact le_of_tendsto_of_tendsto' hL (hR.const_mul (2 * C)) hineq

end F3

section F3b
variable {d : ℕ}

def f3_chi : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, by norm_num, by norm_num⟩

def f3_cut (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ := (f3_chi (d := d)) (((k : ℝ) + 1)⁻¹ • z)

def f3_moll (k : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity, by
    apply one_div_lt_one_div_of_lt (by positivity); linarith⟩

lemma f3_cut_bds (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ f3_cut k z ∧ f3_cut k z ≤ 1 :=
  ⟨(f3_chi (d := d)).nonneg, (f3_chi (d := d)).le_one⟩

lemma f3_cut_one (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) (hz : ‖z‖ ≤ (k : ℝ) + 1) : f3_cut k z = 1 := by
  unfold f3_cut
  apply ContDiffBump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by positivity : (0:ℝ) < (k : ℝ) + 1)]
  change ((k:ℝ) + 1)⁻¹ * ‖z‖ ≤ 1
  rw [inv_mul_le_iff₀ (by positivity)]; linarith

lemma f3_cut_zero (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) (hz : 2 * ((k : ℝ) + 1) ≤ ‖z‖) :
    f3_cut k z = 0 := by
  unfold f3_cut
  apply ContDiffBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by positivity : (0:ℝ) < (k : ℝ) + 1)]
  change (2:ℝ) ≤ ((k:ℝ) + 1)⁻¹ * ‖z‖
  rw [le_inv_mul_iff₀ (by positivity)]; linarith

lemma f3_cut_contDiff (k : ℕ) {n : ℕ∞} : ContDiff ℝ n (f3_cut (d := d) k) :=
  (f3_chi (d := d)).contDiff.comp (contDiff_const_smul _)

lemma f3_chi_dbd : ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ z, ‖fderiv ℝ (f3_chi (d := d)) z‖ ≤ Mχ := by
  have hc : Continuous (fderiv ℝ (f3_chi (d := d))) :=
    ((f3_chi (d := d)).contDiff (n := 1)).continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support ((f3_chi (d := d)).hasCompactSupport.fderiv ℝ)
  exact ⟨max M 0, le_max_right _ _, fun z => (hM z).trans (le_max_left _ _)⟩

lemma f3_cut_hasFDeriv (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (f3_cut k) ((fderiv ℝ (f3_chi (d := d)) (((k : ℝ) + 1)⁻¹ • z)).comp
      (((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _)) z := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => ((k : ℝ) + 1)⁻¹ • z)
      (((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).const_smul (((k : ℝ) + 1)⁻¹)
  have h2 := ((f3_chi (d := d)).contDiff (n := 1)).differentiable (by simp) (((k : ℝ) + 1)⁻¹ • z)
  exact h2.hasFDerivAt.comp z h1

lemma f3_cut_dbd (Mχ : ℝ) (hM0 : 0 ≤ Mχ) (hM : ∀ z, ‖fderiv ℝ (f3_chi (d := d)) z‖ ≤ Mχ)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ (f3_cut k) z‖ ≤ Mχ := by
  rw [(f3_cut_hasFDeriv k z).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hs : ‖((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
    refine (norm_smul_le (((k : ℝ) + 1)⁻¹) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).trans ?_
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0:ℝ) < (k : ℝ) + 1)]
    calc ((k:ℝ) + 1)⁻¹ * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 * 1 := by
          apply mul_le_mul _ (ContinuousLinearMap.norm_id_le) (norm_nonneg _) zero_le_one
          apply inv_le_one_of_one_le₀; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
      _ = 1 := by ring
  calc ‖fderiv ℝ (f3_chi (d := d)) (((k : ℝ) + 1)⁻¹ • z)‖ *
        ‖((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ Mχ * 1 :=
        mul_le_mul (hM _) hs (norm_nonneg _) hM0
    _ = Mχ := by ring

end F3b

section F3c
variable {d : ℕ}

def f3_h (G : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f3_cut k z * (G z - c)

lemma f3_h_cs (G : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (k : ℕ) : HasCompactSupport (f3_h G c k) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (2 * ((k : ℝ) + 1))) (fun z hz => ?_)
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  simp [f3_h, f3_cut_zero k z hz.le]

lemma f3_h_cd (G : EuclideanSpace ℝ (Fin d) → ℝ) (hG : Differentiable ℝ G) (hG' : Continuous (fderiv ℝ G))
    (c : ℝ) (k : ℕ) : ContDiff ℝ 1 (f3_h G c k) :=
  (f3_cut_contDiff k).mul ((contDiff_one_iff_fderiv.2 ⟨hG, hG'⟩).sub contDiff_const)

lemma f3_h_bds (G : EuclideanSpace ℝ (Fin d) → ℝ) (a b c : ℝ) (hc : c ≤ a)
    (hab : ∀ z, a ≤ G z ∧ G z ≤ b) (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ f3_h G c k z ∧ f3_h G c k z ≤ b - c := by
  obtain ⟨h0, h1⟩ := f3_cut_bds k z
  have := hab z
  unfold f3_h
  constructor
  · exact mul_nonneg h0 (by linarith)
  · calc f3_cut k z * (G z - c) ≤ 1 * (G z - c) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ b - c := by linarith

lemma f3_h_dbd (G : EuclideanSpace ℝ (Fin d) → ℝ) (hG : Differentiable ℝ G) (a b c : ℝ) (hc : c ≤ a)
    (hab : ∀ z, a ≤ G z ∧ G z ≤ b) (K : ℝ) (hK : ∀ z, ‖fderiv ℝ G z‖ ≤ K)
    (Mχ : ℝ) (hM0 : 0 ≤ Mχ) (hM : ∀ z, ‖fderiv ℝ (f3_chi (d := d)) z‖ ≤ Mχ)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ (f3_h G c k) z‖ ≤ K + (b - c) * Mχ := by
  have h1 := (f3_cut_hasFDeriv k z)
  have h2 := (hG z).hasFDerivAt.sub_const c
  have h3 := h1.mul h2
  have e : f3_h G c k = f3_cut k * fun x => G x - c := rfl
  rw [e, h3.fderiv, ← h1.fderiv]
  obtain ⟨c0, c1⟩ := f3_cut_bds k z
  have hz := hab z
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg c0,
    abs_of_nonneg (by linarith : (0:ℝ) ≤ G z - c)]
  have := f3_cut_dbd Mχ hM0 hM k z
  have hk := hK z
  have hKn : 0 ≤ K := le_trans (norm_nonneg _) hk
  nlinarith [norm_nonneg (fderiv ℝ G z), norm_nonneg (fderiv ℝ (f3_cut k) z)]

lemma f3_h_loc (G : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (k : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (hy : ‖y‖ < (k : ℝ) + 1) : f3_h G c k =ᶠ[𝓝 y] fun w => G w - c := by
  have ho : IsOpen {w : EuclideanSpace ℝ (Fin d) | ‖w‖ < (k : ℝ) + 1} :=
    isOpen_lt continuous_norm continuous_const
  filter_upwards [ho.mem_nhds hy] with w hw
  simp [f3_h, f3_cut_one k w (le_of_lt hw)]

lemma f3_conv_bd {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    (k : ℕ) (g : EuclideanSpace ℝ (Fin d) → F') (B : ℝ) (hg : ∀ y, ‖g y‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖((f3_moll (d := d) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤ B := by
  rw [convolution_lsmul]
  have hi : Integrable (fun t => (f3_moll (d := d) k).normed volume t * B) volume :=
    (f3_moll (d := d) k).integrable_normed.mul_const B
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun t => ?_)).trans ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ((f3_moll (d := d) k).nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (hg _) ((f3_moll (d := d) k).nonneg_normed t)
  · rw [integral_mul_const, (f3_moll (d := d) k).integral_normed, one_mul]

lemma f3_conv_nonneg (k : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ y, 0 ≤ g y)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ((f3_moll (d := d) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  rw [convolution_lsmul]
  exact integral_nonneg fun t => smul_nonneg ((f3_moll (d := d) k).nonneg_normed t) (hg _)

lemma f3_precomp (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (φ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin d)), volume] g) x =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  simp only [convolution_def]
  congr 1

end F3c

section F3d
variable {d : ℕ}

def f3_f (G : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => c + ((f3_moll (d := d) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    f3_h G c k) x

lemma f3_conv_smooth (G : EuclideanSpace ℝ (Fin d) → ℝ) (hG : Differentiable ℝ G)
    (hG' : Continuous (fderiv ℝ G)) (c : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ ((f3_moll (d := d) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      f3_h G c k) :=
  (f3_moll (d := d) k).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (f3_moll (d := d) k).contDiff_normed
    (f3_h_cd G hG hG' c k).continuous.locallyIntegrable

lemma f3_f_hasFDeriv (G : EuclideanSpace ℝ (Fin d) → ℝ) (hG : Differentiable ℝ G)
    (hG' : Continuous (fderiv ℝ G)) (c : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (f3_f G c k) (((f3_moll (d := d) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fderiv ℝ (f3_h G c k)) x) x := by
  have h := (f3_h_cs G c k).hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (((f3_moll (d := d) k).continuous_normed (μ := volume)).locallyIntegrable (μ := volume)) (f3_h_cd G hG hG' c k) x
  rw [f3_precomp] at h
  exact h.const_add c

lemma f3_tend {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [CompleteSpace F'] (g : ℕ → EuclideanSpace ℝ (Fin d) → F') (g0 : EuclideanSpace ℝ (Fin d) → F')
    (hg0 : Continuous g0) (hgm : ∀ k, Continuous (g k))
    (hloc : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin d)), ‖y‖ < (k : ℝ) + 1 → g k y = g0 y)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun k => ((f3_moll (d := d) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      g k) x) atTop (𝓝 (g0 x)) := by
  refine ContDiffBump.convolution_tendsto_right (φ := fun k => f3_moll (d := d) k) (g := g)
    (k := fun _ => x) ?_ (Eventually.of_forall fun k => (hgm k).aestronglyMeasurable) ?_ tendsto_const_nhds
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · have hev : ∀ᶠ p in atTop ×ˢ 𝓝 x, Function.uncurry g p = g0 p.2 := by
      have h1 : ∀ᶠ k in atTop, (⌈‖x‖⌉₊ : ℕ) + 1 ≤ k := eventually_ge_atTop _
      have h2 : ∀ᶠ y in 𝓝 x, y ∈ ball x 1 := ball_mem_nhds x one_pos
      filter_upwards [h1.prod_mk h2] with p hp
      obtain ⟨hk, hy⟩ := hp
      apply hloc
      have hy' : ‖p.2‖ < ‖x‖ + 1 := by
        have := norm_sub_norm_le p.2 x
        rw [mem_ball, dist_eq_norm] at hy; linarith
      have hc : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
      have hk' : ((⌈‖x‖⌉₊ : ℕ) : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast hk
      linarith
    exact ((hg0.tendsto x).comp tendsto_snd).congr' (hev.mono fun p hp => hp.symm)

lemma f3_main {d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π] (C : ℝ)
    (hLS : PhiSobBayes.LogSobolev π C) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG : Differentiable ℝ G) (hG' : Continuous (fderiv ℝ G)) (a b : ℝ) (ha : 0 < a)
    (hab : ∀ z, a ≤ G z ∧ G z ≤ b) (K : ℝ) (hK : ∀ z, ‖fderiv ℝ G z‖ ≤ K) :
    ent π (fun z => G z ^ 2) ≤ 2 * C * ∫ z, ‖fderiv ℝ G z‖ ^ 2 ∂π := by
  obtain ⟨Mχ, hM0, hM⟩ := f3_chi_dbd (d := d)
  set c := a / 2 with hcdef
  have hc0 : 0 < c := by positivity
  have hca : c ≤ a := by linarith
  have hsm : ∀ k, ContDiff ℝ ∞ (f3_f G c k) := fun k =>
    contDiff_const.add (f3_conv_smooth G hG hG' c k)
  have hfd : ∀ k x, fderiv ℝ (f3_f G c k) x =
      ((f3_moll (d := d) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fderiv ℝ (f3_h G c k)) x := fun k x => (f3_f_hasFDeriv G hG hG' c k x).fderiv
  have hbd : ∀ k x, 0 ≤ f3_f G c k x ∧ f3_f G c k x ≤ b := by
    intro k x
    have h1 := f3_conv_nonneg k (f3_h G c k) (fun y => (f3_h_bds G a b c hca hab k y).1) x
    have h2 := f3_conv_bd k (f3_h G c k) (b - c) (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (f3_h_bds G a b c hca hab k y).1]
      exact (f3_h_bds G a b c hca hab k y).2) x
    rw [Real.norm_eq_abs] at h2
    unfold f3_f
    constructor
    · linarith
    · linarith [le_abs_self (((f3_moll (d := d) k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        f3_h G c k) x)]
  apply f3_limit π C G (fun k => f3_f G c k) b (K + (b - c) * Mχ)
  · exact fun k => (hsm k).continuous
  · exact hbd
  · exact fun k => ((hsm k).continuous_fderiv (by simp)).norm
  · intro k x
    rw [hfd]
    exact f3_conv_bd k _ _ (fun y => f3_h_dbd G hG a b c hca hab K hK Mχ hM0 hM k y) x
  · intro x
    have := f3_tend (fun k => f3_h G c k) (fun y => G y - c) (hG.continuous.sub continuous_const)
      (fun k => (f3_h_cd G hG hG' c k).continuous)
      (fun k y hy => (f3_h_loc G c k y hy).eq_of_nhds) x
    have := this.const_add c
    simp only [add_sub_cancel] at this
    exact this
  · intro x
    have := f3_tend (fun k => fderiv ℝ (f3_h G c k)) (fderiv ℝ G) hG'
      (fun k => (f3_h_cd G hG hG' c k).continuous_fderiv (by simp))
      (fun k y hy => by
        rw [(f3_h_loc G c k y hy).fderiv_eq, fderiv_sub_const]) x
    simp_rw [hfd]
    exact (continuous_norm.tendsto _).comp this
  · intro k
    have hmem : f3_f G c k ∈ PhiSobBayes.testClass d (Set.Ioi 0) := by
      refine ⟨⟨c, _, f3_conv_smooth G hG hG' c k,
        (f3_moll (d := d) k).hasCompactSupport_normed.convolution _ (f3_h_cs G c k), rfl⟩, fun x => ?_⟩
      have := (hbd k x)
      have h1 := f3_conv_nonneg k (f3_h G c k) (fun y => (f3_h_bds G a b c hca hab k y).1) x
      show 0 < f3_f G c k x
      unfold f3_f; linarith
    have h := hLS _ hmem
    have hg : ∀ x, ‖gradient (f3_f G c k) x‖ = ‖fderiv ℝ (f3_f G c k) x‖ := fun x => by
      simp [gradient]
    simp only [hg] at h
    exact h

theorem lsi_extend' {d : ℕ} (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π] (C : ℝ)
    (hC : 0 ≤ C) (hLS : PhiSobBayes.LogSobolev π C) (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG : Differentiable ℝ G) (hG' : Continuous (fderiv ℝ G)) (a b : ℝ) (ha : 0 < a)
    (hab : ∀ z, a ≤ G z ∧ G z ≤ b) (K : ℝ) (hK : ∀ z, ‖fderiv ℝ G z‖ ≤ K) :
    ent π (fun z => G z ^ 2) ≤ 2 * C * ∫ z, ‖fderiv ℝ G z‖ ^ 2 ∂π :=
  f3_main π C hLS G hG hG' a b ha hab K hK

end F3d

end TFIMPhaseDiagram.Classical.A13

end
end

section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace TFIMPhaseDiagram.Classical.F7aAux
open TFIMPhaseDiagram.Classical

section Base
variable {n : ℕ} {A : Type} [MeasurableSpace A] (μ : Fin n → Measure A) [hμ : ∀ i, IsProbabilityMeasure (μ i)]
  (V : (Fin n → A) → ℝ)

def Zi (x : Fin n → A) (i : Fin n) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i)

def Zg : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp (V x)) ∂(Measure.pi μ)

def Kr (x : Fin n → A) (i : Fin n) : Measure (Fin n → A) :=
  (conditionalLaw μ V x i).map (fun y => Function.update x i y)

variable {μ V}

lemma exp_bounds (B : ℝ) (hB : ∀ x, |V x| ≤ B) (x : Fin n → A) :
    ENNReal.ofReal (Real.exp (-B)) ≤ ENNReal.ofReal (Real.exp (V x)) ∧
      ENNReal.ofReal (Real.exp (V x)) ≤ ENNReal.ofReal (Real.exp B) := by
  have h := abs_le.mp (hB x)
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.1), ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.2)⟩

lemma Zi_pos (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (x : Fin n → A) (i : Fin n) :
    Zi μ V x i ≠ 0 ∧ Zi μ V x i ≠ ∞ := by
  constructor
  · apply ne_of_gt
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-B)) := by simp [Real.exp_pos]
      _ = ∫⁻ _y, ENNReal.ofReal (Real.exp (-B)) ∂(μ i) := by simp
      _ ≤ Zi μ V x i := lintegral_mono (fun y => (exp_bounds B hB _).1)
  · apply ne_of_lt
    calc Zi μ V x i ≤ ∫⁻ _y, ENNReal.ofReal (Real.exp B) ∂(μ i) := lintegral_mono (fun y => (exp_bounds B hB _).2)
      _ < ∞ := by simp

lemma Zg_pos (B : ℝ) (hB : ∀ x, |V x| ≤ B) : Zg μ V ≠ 0 ∧ Zg μ V ≠ ∞ := by
  constructor
  · apply ne_of_gt
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-B)) := by simp [Real.exp_pos]
      _ = ∫⁻ _x, ENNReal.ofReal (Real.exp (-B)) ∂(Measure.pi μ) := by simp
      _ ≤ Zg μ V := lintegral_mono (fun y => (exp_bounds B hB _).1)
  · apply ne_of_lt
    calc Zg μ V ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp B) ∂(Measure.pi μ) := lintegral_mono (fun y => (exp_bounds B hB _).2)
      _ < ∞ := by simp

lemma meas_exp (hV : Measurable V) : Measurable (fun x => ENNReal.ofReal (Real.exp (V x))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hV)

lemma lint_nu (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) (hV : Measurable V) :
    ∫⁻ x, F x ∂(tilt (Measure.pi μ) V) =
      (Zg μ V)⁻¹ * ∫⁻ x, F x * ENNReal.ofReal (Real.exp (V x)) ∂(Measure.pi μ) := by
  unfold tilt Zg
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (meas_exp hV) hF]
  simp only [smul_eq_mul, Pi.mul_apply, mul_comm (ENNReal.ofReal _)]

lemma lint_K (x : Fin n → A) (i : Fin n) (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) (hV : Measurable V) :
    ∫⁻ z, F z ∂(Kr μ V x i) =
      (Zi μ V x i)⁻¹ * ∫⁻ y, F (Function.update x i y) *
        ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i) := by
  unfold Kr conditionalLaw tilt Zi
  rw [lintegral_map hF (measurable_update x (a := i)), lintegral_smul_measure]
  have h := lintegral_withDensity_eq_lintegral_mul (μ i)
    (f := fun y => ENNReal.ofReal (Real.exp (V (Function.update x i y))))
    ((meas_exp hV).comp (measurable_update x (a := i))) (hF.comp (measurable_update x (a := i)))
  simp only [Function.comp_def, Pi.mul_apply] at h
  rw [h]
  simp only [smul_eq_mul, mul_comm (ENNReal.ofReal _)]

lemma Kr_update (x : Fin n → A) (i : Fin n) (y : A) : Kr μ V (Function.update x i y) i = Kr μ V x i := by
  unfold Kr conditionalLaw
  simp only [Function.update_idem]

lemma Zi_update (x : Fin n → A) (i : Fin n) (y : A) : Zi μ V (Function.update x i y) i = Zi μ V x i := by
  unfold Zi
  simp only [Function.update_idem]

lemma key (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (i : Fin n)
    (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) (s : (Fin n → A) → ℝ≥0∞) (hs : Measurable s)
    (hsi : ∀ x y, s (Function.update x i y) = s x)
    (hK : Measurable (fun x => ∫⁻ z, F z ∂(Kr μ V x i))) :
    ∫⁻ x, (∫⁻ z, F z ∂(Kr μ V x i)) * s x ∂(tilt (Measure.pi μ) V) =
      ∫⁻ x, F x * s x ∂(tilt (Measure.pi μ) V) := by
  rw [lint_nu (fun x => (∫⁻ z, F z ∂(Kr μ V x i)) * s x) (hK.mul hs) hV,
    lint_nu (fun x => F x * s x) (hF.mul hs) hV]
  congr 1
  rcases isEmpty_or_nonempty (Fin n → A) with he | ⟨⟨x0⟩⟩
  · simp [lintegral_of_isEmpty]
  have hm1 : Measurable (fun x => (∫⁻ z, F z ∂(Kr μ V x i)) * s x * ENNReal.ofReal (Real.exp (V x))) :=
    (hK.mul hs).mul (meas_exp hV)
  have hm2 : Measurable (fun x => F x * s x * ENNReal.ofReal (Real.exp (V x))) := (hF.mul hs).mul (meas_exp hV)
  rw [lintegral_eq_lmarginal_univ x0, lintegral_eq_lmarginal_univ x0,
    ← Finset.insert_erase (Finset.mem_univ i),
    lmarginal_insert' _ hm1 (Finset.notMem_erase i _), lmarginal_insert' _ hm2 (Finset.notMem_erase i _)]
  congr 1
  funext x
  obtain ⟨hz0, hzt⟩ := Zi_pos (μ := μ) B hB hV x i
  simp only [Kr_update, hsi]
  rw [lint_K x i F hF hV]
  have hme : Measurable (fun y => ENNReal.ofReal (Real.exp (V (Function.update x i y)))) :=
    (meas_exp hV).comp (measurable_update x (a := i))
  have hmF : Measurable (fun y => F (Function.update x i y) *
      ENNReal.ofReal (Real.exp (V (Function.update x i y)))) :=
    (hF.comp (measurable_update x (a := i))).mul hme
  rw [lintegral_const_mul _ hme]
  have e2 : ∀ y, F (Function.update x i y) * s x * ENNReal.ofReal (Real.exp (V (Function.update x i y))) =
      s x * (F (Function.update x i y) * ENNReal.ofReal (Real.exp (V (Function.update x i y)))) := by
    intro y; ring
  simp_rw [e2]
  rw [lintegral_const_mul _ hmF]
  change (Zi μ V x i)⁻¹ * _ * s x * Zi μ V x i = _
  calc (Zi μ V x i)⁻¹ * (∫⁻ y, F (Function.update x i y) *
        ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i)) * s x * Zi μ V x i
      = s x * (∫⁻ y, F (Function.update x i y) *
        ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i)) * ((Zi μ V x i)⁻¹ * Zi μ V x i) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hz0 hzt, mul_one]

lemma lintK_meas (hV : Measurable V) (i : Fin n) (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun x => ∫⁻ z, F z ∂(Kr μ V x i)) := by
  have e : (fun x => ∫⁻ z, F z ∂(Kr μ V x i)) = fun x => (Zi μ V x i)⁻¹ *
      ∫⁻ y, F (Function.update x i y) * ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i) :=
    funext (fun x => lint_K x i F hF hV)
  rw [e]
  apply Measurable.mul
  · unfold Zi
    exact (Measurable.lintegral_prod_right'
      (f := fun p : (Fin n → A) × A => ENNReal.ofReal (Real.exp (V (Function.update p.1 i p.2))))
      ((meas_exp hV).comp (measurable_update' (a := i)))).inv
  · exact Measurable.lintegral_prod_right'
      (f := fun p : (Fin n → A) × A => F (Function.update p.1 i p.2) *
        ENNReal.ofReal (Real.exp (V (Function.update p.1 i p.2))))
      ((hF.comp (measurable_update' (a := i))).mul ((meas_exp hV).comp (measurable_update' (a := i))))

lemma Kr_meas (hV : Measurable V) (i : Fin n) : Measurable (fun x => Kr μ V x i) :=
  Measure.measurable_of_measurable_coe _ (fun E hE => by
    have := lintK_meas (μ := μ) hV i (E.indicator 1) (measurable_one.indicator hE)
    simpa [lintegral_indicator_one hE] using this)

variable (μ V) in

def psi (φ : (Fin n → A) → ℝ≥0∞) (i : Fin n) (x : Fin n → A) : ℝ≥0∞ := ∫⁻ z, φ z ∂(Kr μ V x i)

lemma psi_update (φ : (Fin n → A) → ℝ≥0∞) (i : Fin n) (x : Fin n → A) (y : A) :
    psi μ V φ i (Function.update x i y) = psi μ V φ i x := by
  unfold psi; rw [Kr_update]

lemma psi_meas (hV : Measurable V) (φ : (Fin n → A) → ℝ≥0∞) (hφ : Measurable φ) (i : Fin n) :
    Measurable (psi μ V φ i) := lintK_meas hV i φ hφ

lemma bind_eq (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V)
    (φ : (Fin n → A) → ℝ≥0∞) (hφ : Measurable φ) (i : Fin n) :
    ((tilt (Measure.pi μ) V).withDensity φ).bind (fun x => Kr μ V x i) =
      (tilt (Measure.pi μ) V).withDensity (psi μ V φ i) := by
  ext E hE
  have hkE : Measurable (fun x => Kr μ V x i E) := (Measure.measurable_coe hE).comp (Kr_meas hV i)
  rw [Measure.bind_apply hE (Kr_meas hV i).aemeasurable, withDensity_apply _ hE,
    lintegral_withDensity_eq_lintegral_mul _ hφ hkE, ← lintegral_indicator hE]
  have h1 := key (μ := μ) B hB hV i φ hφ (fun x => Kr μ V x i E) hkE (fun x y => by simp only [Kr_update])
    (lintK_meas (μ := μ) hV i φ hφ)
  have h2 := key (μ := μ) B hB hV i (E.indicator 1) (measurable_one.indicator hE) (psi μ V φ i) (psi_meas hV φ hφ i)
    (psi_update φ i) (lintK_meas (μ := μ) hV i _ (measurable_one.indicator hE))
  simp only [lintegral_indicator_one hE] at h2
  have e3 : ∀ x, E.indicator 1 x * psi μ V φ i x = E.indicator (psi μ V φ i) x := by
    intro x; by_cases hx : x ∈ E <;> simp [hx]
  simp only [e3] at h2
  simp only [Pi.mul_apply]
  rw [← h2, ← h1]
  unfold psi
  congr 1; funext x; ring

lemma glauber_eq (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V)
    (φ : (Fin n → A) → ℝ≥0∞) (hφ : Measurable φ) :
    glauberStep μ V ((tilt (Measure.pi μ) V).withDensity φ) =
      (tilt (Measure.pi μ) V).withDensity (fun x => ENNReal.ofReal (1 / (n : ℝ)) * ∑ i, psi μ V φ i x) := by
  unfold glauberStep
  have hb : ∀ i, ((tilt (Measure.pi μ) V).withDensity φ).bind (fun x =>
      (conditionalLaw μ V x i).map (fun y => Function.update x i y)) =
      (tilt (Measure.pi μ) V).withDensity (psi μ V φ i) := fun i => bind_eq B hB hV φ hφ i
  simp only [hb]
  ext E hE
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, withDensity_apply _ hE,
    lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ => psi_meas hV φ hφ i)),
    lintegral_finsetSum _ (fun i _ => psi_meas hV φ hφ i), smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [withDensity_apply _ hE]

lemma Kr_prob (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (x : Fin n → A) (i : Fin n) :
    IsProbabilityMeasure (Kr μ V x i) := by
  constructor
  have h := lint_K (μ := μ) x i (fun _ => 1) measurable_const hV
  simp only [one_mul] at h
  rw [← lintegral_one, h]
  obtain ⟨h0, ht⟩ := Zi_pos (μ := μ) B hB hV x i
  exact ENNReal.inv_mul_cancel h0 ht

lemma fiber {X : Type} [MeasurableSpace X] (K : Measure X) [IsProbabilityMeasure K] (g : X → ℝ≥0∞)
    (hg : Measurable g) (ha : ∫⁻ z, g z ∂K ≠ ∞) :
    ∫⁻ z, ENNReal.ofReal (klFun (g z).toReal) ∂K =
      ENNReal.ofReal (klFun (∫⁻ z, g z ∂K).toReal) +
        ∫⁻ z, ENNReal.ofReal ((∫⁻ z, g z ∂K).toReal * klFun ((g z).toReal / (∫⁻ z, g z ∂K).toReal)) ∂K := by
  set a := (∫⁻ z, g z ∂K).toReal with ha_def
  have hfm : Measurable (fun z => (g z).toReal) := hg.ennreal_toReal
  have hlt : ∀ᵐ z ∂K, g z < ∞ := ae_lt_top hg ha
  have hint : Integrable (fun z => (g z).toReal) K := integrable_toReal_of_lintegral_ne_top hg.aemeasurable ha
  have hia : ∫ z, (g z).toReal ∂K = a := integral_toReal hg.aemeasurable hlt
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  rcases ha0.eq_or_lt with h0 | hpos
  · 
    have hz : (fun z => (g z).toReal) =ᵐ[K] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg (fun z => ENNReal.toReal_nonneg) hint, hia, ← h0]
    rw [← h0]
    have e1 : ∫⁻ z, ENNReal.ofReal (klFun (g z).toReal) ∂K = ∫⁻ _z, ENNReal.ofReal (klFun 0) ∂K :=
      lintegral_congr_ae (hz.mono (fun z hz => by simp only [Pi.zero_apply] at hz; simp only [hz]))
    rw [e1]; simp [klFun]
  · 
    have hpt : ∀ z, klFun (g z).toReal = a * klFun ((g z).toReal / a) +
        (klFun a + ((g z).toReal - a) * Real.log a) := by
      intro z
      have hf0 : 0 ≤ (g z).toReal := ENNReal.toReal_nonneg
      unfold klFun
      rcases hf0.eq_or_lt with hf | hf
      · rw [← hf]; simp; ring
      · rw [Real.log_div hf.ne' hpos.ne']; field_simp; ring
    have hu0 : ∀ z, 0 ≤ a * klFun ((g z).toReal / a) :=
      fun z => mul_nonneg ha0 (klFun_nonneg (div_nonneg ENNReal.toReal_nonneg ha0))
    have hwi : Integrable (fun z => klFun a + ((g z).toReal - a) * Real.log a) K :=
      (integrable_const _).add ((hint.sub (integrable_const a)).mul_const _)
    have hi2 : Integrable (fun z => ((g z).toReal - a) * Real.log a) K := (hint.sub (integrable_const a)).mul_const _
    have hz2 : ∫ z, ((g z).toReal - a) * Real.log a ∂K = 0 := by
      rw [integral_mul_const, integral_sub hint (integrable_const a), hia, integral_const]; simp
    have hwint : ∫ z, (klFun a + ((g z).toReal - a) * Real.log a) ∂K = klFun a := by
      rw [integral_add (integrable_const _) hi2, hz2, integral_const]; simp
    have hum : AEStronglyMeasurable (fun z => a * klFun ((g z).toReal / a)) K :=
      (Measurable.const_mul (by unfold klFun; fun_prop) a).aestronglyMeasurable
    simp_rw [hpt]
    by_cases hu : Integrable (fun z => a * klFun ((g z).toReal / a)) K
    · have hs : Integrable (fun z => a * klFun ((g z).toReal / a) + (klFun a + ((g z).toReal - a) * Real.log a)) K :=
        hu.add hwi
      have hs0 : 0 ≤ᵐ[K] fun z => a * klFun ((g z).toReal / a) + (klFun a + ((g z).toReal - a) * Real.log a) :=
        ae_of_all _ (fun z => by show (0:ℝ) ≤ _ + _; rw [← hpt]; exact klFun_nonneg ENNReal.toReal_nonneg)
      rw [← ofReal_integral_eq_lintegral_ofReal hs hs0, ← ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ hu0),
        integral_add hu hwi, hwint, add_comm, ENNReal.ofReal_add (klFun_nonneg ha0) (integral_nonneg hu0)]
    · have h1 : ∫⁻ z, ENNReal.ofReal (a * klFun ((g z).toReal / a)) ∂K = ∞ := by
        by_contra hne
        exact hu ((lintegral_ofReal_ne_top_iff_integrable hum (ae_of_all _ hu0)).mp hne)
      have h2 : ∫⁻ z, ENNReal.ofReal (a * klFun ((g z).toReal / a) +
          (klFun a + ((g z).toReal - a) * Real.log a)) ∂K = ∞ := by
        by_contra hne
        have hs0 : 0 ≤ᵐ[K] fun z => a * klFun ((g z).toReal / a) + (klFun a + ((g z).toReal - a) * Real.log a) :=
          ae_of_all _ (fun z => by show (0:ℝ) ≤ _ + _; rw [← hpt]; exact klFun_nonneg ENNReal.toReal_nonneg)
        have hi := (lintegral_ofReal_ne_top_iff_integrable (hum.add hwi.aestronglyMeasurable) hs0).mp hne
        exact hu (by simpa using hi.sub hwi)
      rw [h1, h2]; simp

lemma psi_lint (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (φ : (Fin n → A) → ℝ≥0∞) (hφ : Measurable φ)
    (i : Fin n) : ∫⁻ x, psi μ V φ i x ∂(tilt (Measure.pi μ) V) = ∫⁻ x, φ x ∂(tilt (Measure.pi μ) V) := by
  have h := key (μ := μ) B hB hV i φ hφ (fun _ => 1) measurable_const (fun _ _ => rfl) (lintK_meas hV i φ hφ)
  simp only [mul_one] at h
  exact h

lemma chain (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (φ : (Fin n → A) → ℝ≥0∞) (hφ : Measurable φ)
    (hφ1 : ∫⁻ x, φ x ∂(tilt (Measure.pi μ) V) ≠ ∞) (i : Fin n) :
    ∫⁻ x, ENNReal.ofReal (klFun (φ x).toReal) ∂(tilt (Measure.pi μ) V) =
      ∫⁻ x, ENNReal.ofReal (klFun (psi μ V φ i x).toReal) ∂(tilt (Measure.pi μ) V) +
      ∫⁻ x, ENNReal.ofReal ((psi μ V φ i x).toReal * klFun ((φ x).toReal / (psi μ V φ i x).toReal))
        ∂(tilt (Measure.pi μ) V) := by
  have hpm := psi_meas (μ := μ) hV φ hφ i
  have hFm : Measurable (fun z => ENNReal.ofReal (klFun (φ z).toReal)) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp hφ.ennreal_toReal)
  have hHm : Measurable (fun z => ENNReal.ofReal ((psi μ V φ i z).toReal *
      klFun ((φ z).toReal / (psi μ V φ i z).toReal))) :=
    ENNReal.measurable_ofReal.comp (hpm.ennreal_toReal.mul
      (measurable_klFun.comp (hφ.ennreal_toReal.div hpm.ennreal_toReal)))
  have hPm : Measurable (fun z => ENNReal.ofReal (klFun (psi μ V φ i z).toReal)) :=
    ENNReal.measurable_ofReal.comp (measurable_klFun.comp hpm.ennreal_toReal)
  have h1 := key (μ := μ) B hB hV i _ hFm (fun _ => 1) measurable_const (fun _ _ => rfl) (lintK_meas hV i _ hFm)
  have h2 := key (μ := μ) B hB hV i _ hHm (fun _ => 1) measurable_const (fun _ _ => rfl) (lintK_meas hV i _ hHm)
  simp only [mul_one] at h1 h2
  have hlt : ∀ᵐ x ∂(tilt (Measure.pi μ) V), psi μ V φ i x < ∞ :=
    ae_lt_top hpm (by rw [psi_lint B hB hV φ hφ i]; exact hφ1)
  rw [← h1, ← h2, ← lintegral_add_left hPm]
  apply lintegral_congr_ae
  filter_upwards [hlt] with x hx
  have := Kr_prob (μ := μ) B hB hV x i
  have hf := fiber (Kr μ V x i) φ hφ hx.ne
  rw [hf]
  congr 1
  have hc : ∀ y, psi μ V φ i (Function.update x i y) = ∫⁻ z, φ z ∂(Kr μ V x i) :=
    fun y => psi_update φ i x y
  generalize (∫⁻ z, φ z ∂(Kr μ V x i)) = c at hc ⊢
  have hgm : Measurable (fun z => ENNReal.ofReal (c.toReal * klFun ((φ z).toReal / c.toReal))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (measurable_klFun.comp (hφ.ennreal_toReal.div measurable_const)))
  have hu : Measurable (fun y => Function.update x i y) := measurable_update x (a := i)
  rw [show Kr μ V x i = (conditionalLaw μ V x i).map (fun y => Function.update x i y) from rfl,
    lintegral_map hgm hu, lintegral_map hHm hu]
  congr 1; funext y
  rw [hc]

lemma nu_prob (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) : IsProbabilityMeasure (tilt (Measure.pi μ) V) := by
  constructor
  rw [← lintegral_one, lint_nu (fun _ => 1) measurable_const hV]
  simp only [one_mul]
  exact ENNReal.inv_mul_cancel (Zg_pos (μ := μ) B hB).1 (Zg_pos (μ := μ) B hB).2

variable (A) in

def invSigma (i : Fin n) : MeasurableSpace (Fin n → A) where
  MeasurableSet' S := ∀ x y, (Function.update x i y ∈ S ↔ x ∈ S)
  measurableSet_empty := by simp
  measurableSet_compl S h := by intro x y; simp only [Set.mem_compl_iff]; rw [h x y]
  measurableSet_iUnion f hf := by
    intro x y; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, (hf k x y).1 hk⟩, fun ⟨k, hk⟩ => ⟨k, (hf k x y).2 hk⟩⟩

omit hμ in
lemma outside_le_inv (i : Fin n) : outsideSigma (A := A) i ≤ invSigma A i := by
  unfold outsideSigma
  refine iSup_le (fun j => ?_)
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  intro x y
  simp only [Set.mem_preimage, Function.update_of_ne j.2]

omit hμ in
lemma outside_le_pi (i : Fin n) : outsideSigma (A := A) i ≤ MeasurableSpace.pi :=
  iSup_le (fun j => (measurable_pi_apply j.val).comap_le)

omit hμ in
lemma meas_outside (i : Fin n) (g : (Fin n → A) → ℝ≥0∞) (hg : Measurable g)
    (hgi : ∀ x y, g (Function.update x i y) = g x) (a0 : A) : Measurable[outsideSigma i] g := by
  have hr : Measurable[outsideSigma i] (fun x : Fin n → A => Function.update x i a0) := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap _ (⨆ j, MeasurableSpace.comap (fun b : Fin n → A => b j) _) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le (fun j => ?_)
    rw [MeasurableSpace.comap_comp]
    by_cases h : j = i
    · subst h
      have e : ((fun b : Fin n → A => b j) ∘ fun x => Function.update x j a0) = fun _ => a0 := by
        funext x; simp
      rw [e]
      intro S hS
      obtain ⟨T, hT, rfl⟩ := hS
      by_cases ha : a0 ∈ T
      · have : (fun _ : Fin n → A => a0) ⁻¹' T = Set.univ := by ext x; simp [ha]
        rw [this]; exact @MeasurableSet.univ _ (outsideSigma j)
      · have : (fun _ : Fin n → A => a0) ⁻¹' T = ∅ := by ext x; simp [ha]
        rw [this]; exact @MeasurableSet.empty _ (outsideSigma j)
    · have e : ((fun b : Fin n → A => b j) ∘ fun x => Function.update x i a0) = fun b => b j := by
        funext x; simp [Function.update_of_ne h]
      rw [e]
      exact le_iSup (fun j' : {j' : Fin n // j' ≠ i} =>
        MeasurableSpace.comap (fun x : Fin n → A => x j'.val) inferInstance) ⟨j, h⟩
  have e : g = g ∘ (fun x => Function.update x i a0) := funext (fun x => (hgi x a0).symm)
  rw [e]
  exact hg.comp hr

lemma condexp_psi (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (φ : (Fin n → A) → ℝ≥0∞)
    (hφ : Measurable φ) (hφ1 : ∫⁻ x, φ x ∂(tilt (Measure.pi μ) V) ≠ ∞) (i : Fin n) :
    (fun x => (psi μ V φ i x).toReal) =ᵐ[tilt (Measure.pi μ) V]
      (tilt (Measure.pi μ) V)[(fun x => (φ x).toReal) | outsideSigma i] := by
  obtain ⟨a0⟩ := nonempty_of_isProbabilityMeasure (μ i)
  have := nu_prob (μ := μ) B hB hV
  have hpm := psi_meas (μ := μ) hV φ hφ i
  have hp1 : ∫⁻ x, psi μ V φ i x ∂(tilt (Measure.pi μ) V) ≠ ∞ := by rw [psi_lint B hB hV φ hφ i]; exact hφ1
  have hltp : ∀ᵐ x ∂(tilt (Measure.pi μ) V), psi μ V φ i x < ∞ := ae_lt_top hpm hp1
  have hltf : ∀ᵐ x ∂(tilt (Measure.pi μ) V), φ x < ∞ := ae_lt_top hφ hφ1
  refine ae_eq_condExp_of_forall_setIntegral_eq (outside_le_pi i)
    (integrable_toReal_of_lintegral_ne_top hφ.aemeasurable hφ1) ?_ ?_ ?_
  · intro S _ _
    exact (integrable_toReal_of_lintegral_ne_top hpm.aemeasurable hp1).integrableOn
  · intro S hS _
    have hSm : MeasurableSet S := outside_le_pi i S hS
    have hinv : ∀ x y, (Function.update x i y ∈ S ↔ x ∈ S) := outside_le_inv i S hS
    have h := key (μ := μ) B hB hV i φ hφ (S.indicator 1) (measurable_one.indicator hSm)
      (fun x y => by
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hinv x y).2 hx)]; rfl
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx ((hinv x y).1 h))]) (lintK_meas hV i φ hφ)
    rw [integral_toReal hpm.aemeasurable.restrict (ae_restrict_of_ae hltp),
      integral_toReal hφ.aemeasurable.restrict (ae_restrict_of_ae hltf)]
    congr 1
    rw [← lintegral_indicator hSm, ← lintegral_indicator hSm]
    have e1 : ∀ (g : (Fin n → A) → ℝ≥0∞) x, g x * S.indicator 1 x = S.indicator g x := by
      intro g x; by_cases hx : x ∈ S <;> simp [hx]
    change ∫⁻ x, psi μ V φ i x * S.indicator 1 x ∂(tilt (Measure.pi μ) V) = _ at h
    simp only [e1] at h
    exact h
  · exact (meas_outside i _ hpm (psi_update φ i) a0).ennreal_toReal.aestronglyMeasurable

end Base
end TFIMPhaseDiagram.Classical.F7aAux

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical
variable {n : ℕ}

lemma f7a_klS_eq {g c : ℝ} (hg : 0 < g) (hc : 0 < c) :
    c * klScalar (g / c) = g * Real.log g - Real.log c * g - g + c := by
  unfold klScalar; rw [Real.log_div hg.ne' hc.ne']; field_simp

lemma f7a_klS_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ klScalar x := by
  have : klScalar x = klFun x := by unfold klScalar klFun; ring
  rw [this]; exact klFun_nonneg hx

lemma f7a_klS_meas : Measurable klScalar := by
  unfold klScalar
  exact ((measurable_id.mul Real.measurable_log).sub measurable_id).add_const 1

lemma f7a_log_bd {y δ M : ℝ} (hδ : 0 < δ) (h1 : δ ≤ y) (h2 : y ≤ M) :
    |Real.log y| ≤ |Real.log δ| + |Real.log M| := by
  have a := Real.log_le_log hδ h1
  have b := Real.log_le_log (by linarith) h2
  rw [abs_le]; constructor <;>
    linarith [neg_abs_le (Real.log δ), le_abs_self (Real.log M), abs_nonneg (Real.log δ), abs_nonneg (Real.log M)]

lemma f7a_pt_bd {g c δ M : ℝ} (hδ : 0 < δ) (hg1 : δ ≤ g) (hg2 : g ≤ M) (hc1 : δ ≤ c) (hc2 : c ≤ M) :
    0 ≤ c * klScalar (g / c) ∧
      c * klScalar (g / c) ≤ 2 * M * (|Real.log δ| + |Real.log M|) + M := by
  have hg : 0 < g := by linarith
  have hc : 0 < c := by linarith
  refine ⟨mul_nonneg hc.le (f7a_klS_nonneg (div_nonneg hg.le hc.le)), ?_⟩
  rw [f7a_klS_eq hg hc]
  set L := |Real.log δ| + |Real.log M|
  have lg := f7a_log_bd hδ hg1 hg2
  have lc := f7a_log_bd hδ hc1 hc2
  have e1 : g * Real.log g ≤ M * L := by
    have := le_abs_self (Real.log g)
    calc g * Real.log g ≤ g * |Real.log g| := mul_le_mul_of_nonneg_left this hg.le
      _ ≤ M * L := mul_le_mul hg2 lg (abs_nonneg _) (by linarith)
  have e2 : -(Real.log c * g) ≤ L * M := by
    have := neg_abs_le (Real.log c)
    calc -(Real.log c * g) = (-Real.log c) * g := by ring
      _ ≤ |Real.log c| * g := mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (Real.log c)]) hg.le
      _ ≤ L * M := mul_le_mul lc hg2 hg.le (abs_nonneg _ |>.trans lc)
  nlinarith

lemma f7a_bdd_int {α : Type} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m] (g : α → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : Integrable g m :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

lemma f7a_ent_formula {α : Type} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
    (g : α → ℝ) (hgm : Measurable g) (δ M : ℝ) (hδ : 0 < δ) (hg : ∀ x, δ ≤ g x ∧ g x ≤ M) :
    δ ≤ ∫ x, g x ∂m ∧ ∫ x, g x ∂m ≤ M ∧
    Integrable (fun x => (∫ x, g x ∂m) * klScalar (g x / ∫ x, g x ∂m)) m ∧
    ∫ x, (∫ x, g x ∂m) * klScalar (g x / ∫ x, g x ∂m) ∂m = ent m g := by
  have hgi : Integrable g m := f7a_bdd_int m g hgm M (fun x => by
    rw [abs_le]; constructor <;> linarith [(hg x).1, (hg x).2])
  have hc1 : δ ≤ ∫ x, g x ∂m := by
    calc δ = ∫ _x, δ ∂m := by simp
      _ ≤ _ := integral_mono (integrable_const _) hgi (fun x => (hg x).1)
  have hc2 : ∫ x, g x ∂m ≤ M := by
    calc ∫ x, g x ∂m ≤ ∫ _x, M ∂m := integral_mono hgi (integrable_const _) (fun x => (hg x).2)
      _ = M := by simp
  set c := ∫ x, g x ∂m with hc
  have hcpos : 0 < c := by linarith
  set L := |Real.log δ| + |Real.log M|
  have hglm : Measurable (fun x => g x * Real.log (g x)) := hgm.mul (Real.measurable_log.comp hgm)
  have hgl : Integrable (fun x => g x * Real.log (g x)) m := f7a_bdd_int m _ hglm (M * L) (fun x => by
    rw [abs_mul]
    have h0 : 0 ≤ g x := by linarith [(hg x).1]
    rw [abs_of_nonneg h0]
    exact mul_le_mul (hg x).2 (f7a_log_bd hδ (hg x).1 (hg x).2) (abs_nonneg _) (by linarith))
  have hint : Integrable (fun x => c * klScalar (g x / c)) m := by
    refine f7a_bdd_int m _ (measurable_const.mul (f7a_klS_meas.comp (hgm.div_const c))) (2 * M * L + M) ?_
    intro x
    obtain ⟨a, b⟩ := f7a_pt_bd hδ (hg x).1 (hg x).2 hc1 hc2
    rw [abs_of_nonneg a]; exact b
  refine ⟨hc1, hc2, hint, ?_⟩
  have e : ∀ x, c * klScalar (g x / c) = (g x * Real.log (g x) - Real.log c * g x) - g x + c :=
    fun x => f7a_klS_eq (by linarith [(hg x).1]) hcpos
  simp_rw [e]
  have hC : Integrable (fun x => Real.log c * g x) m := hgi.const_mul _
  have hB : Integrable (fun x => g x * Real.log (g x) - Real.log c * g x) m := hgl.sub hC
  have hA : Integrable (fun x => g x * Real.log (g x) - Real.log c * g x - g x) m := hB.sub hgi
  rw [integral_add hA (integrable_const c), integral_sub hB hgi, integral_sub hgl hC,
    integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul]
  unfold ent; rw [← hc]; ring

theorem entropy_eq' {α : Type} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
    (f : α → ℝ) (hf : Measurable f) (δ M : ℝ) (hδ : 0 < δ) (hfb : ∀ x, δ ≤ f x ∧ f x ≤ M) :
    entropy m f = ENNReal.ofReal (ent m f) := by
  obtain ⟨h1, h2, hint, heq⟩ := f7a_ent_formula m f hf δ M hδ hfb
  unfold entropy
  dsimp only
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x =>
    (f7a_pt_bd hδ (hfb x).1 (hfb x).2 h1 h2).1)]

theorem ent_nonneg' {α : Type} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
    (f : α → ℝ) (hf : Measurable f) (δ M : ℝ) (hδ : 0 < δ) (hfb : ∀ x, δ ≤ f x ∧ f x ≤ M) :
    0 ≤ ent m f := by
  obtain ⟨h1, h2, hint, heq⟩ := f7a_ent_formula m f hf δ M hδ hfb
  rw [← heq]
  exact integral_nonneg fun x => (f7a_pt_bd hδ (hfb x).1 (hfb x).2 h1 h2).1

theorem condEnt_eq' {A : Type} [MeasurableSpace A] (ν0 : Fin n → Measure A) [∀ i, IsProbabilityMeasure (ν0 i)]
    (V : (Fin n → A) → ℝ) (hV : Measurable V) (BV : ℝ) (hBV : ∀ x, |V x| ≤ BV)
    (f : (Fin n → A) → ℝ) (hf : Measurable f) (δ M : ℝ) (hδ : 0 < δ) (hfb : ∀ x, δ ≤ f x ∧ f x ≤ M)
    (i : Fin n) :
    conditionalEntropy (tilt (Measure.pi ν0) V) f i =
      ENNReal.ofReal (∫ x, ent (conditionalLaw ν0 V x i) (fun t => f (Function.update x i t))
        ∂(tilt (Measure.pi ν0) V)) := by
  set ν := tilt (Measure.pi ν0) V with hν
  have hνp : IsProbabilityMeasure ν := F7aAux.nu_prob (μ := ν0) BV hBV hV
  have hf0 : ∀ x, 0 ≤ f x := fun x => by linarith [(hfb x).1]
  set φ : (Fin n → A) → ℝ≥0∞ := fun x => ENNReal.ofReal (f x) with hφdef
  have hφ : Measurable φ := ENNReal.measurable_ofReal.comp hf
  have hφ1 : ∫⁻ x, φ x ∂ν ≠ ∞ := by
    apply ne_of_lt
    calc ∫⁻ x, φ x ∂ν ≤ ∫⁻ _x, ENNReal.ofReal M ∂ν :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hfb x).2
      _ < ∞ := by simp
  have hce := F7aAux.condexp_psi (μ := ν0) BV hBV hV φ hφ hφ1 i
  have hφf : (fun x => (φ x).toReal) = f := funext fun x => ENNReal.toReal_ofReal (hf0 x)
  rw [hφf] at hce
  have hCL : ∀ x, IsProbabilityMeasure (conditionalLaw ν0 V x i) := by
    intro x
    have := F7aAux.Kr_prob (μ := ν0) BV hBV hV x i
    constructor
    have h := this.measure_univ
    unfold F7aAux.Kr at h
    rwa [Measure.map_apply (measurable_update x) MeasurableSet.univ, Set.preimage_univ] at h
  set p : (Fin n → A) → ℝ := fun x => (F7aAux.psi ν0 V φ i x).toReal with hp
  have hpm : Measurable p := (F7aAux.psi_meas hV φ hφ i).ennreal_toReal
  have hpu : ∀ x t, p (Function.update x i t) = p x := fun x t => by
    simp only [hp, F7aAux.psi_update]
  have hpx : ∀ x, p x = ∫ t, f (Function.update x i t) ∂(conditionalLaw ν0 V x i) := by
    intro x
    simp only [hp, F7aAux.psi, F7aAux.Kr]
    rw [lintegral_map hφ (measurable_update x), integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t => hf0 _) (hf.comp (measurable_update x)).aestronglyMeasurable]
  have hstep1 : conditionalEntropy ν f i = ∫⁻ x, ENNReal.ofReal (p x * klScalar (f x / p x)) ∂ν := by
    unfold conditionalEntropy; dsimp only
    apply lintegral_congr_ae
    filter_upwards [hce] with x hx
    rw [← hx]
  set F : (Fin n → A) → ℝ≥0∞ := fun x => ENNReal.ofReal (p x * klScalar (f x / p x)) with hF
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (hpm.mul (f7a_klS_meas.comp (hf.div hpm)))
  have hkey := F7aAux.key (μ := ν0) BV hBV hV i F hFm (fun _ => 1) measurable_const (fun _ _ => rfl)
    (F7aAux.lintK_meas hV i F hFm)
  simp only [mul_one] at hkey
  set E : (Fin n → A) → ℝ := fun x => ent (conditionalLaw ν0 V x i) (fun t => f (Function.update x i t))
    with hE
  set L := |Real.log δ| + |Real.log M|
  have hfacts : ∀ x, ∫⁻ z, F z ∂(F7aAux.Kr ν0 V x i) = ENNReal.ofReal (E x) ∧ 0 ≤ E x ∧
      E x ≤ 2 * M * L + M := by
    intro x
    haveI := hCL x
    have hfx : Measurable (fun t => f (Function.update x i t)) := hf.comp (measurable_update x)
    obtain ⟨h1, h2, hint, heq⟩ := f7a_ent_formula (conditionalLaw ν0 V x i) _ hfx δ M hδ (fun t => hfb _)
    have hpt := fun t => f7a_pt_bd hδ (hfb (Function.update x i t)).1 (hfb (Function.update x i t)).2 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · unfold F7aAux.Kr
      rw [lintegral_map hFm (measurable_update x)]
      simp only [hF, hpu]
      rw [hpx x, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => (hpt t).1), heq]
    · rw [hE]; simp only; rw [← heq]; exact integral_nonneg fun t => (hpt t).1
    · rw [hE]; simp only; rw [← heq]
      calc _ ≤ ∫ _t, (2 * M * L + M) ∂(conditionalLaw ν0 V x i) :=
            integral_mono hint (integrable_const _) fun t => (hpt t).2
        _ = 2 * M * L + M := by simp
  have hEm : Measurable E := by
    have e : E = fun x => (∫⁻ z, F z ∂(F7aAux.Kr ν0 V x i)).toReal := by
      funext x; rw [(hfacts x).1, ENNReal.toReal_ofReal (hfacts x).2.1]
    rw [e]; exact (F7aAux.lintK_meas hV i F hFm).ennreal_toReal
  have hEint : Integrable E ν := f7a_bdd_int ν E hEm (2 * M * L + M) fun x => by
    rw [abs_of_nonneg (hfacts x).2.1]; exact (hfacts x).2.2
  rw [hstep1, ← hkey, ofReal_integral_eq_lintegral_ofReal hEint (ae_of_all _ fun x => (hfacts x).2.1)]
  exact lintegral_congr fun x => (hfacts x).1

end TFIMPhaseDiagram.Classical.A13

end
end

section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical

lemma f7b_klc : Continuous klScalar := by
  unfold klScalar
  exact (Real.continuous_mul_log.sub continuous_id).add continuous_const

lemma f7b_kl_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ klScalar x := by
  have : klScalar x = InformationTheory.klFun x := by
    unfold klScalar InformationTheory.klFun; ring
  rw [this]; exact InformationTheory.klFun_nonneg hx

lemma f7b_kl_le (x : ℝ) (hx : 0 ≤ x) : klScalar x ≤ (x - 1) ^ 2 := by
  unfold klScalar
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · have := Real.log_le_sub_one_of_pos h
    nlinarith

lemma f7b_P_eq (c u : ℝ) (hc : 0 < c) :
    c * klScalar (u / c) = u * Real.log (u / c) - u + c := by
  unfold klScalar
  have e : c * (u / c) = u := by field_simp
  calc c * (u / c * Real.log (u / c) - u / c + 1)
      = (c * (u / c)) * Real.log (u / c) - c * (u / c) + c := by ring
    _ = _ := by rw [e]

lemma f7b_P_nonneg (c u : ℝ) (hc : 0 < c) (hu : 0 ≤ u) : 0 ≤ c * klScalar (u / c) :=
  mul_nonneg hc.le (f7b_kl_nonneg _ (div_nonneg hu hc.le))

lemma f7b_P_le (c u : ℝ) (hc : 0 < c) (hu : 0 ≤ u) : c * klScalar (u / c) ≤ (u - c) ^ 2 / c := by
  have h := f7b_kl_le (u / c) (div_nonneg hu hc.le)
  have e : (u / c - 1) ^ 2 = (u - c) ^ 2 / c ^ 2 := by field_simp
  rw [e] at h
  calc c * klScalar (u / c) ≤ c * ((u - c) ^ 2 / c ^ 2) := mul_le_mul_of_nonneg_left h hc.le
    _ = (u - c) ^ 2 / c := by field_simp

lemma f7b_logsum (a1 a2 b1 b2 : ℝ) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    (a1 + a2) * Real.log ((a1 + a2) / (b1 + b2)) ≤
      a1 * Real.log (a1 / b1) + a2 * Real.log (a2 / b2) := by
  set B := b1 + b2 with hB
  have hBp : 0 < B := by positivity
  have hc := Real.convexOn_mul_log.2 (Set.mem_Ici.2 (div_nonneg ha1 hb1.le))
    (Set.mem_Ici.2 (div_nonneg ha2 hb2.le)) (div_nonneg hb1.le hBp.le) (div_nonneg hb2.le hBp.le)
    (by rw [← add_div, ← hB]; exact div_self hBp.ne')
  simp only [smul_eq_mul] at hc
  have e1 : b1 / B * (a1 / b1) + b2 / B * (a2 / b2) = (a1 + a2) / B := by field_simp
  rw [e1] at hc
  have e2 : b1 / B * (a1 / b1 * Real.log (a1 / b1)) + b2 / B * (a2 / b2 * Real.log (a2 / b2)) =
      (a1 * Real.log (a1 / b1) + a2 * Real.log (a2 / b2)) / B := by field_simp
  rw [e2, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hBp] at hc
  exact hc

lemma f7b_shift (a b δ : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hδ : 0 < δ) :
    (b + δ) * klScalar ((a + δ) / (b + δ)) ≤ b * klScalar (a / b) := by
  rw [f7b_P_eq _ _ (by linarith), f7b_P_eq _ _ hb]
  have h := f7b_logsum a δ b δ ha hδ.le hb hδ
  rw [div_self hδ.ne', Real.log_one, mul_zero, add_zero] at h
  linarith

lemma f7b_trunc (m f k : ℝ) (hm : 0 < m) (hf : 0 ≤ f) (hk : 0 < k) :
    min m k * klScalar (min f k / min m k) ≤ m * klScalar (f / m) := by
  rcases le_total m k with hmk | hmk
  · rw [min_eq_left hmk]
    rcases le_total f k with hfk | hfk
    · rw [min_eq_left hfk]
    · rw [min_eq_right hfk, f7b_P_eq _ _ hm, f7b_P_eq _ _ hm]
      
      have h1 := f7b_P_nonneg k f hk hf
      rw [f7b_P_eq _ _ hk] at h1
      have h2 : 0 ≤ Real.log (k / m) := Real.log_nonneg ((one_le_div hm).2 hmk)
      have e : f * Real.log (f / m) = f * Real.log (f / k) + f * Real.log (k / m) := by
        rcases hf.eq_or_lt with h | h
        · subst h; simp
        · rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      have e' : k * Real.log (k / m) = k * Real.log (k / m) := rfl
      nlinarith [mul_le_mul_of_nonneg_right hfk h2]
  · rw [min_eq_right hmk]
    rcases le_total f k with hfk | hfk
    · rw [min_eq_left hfk, f7b_P_eq _ _ hk, f7b_P_eq _ _ hm]
      
      have h1 := f7b_P_nonneg m k hm hk.le
      rw [f7b_P_eq _ _ hm] at h1
      have h2 : Real.log (k / m) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hm).2 hmk)
      have e : f * Real.log (f / m) = f * Real.log (f / k) + f * Real.log (k / m) := by
        rcases hf.eq_or_lt with h | h
        · subst h; simp
        · rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      nlinarith [mul_le_mul_of_nonpos_right hfk h2]
    · rw [min_eq_right hfk, div_self hk.ne']
      simp only [klScalar, Real.log_one, mul_zero]
      have := f7b_P_nonneg m f hm hf
      unfold klScalar at this
      linarith

lemma f7b_pt (m f k δ : ℝ) (hm : 0 < m) (hf : 0 ≤ f) (hk : 0 < k) (hδ : 0 < δ) :
    (min m k + δ) * klScalar ((min f k + δ) / (min m k + δ)) ≤ m * klScalar (f / m) :=
  (f7b_shift _ _ _ (le_min hf hk.le) (lt_min hm hk) hδ).trans (f7b_trunc m f k hm hf hk)

section Var
variable {Ω : Type*} (G : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (ν0 : Measure Ω) [IsProbabilityMeasure ν0]

lemma f7b_var (hG : G ≤ m0) (g : Ω → ℝ) (hg : Measurable g) (δ M : ℝ)
    (hδ : 0 < δ) (hgb : ∀ x, δ ≤ g x ∧ g x ≤ M) (c : Ω → ℝ) (hc : StronglyMeasurable[G] c)
    (δ' M' : ℝ) (hδ' : 0 < δ') (hcb : ∀ x, δ' ≤ c x ∧ c x ≤ M') :
    ∫⁻ x, ENNReal.ofReal (ν0[g | G] x * klScalar (g x / ν0[g | G] x)) ∂ν0 ≤
      ∫⁻ x, ENNReal.ofReal (c x * klScalar (g x / c x)) ∂ν0 := by
  set mg := ν0[g | G] with hmg
  have hgi : Integrable g ν0 := Integrable.of_bound hg.aestronglyMeasurable M
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hgb x).1, (hgb x).2])
  have hlo : ∀ᵐ x ∂ν0, δ ≤ mg x := by
    have h := condExp_mono (m := G) (integrable_const δ) hgi (Eventually.of_forall fun x => (hgb x).1)
    rw [condExp_const hG] at h
    exact h
  have hhi : ∀ᵐ x ∂ν0, mg x ≤ M := by
    have h := condExp_mono (m := G) hgi (integrable_const M) (Eventually.of_forall fun x => (hgb x).2)
    rw [condExp_const hG] at h
    exact h
  have hmgG : StronglyMeasurable[G] mg := stronglyMeasurable_condExp
  have hmgm : Measurable mg := hmgG.measurable.mono hG le_rfl
  have hcm : Measurable c := hc.measurable.mono hG le_rfl
  have hcpos : ∀ x, 0 < c x := fun x => lt_of_lt_of_le hδ' (hcb x).1
  have hgpos : ∀ x, 0 < g x := fun x => lt_of_lt_of_le hδ (hgb x).1
  
  set L : Ω → ℝ := fun x => Real.log (mg x / c x) with hL
  have hLG : StronglyMeasurable[G] L :=
    ((hmgG.measurable.div hc.measurable).log).stronglyMeasurable
  have hLm : Measurable L := hLG.measurable.mono hG le_rfl
  have hLb : ∀ᵐ x ∂ν0, |L x| ≤ M / δ' + M' / δ := by
    filter_upwards [hlo, hhi] with x h1 h2
    have hp : 0 < mg x / c x := div_pos (by linarith) (hcpos x)
    have hu : Real.log (mg x / c x) ≤ M / δ' := by
      have := Real.log_le_sub_one_of_pos hp
      have : mg x / c x ≤ M / δ' :=
        div_le_div₀ (by linarith) h2 hδ' (hcb x).1
      linarith
    have hl : -(M' / δ) ≤ Real.log (mg x / c x) := by
      have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
      rw [Real.log_inv] at h3
      have : (mg x / c x)⁻¹ ≤ M' / δ := by
        rw [inv_div]; exact div_le_div₀ (by linarith [(hcb x).1, (hcb x).2]) (hcb x).2 hδ h1
      linarith
    have hM1 : 0 ≤ M / δ' := div_nonneg (by linarith [(hgb x).1, (hgb x).2]) hδ'.le
    have hM2 : 0 ≤ M' / δ := div_nonneg (by linarith [(hcb x).1, (hcb x).2]) hδ.le
    rw [abs_le]; constructor <;> linarith
  have hLi : Integrable (L * g) ν0 := by
    refine Integrable.of_bound (hLm.mul hg).aestronglyMeasurable ((M / δ' + M' / δ) * M) ?_
    filter_upwards [hLb] with x hx
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hx (by rw [abs_of_pos (hgpos x)]; exact (hgb x).2) (abs_nonneg _)
      (le_trans (abs_nonneg _) hx)
  have hLmg : Integrable (L * mg) ν0 := by
    refine Integrable.of_bound (hLm.mul hmgm).aestronglyMeasurable ((M / δ' + M' / δ) * M) ?_
    filter_upwards [hLb, hlo, hhi] with x hx h1 h2
    simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul hx (by rw [abs_of_pos (by linarith)]; exact h2) (abs_nonneg _)
      (le_trans (abs_nonneg _) hx)
  have hkey : ∫ x, (L * g) x ∂ν0 = ∫ x, (L * mg) x ∂ν0 := by
    rw [← integral_condExp hG]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hLG hLi hgi)
  
  have hmgi : Integrable mg ν0 := integrable_condExp
  have hci : Integrable c ν0 := Integrable.of_bound hcm.aestronglyMeasurable M'
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hcb x).1, (hcb x).2])
  have hI1 : Integrable (fun x => mg x * klScalar (g x / mg x)) ν0 := by
    refine Integrable.of_bound (hmgm.mul (f7b_klc.measurable.comp (hg.div hmgm))).aestronglyMeasurable
      ((M + M) ^ 2 / δ) ?_
    filter_upwards [hlo, hhi] with x h1 h2
    have hp : 0 < mg x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (f7b_P_nonneg _ _ hp (hgpos x).le)]
    refine (f7b_P_le _ _ hp (hgpos x).le).trans ?_
    have : (g x - mg x) ^ 2 ≤ (M + M) ^ 2 := by
      have := hgb x; nlinarith
    calc (g x - mg x) ^ 2 / mg x ≤ (M + M) ^ 2 / mg x := div_le_div_of_nonneg_right this hp.le
      _ ≤ (M + M) ^ 2 / δ := div_le_div_of_nonneg_left (by positivity) hδ h1
  have hI2 : Integrable (fun x => c x * klScalar (g x / c x)) ν0 := by
    refine Integrable.of_bound (hcm.mul (f7b_klc.measurable.comp (hg.div hcm))).aestronglyMeasurable
      ((M + M') ^ 2 / δ') (Eventually.of_forall fun x => ?_)
    have hp := hcpos x
    rw [Real.norm_eq_abs, abs_of_nonneg (f7b_P_nonneg _ _ hp (hgpos x).le)]
    refine (f7b_P_le _ _ hp (hgpos x).le).trans ?_
    have : (g x - c x) ^ 2 ≤ (M + M') ^ 2 := by
      have := hgb x; have := hcb x; nlinarith
    calc (g x - c x) ^ 2 / c x ≤ (M + M') ^ 2 / c x := div_le_div_of_nonneg_right this hp.le
      _ ≤ (M + M') ^ 2 / δ' := div_le_div_of_nonneg_left (by positivity) hδ' (hcb x).1
  
  have hid : (fun x => c x * klScalar (g x / c x)) =ᵐ[ν0]
      fun x => mg x * klScalar (g x / mg x) + ((L * g) x - mg x + c x) := by
    filter_upwards [hlo] with x h1
    have hp : 0 < mg x := by linarith
    simp only [Pi.mul_apply, hL]
    rw [f7b_P_eq _ _ (hcpos x), f7b_P_eq _ _ hp,
      Real.log_div (hgpos x).ne' (hcpos x).ne', Real.log_div (hgpos x).ne' hp.ne',
      Real.log_div hp.ne' (hcpos x).ne']
    ring
  have hD : 0 ≤ ∫ x, ((L * g) x - mg x + c x) ∂ν0 := by
    have hDi : Integrable (fun x => (L * g) x - mg x + c x) ν0 := (hLi.sub hmgi).add hci
    have e1 : ∫ x, ((L * g) x - mg x + c x) ∂ν0 =
        (∫ x, (L * g) x ∂ν0 - ∫ x, mg x ∂ν0) + ∫ x, c x ∂ν0 := by
      rw [integral_add (f := fun x => (L * g) x - mg x) (hLi.sub hmgi) hci, integral_sub hLi hmgi]
    have e2 : ∫ x, ((L * mg) x - mg x + c x) ∂ν0 =
        (∫ x, (L * mg) x ∂ν0 - ∫ x, mg x ∂ν0) + ∫ x, c x ∂ν0 := by
      rw [integral_add (f := fun x => (L * mg) x - mg x) (hLmg.sub hmgi) hci, integral_sub hLmg hmgi]
    rw [e1, hkey, ← e2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hlo] with x h1
    have hp : 0 < mg x := by linarith
    have := f7b_P_nonneg (c x) (mg x) (hcpos x) hp.le
    rw [f7b_P_eq _ _ (hcpos x)] at this
    simp only [Pi.mul_apply, hL, Pi.zero_apply]
    linarith
  have hnn1 : 0 ≤ᵐ[ν0] fun x => mg x * klScalar (g x / mg x) := by
    filter_upwards [hlo] with x h1
    exact f7b_P_nonneg _ _ (by linarith) (hgpos x).le
  have hnn2 : 0 ≤ᵐ[ν0] fun x => c x * klScalar (g x / c x) :=
    Eventually.of_forall fun x => f7b_P_nonneg _ _ (hcpos x) (hgpos x).le
  rw [← ofReal_integral_eq_lintegral_ofReal hI1 hnn1, ← ofReal_integral_eq_lintegral_ofReal hI2 hnn2]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_congr_ae hid, integral_add (g := fun x => (L * g) x - mg x + c x) hI1 ((hLi.sub hmgi).add hci)]
  linarith

end Var

section Cond
variable {n : ℕ} {A : Type} [MeasurableSpace A] (ν0 : Measure (Fin n → A)) [IsProbabilityMeasure ν0]

lemma f7b_le_pi (i : Fin n) : outsideSigma (A := A) i ≤ MeasurableSpace.pi :=
  iSup_le (fun j => (measurable_pi_apply j.val).comap_le)

lemma f7b_condEnt_le (i : Fin n) (f : (Fin n → A) → ℝ) (hf : Measurable f) (hfi : Integrable f ν0)
    (hf0 : ∀ x, 0 ≤ f x) (k δ : ℝ) (hk : 0 < k) (hδ : 0 < δ) :
    conditionalEntropy ν0 (fun x => min (f x) k + δ) i ≤ conditionalEntropy ν0 f i := by
  have hG := f7b_le_pi (A := A) i
  set m := ν0[f | outsideSigma i] with hm
  have hmG : StronglyMeasurable[outsideSigma i] m := stronglyMeasurable_condExp
  set c : (Fin n → A) → ℝ := fun x => max (min (m x) k) 0 + δ with hc
  have hcG : StronglyMeasurable[outsideSigma i] c :=
    (((hmG.measurable.min measurable_const).max measurable_const).add_const δ).stronglyMeasurable
  have hgm : Measurable (fun x => min (f x) k + δ) := (hf.min measurable_const).add_const δ
  have hstep1 := f7b_var (outsideSigma i) ν0 hG (fun x => min (f x) k + δ) hgm δ (k + δ) hδ
    (fun x => ⟨by linarith [le_min (hf0 x) hk.le], by linarith [min_le_right (f x) k]⟩) c hcG
    δ (k + δ) hδ
    (fun x => ⟨by linarith [le_max_right (min (m x) k) 0],
      by linarith [max_le (min_le_right (m x) k) hk.le]⟩)
  change ∫⁻ x, ENNReal.ofReal (ν0[(fun x => min (f x) k + δ) | outsideSigma i] x *
      klScalar ((min (f x) k + δ) / ν0[(fun x => min (f x) k + δ) | outsideSigma i] x)) ∂ν0 ≤
    ∫⁻ x, ENNReal.ofReal (m x * klScalar (f x / m x)) ∂ν0
  refine hstep1.trans (lintegral_mono_ae ?_)
  
  have hm0 : ∀ᵐ x ∂ν0, 0 ≤ m x := condExp_nonneg (Eventually.of_forall hf0)
  have hz : ∀ᵐ x ∂ν0, m x ≤ 0 → f x = 0 := by
    set S := {x | m x ≤ 0} with hS
    have hSG : MeasurableSet[outsideSigma i] S := measurableSet_le hmG.measurable measurable_const
    have hSm : MeasurableSet S := hG S hSG
    have h1 : ∫ x in S, m x ∂ν0 = ∫ x in S, f x ∂ν0 := setIntegral_condExp hG hfi hSG
    have h2 : ∫ x in S, m x ∂ν0 ≤ 0 := setIntegral_nonpos hSm (fun x hx => hx)
    have h3 : 0 ≤ ∫ x in S, f x ∂ν0 := setIntegral_nonneg hSm (fun x _ => hf0 x)
    have h4 : ∫ x in S, f x ∂ν0 = 0 := by linarith
    have h5 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf0) hfi.integrableOn).1 h4
    rw [EventuallyEq, ae_restrict_iff' hSm] at h5
    filter_upwards [h5] with x hx hxS
    exact hx hxS
  filter_upwards [hm0, hz] with x h0 hzx
  apply ENNReal.ofReal_le_ofReal
  have hcx : c x = min (m x) k + δ := by
    simp only [hc]; rw [max_eq_left (le_min h0 hk.le)]
  rw [hcx]
  rcases h0.eq_or_lt with he | hpos
  · have hfx : f x = 0 := hzx he.symm.le
    rw [← he, hfx, min_eq_left hk.le, zero_add, div_self hδ.ne']
    simp [klScalar]
  · exact f7b_pt (m x) (f x) k δ hpos (hf0 x) hk hδ

end Cond

section Fatou
variable {α : Type} [MeasurableSpace α] (ν0 : Measure α) [IsProbabilityMeasure ν0]

def f7b_ap (f : α → ℝ) (j : ℕ) (x : α) : ℝ := min (f x) ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1)

omit [MeasurableSpace α] in
lemma f7b_ap_tendsto (f : α → ℝ) (x : α) :
    Tendsto (fun j => f7b_ap f j x) atTop (𝓝 (f x)) := by
  have h1 : Tendsto (fun j : ℕ => min (f x) ((j : ℝ) + 1)) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (f x)
    filter_upwards [eventually_ge_atTop N] with j hj
    have : f x ≤ (j : ℝ) + 1 := by
      have : (N : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    exact (min_eq_left this).symm
  have := h1.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [f7b_ap] using this

lemma f7b_entropy_le (f : α → ℝ) (hf : Measurable f) (hfi : Integrable f ν0) (hf0 : ∀ x, 0 ≤ f x)
    (R : ℝ≥0∞) (h : ∀ j : ℕ, entropy ν0 (f7b_ap f j) ≤ R) : entropy ν0 f ≤ R := by
  unfold entropy
  simp only
  set E := ∫ x, f x ∂ν0 with hE
  rcases (integral_nonneg hf0 : 0 ≤ E).eq_or_lt with h0 | hEpos
  · have h0' : E = 0 := by rw [hE]; exact h0.symm
    rw [h0']; simp
  have hapm : ∀ j, Measurable (f7b_ap f j) := fun j =>
    (hf.min measurable_const).add_const _
  have hEj : Tendsto (fun j => ∫ x, f7b_ap f j x ∂ν0) atTop (𝓝 E) := by
    refine tendsto_integral_of_dominated_convergence (fun x => f x + 1)
      (fun j => (hapm j).aestronglyMeasurable) (hfi.add (integrable_const 1)) (fun j => ?_)
      (Eventually.of_forall fun x => f7b_ap_tendsto f x)
    refine Eventually.of_forall fun x => ?_
    have h1 : 0 ≤ min (f x) ((j : ℝ) + 1) := le_min (hf0 x) (by positivity)
    have h2 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h3 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [f7b_ap]; linarith)]
    simp only [f7b_ap]; linarith [min_le_left (f x) ((j : ℝ) + 1)]
  have hpt : ∀ x, Tendsto (fun j => ENNReal.ofReal ((∫ y, f7b_ap f j y ∂ν0) *
      klScalar (f7b_ap f j x / ∫ y, f7b_ap f j y ∂ν0))) atTop
      (𝓝 (ENNReal.ofReal (E * klScalar (f x / E)))) := by
    intro x
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact hEj.mul ((f7b_klc.tendsto _).comp ((f7b_ap_tendsto f x).div hEj hEpos.ne'))
  calc ∫⁻ x, ENNReal.ofReal (E * klScalar (f x / E)) ∂ν0
      = ∫⁻ x, liminf (fun j => ENNReal.ofReal ((∫ y, f7b_ap f j y ∂ν0) *
          klScalar (f7b_ap f j x / ∫ y, f7b_ap f j y ∂ν0))) atTop ∂ν0 :=
        lintegral_congr fun x => ((hpt x).liminf_eq).symm
    _ ≤ liminf (fun j => ∫⁻ x, ENNReal.ofReal ((∫ y, f7b_ap f j y ∂ν0) *
          klScalar (f7b_ap f j x / ∫ y, f7b_ap f j y ∂ν0)) ∂ν0) atTop :=
        lintegral_liminf_le fun j => ENNReal.measurable_ofReal.comp
          (measurable_const.mul (f7b_klc.measurable.comp ((hapm j).div_const _)))
    _ ≤ R := liminf_le_of_frequently_le' (Frequently.of_forall fun j => h j)

end Fatou

theorem ate_of_bdd' {n : ℕ} {A : Type} [MeasurableSpace A] (ν0 : Measure (Fin n → A)) [IsProbabilityMeasure ν0]
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ f : (Fin n → A) → ℝ, Measurable f → ∀ δ M : ℝ, 0 < δ → (∀ x, δ ≤ f x ∧ f x ≤ M) →
      entropy ν0 f ≤ ENNReal.ofReal C * ∑ i, conditionalEntropy ν0 f i) :
    ATE ν0 C := by
  intro f hf hfi hf0
  refine f7b_entropy_le ν0 f hf hfi hf0 _ (fun j => ?_)
  have hk : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hδ : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  refine (h (f7b_ap f j) ((hf.min measurable_const).add_const _) (1 / ((j : ℝ) + 1))
    (((j : ℝ) + 1) + 1 / ((j : ℝ) + 1)) hδ (fun x => ⟨?_, ?_⟩)).trans ?_
  · simp only [f7b_ap]; linarith [le_min (hf0 x) hk.le]
  · simp only [f7b_ap]; linarith [min_le_right (f x) ((j : ℝ) + 1)]
  · gcongr with i
    exact f7b_condEnt_le ν0 i f hf hfi hf0 _ _ hk hδ

end TFIMPhaseDiagram.Classical.A13

end
end

section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
noncomputable section

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical

lemma f8_dot_eq {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) : dot x y = ⟪x, y⟫ := by
  simp [dot, PiLp.inner_apply, mul_comm]

lemma f8_abs_dot_le {N : ℕ} (x y : Sphere N) : |dot x.val y.val| ≤ 1 := by
  rw [f8_dot_eq]
  have := abs_real_inner_le_norm x.val y.val
  rw [x.2, y.2] at this; simpa using this

lemma f8_abs_coord_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have h : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this

lemma f8_tilt_prob {A : Type} [MeasurableSpace A] (m : Measure A) [IsProbabilityMeasure m]
    (V : A → ℝ) (BV : ℝ) (hB : ∀ x, |V x| ≤ BV) : IsProbabilityMeasure (tilt m V) := by
  constructor
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
  apply ENNReal.inv_mul_cancel
  · apply ne_of_gt
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-BV)) := by simp [Real.exp_pos]
      _ = ∫⁻ _x, ENNReal.ofReal (Real.exp (-BV)) ∂m := by simp
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (V x)) ∂m :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hB x)).1)
  · apply ne_of_lt
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (V x)) ∂m ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp BV) ∂m :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hB x)).2)
      _ < ∞ := by simp

theorem lam_nonneg' {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ realOpNorm J := by
  unfold realOpNorm
  apply Real.sSup_nonneg
  rintro r ⟨x, -, rfl⟩
  exact abs_nonneg _

theorem rho_nonneg' {n N : ℕ} (μ : Fin n → Measure (Sphere N)) [_hμ : ∀ i, IsProbabilityMeasure (μ i)]
    (_hN : 0 < N) (ρ : ℝ) (hρ : CovBd μ ρ) (hn : 0 < n) : 0 ≤ ρ := by
  refine le_trans ?_ (hρ ⟨0, hn⟩ 0)
  unfold sphereCovNorm
  apply Real.sSup_nonneg
  rintro r ⟨u, -, rfl⟩
  exact integral_nonneg fun x => sq_nonneg _

theorem constr' {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, J = B.transpose * B ∧ OpBd B (realOpNorm J) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hJ.nonneg
  have hJB : J = B.transpose * B := by rw [hB]; rfl
  refine ⟨B, hJB, fun v => ?_⟩
  
  have hq : ∀ v : Fin n → ℝ, ∑ a, (∑ i, B a i * v i) ^ 2 = ∑ i, ∑ j, J i j * v i * v j := by
    intro v
    rw [hJB]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  
  have hbdd : BddAbove {r | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 ∧
      r = |∑ i, ∑ j, J i j * x i * x j|} := by
    refine ⟨∑ i, ∑ j, |J i j|, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    have hi := f8_abs_coord_le x i; have hj := f8_abs_coord_le x j
    rw [hx] at hi hj
    rw [abs_mul, abs_mul]
    calc |J i j| * |x i| * |x j| ≤ |J i j| * 1 * 1 := by gcongr
      _ = |J i j| := by ring
  set s := ∑ i, v i ^ 2 with hs
  rw [hq v]
  by_cases hs0 : s = 0
  · have hv : ∀ i, v i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hs0.symm.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    simp [hv, hs0]
  have hspos : 0 < s := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (v i)) (Ne.symm hs0)
  set c := Real.sqrt s with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 hspos
  have hcc : c ^ 2 = s := Real.sq_sqrt hspos.le
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => v i / c) with hx
  have hxn : ‖x‖ = 1 := by
    have h2 : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [hx, div_pow, ← Finset.sum_div, hcc]
      exact div_self hs0
    nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1), sq_nonneg (‖x‖ + 1)]
  have hmem : |∑ i, ∑ j, J i j * x i * x j| ≤ realOpNorm J := le_csSup hbdd ⟨x, hxn, rfl⟩
  have hqx : ∑ i, ∑ j, J i j * x i * x j = (∑ i, ∑ j, J i j * v i * v j) / s := by
    simp only [hx, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
    rw [hcc]; ring
  have := le_trans (le_abs_self _) hmem
  rw [hqx, div_le_iff₀ hspos] at this
  linarith

theorem Vint_eq' {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Sphere N) :
    Vint B x = ‖yv B x‖ ^ 2 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold Vint sphereInteraction yv dot
  simp only
  rw [← finProdFinEquiv.sum_comp (fun k : Fin (n * N) => (∑ i, B (finProdFinEquiv.symm k).1 i *
    (x i).val (finProdFinEquiv.symm k).2) ^ 2)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [mul_comm, one_div, ← div_eq_mul_inv]
  congr 1
  symm
  simp only [sq, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]; enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

theorem Vint_meas' {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Measurable (Vint B (N := N)) := by
  unfold Vint sphereInteraction dot
  fun_prop

theorem Vint_bdd' {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ BV : ℝ, ∀ x : Fin n → Sphere N, |Vint B x| ≤ BV := by
  refine ⟨(1 / 2) * ∑ i, ∑ j, |(B.transpose * B) i j|, fun x => ?_⟩
  unfold Vint sphereInteraction
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  gcongr
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  calc |(B.transpose * B) i j| * |dot (x i).val (x j).val| ≤ |(B.transpose * B) i j| * 1 := by
        gcongr; exact f8_abs_dot_le _ _
    _ = _ := mul_one _

theorem nu_prob' {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] : IsProbabilityMeasure (nu B μ) := by
  obtain ⟨BV, hBV⟩ := Vint_bdd' B (N := N)
  exact f8_tilt_prob _ _ BV hBV

theorem cond_prob' {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] (x : Fin n → Sphere N) (i : Fin n) :
    IsProbabilityMeasure (conditionalLaw μ (Vint B) x i) := by
  obtain ⟨BV, hBV⟩ := Vint_bdd' B (N := N)
  exact f8_tilt_prob _ _ BV (fun y => hBV _)

end TFIMPhaseDiagram.Classical.A13

end
end

section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace
noncomputable section

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical

section F4Tilt
variable {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

lemma f4_int (g : A → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

lemma f4_exp_int (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    Integrable (fun x => Real.exp (U x)) ν := by
  refine Integrable.of_bound (Real.measurable_exp.comp hU).aestronglyMeasurable (Real.exp B)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB x))

lemma f4_exp_int_pos (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    0 < ∫ x, Real.exp (U x) ∂ν := by
  have h := integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos (U x)).le)
    (f4_exp_int ν U hU B hB)
  rw [h]
  have : Function.support (fun x => Real.exp (U x)) = Set.univ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [this]; simp

lemma f4_tilt_lintegral (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂ν = ENNReal.ofReal (∫ x, Real.exp (U x) ∂ν) :=
  (ofReal_integral_eq_lintegral_ofReal (f4_exp_int ν U hU B hB)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm

lemma f4_tilt_prob (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    IsProbabilityMeasure (tilt ν U) := by
  constructor
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    f4_tilt_lintegral ν U hU B hB, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using f4_exp_int_pos ν U hU B hB) ENNReal.ofReal_ne_top

lemma f4_tilt_integral (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B)
    (f : A → ℝ) :
    ∫ x, f x ∂(tilt ν U) = (∫ x, f x * Real.exp (U x) ∂ν) / ∫ x, Real.exp (U x) ∂ν := by
  unfold tilt
  rw [integral_smul_measure, f4_tilt_lintegral ν U hU B hB,
    integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (f4_exp_int_pos ν U hU B hB).le]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [div_eq_inv_mul]
  congr 1
  apply integral_congr_ae; filter_upwards with x; ring

lemma f4_dv (f : A → ℝ) (hf : Measurable f) (δ M : ℝ) (hδ : 0 < δ) (hfb : ∀ x, δ ≤ f x ∧ f x ≤ M)
    (h : A → ℝ) (hh : Measurable h) (C : ℝ) (hC : ∀ x, |h x| ≤ C) :
    ∫ x, f x * h x ∂ν - (∫ x, f x ∂ν) * Real.log (∫ x, Real.exp (h x) ∂ν) ≤ ent ν f := by
  set F := ∫ x, f x ∂ν with hFd
  set Z := ∫ x, Real.exp (h x) ∂ν with hZd
  have hfpos : ∀ x, 0 < f x := fun x => lt_of_lt_of_le hδ (hfb x).1
  have hfabs : ∀ x, |f x| ≤ M := fun x => by
    rw [abs_of_pos (hfpos x)]; exact (hfb x).2
  have hfi : Integrable f ν := f4_int ν f hf M hfabs
  have hF : δ ≤ F := by
    have : ∫ x, δ ∂ν ≤ F := integral_mono (integrable_const _) hfi (fun x => (hfb x).1)
    simpa using this
  have hFpos : 0 < F := lt_of_lt_of_le hδ hF
  have hZ : 0 < Z := f4_exp_int_pos ν h hh C hC
  have hei : Integrable (fun x => Real.exp (h x)) ν := f4_exp_int ν h hh C hC
  obtain ⟨a0⟩ := nonempty_of_isProbabilityMeasure ν
  have hM0 : 0 ≤ M := le_trans hδ.le ((hfb a0).1.trans (hfb a0).2)
  
  have key : ∀ x, f x * h x - f x * Real.log (f x) ≤
      f x * Real.log Z - f x * Real.log F - f x + (F / Z) * Real.exp (h x) := by
    intro x
    have hu : 0 < f x / F := div_pos (hfpos x) hFpos
    have hfx0 := (hfpos x).ne'
    have hF0 := hFpos.ne'
    have hZ0 := hZ.ne'
    have h1 := Real.add_one_le_exp (h x - Real.log Z - Real.log (f x / F))
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hZ, Real.exp_log hu] at h1
    rw [Real.log_div (hfpos x).ne' hFpos.ne'] at h1
    have h2 : f x / F * (h x - Real.log Z - (Real.log (f x) - Real.log F) + 1) ≤ Real.exp (h x) / Z := by
      have := mul_le_mul_of_nonneg_left h1 hu.le
      calc _ ≤ f x / F * (Real.exp (h x) / Z / (f x / F)) := this
        _ = Real.exp (h x) / Z := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h2 hFpos.le
    have e1 : F * (f x / F * (h x - Real.log Z - (Real.log (f x) - Real.log F) + 1)) =
        f x * (h x - Real.log Z - (Real.log (f x) - Real.log F) + 1) := by field_simp
    rw [e1] at h3
    have e2 : F * (Real.exp (h x) / Z) = F / Z * Real.exp (h x) := by ring
    rw [e2] at h3
    nlinarith
  
  have hfh : Integrable (fun x => f x * h x) ν :=
    f4_int ν _ (hf.mul hh) (M * C) (fun x => by
      rw [abs_mul]; exact mul_le_mul (hfabs x) (hC x) (abs_nonneg _) hM0)
  have hlogb : ∀ x, |Real.log (f x)| ≤ |Real.log δ| + |Real.log M| := by
    intro x
    have a1 : Real.log δ ≤ Real.log (f x) := Real.log_le_log hδ (hfb x).1
    have a2 : Real.log (f x) ≤ Real.log M := Real.log_le_log (hfpos x) (hfb x).2
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log δ), abs_nonneg (Real.log M)]
    · linarith [le_abs_self (Real.log M), abs_nonneg (Real.log δ)]
  have hfl : Integrable (fun x => f x * Real.log (f x)) ν :=
    f4_int ν _ (hf.mul (Real.measurable_log.comp hf)) (M * (|Real.log δ| + |Real.log M|)) (fun x => by
      rw [abs_mul]; exact mul_le_mul (hfabs x) (hlogb x) (abs_nonneg _) hM0)
  have hA : Integrable (fun x => f x * Real.log Z - f x * Real.log F) ν :=
    (hfi.mul_const (Real.log Z)).sub (hfi.mul_const (Real.log F))
  have hA2 : Integrable (fun x => f x * Real.log Z - f x * Real.log F - f x) ν := hA.sub hfi
  have hE2 : Integrable (fun x => F / Z * Real.exp (h x)) ν := hei.const_mul (F / Z)
  have hR : Integrable (fun x => f x * Real.log Z - f x * Real.log F - f x + F / Z * Real.exp (h x)) ν :=
    hA2.add hE2
  have hL : Integrable (fun x => f x * h x - f x * Real.log (f x)) ν := hfh.sub hfl
  have hmono := integral_mono hL hR key
  have eL : ∫ x, (f x * h x - f x * Real.log (f x)) ∂ν =
      ∫ x, f x * h x ∂ν - ∫ x, f x * Real.log (f x) ∂ν := integral_sub hfh hfl
  have eR : ∫ x, (f x * Real.log Z - f x * Real.log F - f x + F / Z * Real.exp (h x)) ∂ν =
      F * Real.log Z - F * Real.log F - F + F / Z * Z := by
    rw [integral_add hA2 hE2, integral_sub hA hfi,
      integral_sub (hfi.mul_const _) (hfi.mul_const _), integral_mul_const, integral_mul_const,
      integral_const_mul]
  rw [eL, eR] at hmono
  have hZZ : F / Z * Z = F := by field_simp
  rw [hZZ] at hmono
  unfold ent
  rw [← hFd]
  linarith

end F4Tilt

lemma f4_taylor (φ φ' φ'' : ℝ → ℝ) (h1 : ∀ s, HasDerivAt φ (φ' s) s)
    (h2 : ∀ s, HasDerivAt φ' (φ'' s) s) (κ : ℝ) (hk : ∀ s, κ ≤ φ'' s) (s : ℝ) :
    φ 0 + s * φ' 0 + κ * s ^ 2 / 2 ≤ φ s := by
  
  have hψd : ∀ t, HasDerivAt (fun t => φ' t - κ * t) (φ'' t - κ) t := by
    intro t; exact ((h2 t).sub ((hasDerivAt_id t).const_mul κ)).congr_deriv (by simp)
  have hmon : Monotone (fun t => φ' t - κ * t) :=
    monotone_of_deriv_nonneg (fun t => (hψd t).differentiableAt)
      (fun t => by rw [(hψd t).deriv]; linarith [hk t])
  set χ : ℝ → ℝ := fun t => φ t - κ * t ^ 2 / 2 - φ 0 - t * φ' 0 with hχ
  have hχd : ∀ t, HasDerivAt χ (φ' t - κ * t - φ' 0) t := by
    intro t
    have := (((h1 t).sub ((hasDerivAt_pow 2 t).const_mul κ |>.div_const 2)).sub_const (φ 0)).sub
      ((hasDerivAt_id t).mul_const (φ' 0))
    exact this.congr_deriv (by norm_num; ring)
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχd t).continuousAt
  have hχ0 : χ 0 = 0 := by simp [hχ]
  suffices 0 ≤ χ s by simp only [hχ] at this; linarith
  rcases le_total 0 s with hs | hs
  · have hm : MonotoneOn χ (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hχc.continuousOn
        (fun t _ => (hχd t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Ici] at ht
      rw [(hχd t).deriv]
      have := hmon (le_of_lt (Set.mem_Ioi.1 ht))
      simp only at this; linarith
    have := hm ((Set.mem_Ici.2 le_rfl)) (Set.mem_Ici.2 hs) hs
    linarith
  · have hm : AntitoneOn χ (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hχc.continuousOn
        (fun t _ => (hχd t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Iic] at ht
      rw [(hχd t).deriv]
      have := hmon (le_of_lt (Set.mem_Iio.1 ht))
      simp only at this; linarith
    have := hm (Set.mem_Iic.2 hs) ((Set.mem_Iic.2 le_rfl)) hs
    linarith

lemma f4_quad (D E q : ℝ) (hq : 0 ≤ q) (h : ∀ s : ℝ, s * D ≤ E + q * s ^ 2 / 2) :
    D ^ 2 ≤ 2 * q * E := by
  rcases hq.eq_or_lt with hq0 | hqp
  · subst hq0
    have hE : 0 ≤ E := by have := h 0; simpa using this
    by_cases hD : D = 0
    · subst hD; simp
    · exfalso
      have := h ((E + 1) / D)
      rw [div_mul_cancel₀ _ hD] at this
      simp at this; linarith
  · have := h (D / q)
    set s := D / q with hs
    have hD : D = q * s := by rw [hs]; field_simp
    rw [hD] at this ⊢
    nlinarith

variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

lemma f4_yv_cont : Continuous (yv (N := N) B) := by
  unfold yv; fun_prop

lemma f4_yv_bd : ∃ R, ∀ x : Fin n → Sphere N, ‖yv B x‖ ≤ R := by
  refine ⟨Real.sqrt (∑ k : Fin (n * N), (∑ i, |B (finProdFinEquiv.symm k).1 i|) ^ 2), fun x => ?_⟩
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum; intro k _
  rw [Real.norm_eq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  change |∑ i, B (finProdFinEquiv.symm k).1 i * (x i).val (finProdFinEquiv.symm k).2| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have : |(x i).val (finProdFinEquiv.symm k).2| ≤ 1 := by
    have h := PiLp.norm_apply_le (x i).val (finProdFinEquiv.symm k).2
    rw [Real.norm_eq_abs, (x i).prop] at h; exact h
  nlinarith [abs_nonneg (B (finProdFinEquiv.symm k).1 i)]

lemma f4_inner_meas (w : Ez n N) : Measurable (fun x : Fin n → Sphere N => ⟪w, yv B x⟫) :=
  (continuous_const.inner (f4_yv_cont B)).measurable

lemma f4_inner_bd (w : Ez n N) : ∃ C, ∀ x : Fin n → Sphere N, |⟪w, yv B x⟫| ≤ C := by
  obtain ⟨R, hR⟩ := f4_yv_bd B (N := N)
  exact ⟨‖w‖ * R, fun x => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hR x) (norm_nonneg _))⟩

include hμ in
lemma f4_nuz_prob (z : Ez n N) : IsProbabilityMeasure (nuz B μ z) := by
  obtain ⟨C, hC⟩ := f4_inner_bd B z
  exact f4_tilt_prob _ _ (f4_inner_meas B z) C hC

include hμ in
lemma f4_Z (z v : Ez n N) (s : ℝ) :
    ∫ x, Real.exp (s * ⟪v, yv B x⟫) ∂(nuz B μ z) = Phi B μ (z + s • v) / Phi B μ z := by
  obtain ⟨C, hC⟩ := f4_inner_bd B z
  unfold nuz
  rw [f4_tilt_integral _ _ (f4_inner_meas B z) C hC]
  unfold Phi
  congr 1
  apply integral_congr_ae; filter_upwards with x
  rw [← Real.exp_add, inner_add_left, real_inner_smul_left]; ring_nf

omit hμ in
lemma f4_logPhi (w : Ez n N) :
    Real.log (Phi B μ w) = ‖w‖ ^ 2 / 2 - Wpot B μ w + Real.log (c0 B μ) := by
  unfold Wpot; ring

include hμ in

lemma f4_logZ (lam ρ : ℝ) (hlam : OpBd B lam) (hρ : CovBd μ ρ) (z v : Ez n N) (s : ℝ) :
    Real.log (∫ x, Real.exp (s * ⟪v, yv B x⟫) ∂(nuz B μ z)) ≤
      s * (∫ x, ⟪v, yv B x⟫ ∂(nuz B μ z)) + lam * ρ * ‖v‖ ^ 2 * s ^ 2 / 2 := by
  obtain ⟨hW1, hW2, hW3⟩ := W_calc' B μ
  rw [f4_Z B μ z v s, Real.log_div (Phi_pos' B μ _).ne' (Phi_pos' B μ _).ne', f4_logPhi, f4_logPhi]
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • v) v t := by
    intro t; simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Wpot B μ (z + t • v)) (fderiv ℝ (Wpot B μ) (z + t • v) v) t :=
    fun t => HasFDerivAt.comp_hasDerivAt (l := Wpot B μ) t (hW1 (z + t • v)).hasFDerivAt (hl t)
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ (Wpot B μ) (z + t • v) v)
      (fderiv ℝ (fderiv ℝ (Wpot B μ)) (z + t • v) v v) t := by
    intro t
    have h := HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ (Wpot B μ)) t (hW2 (z + t • v)).hasFDerivAt (hl t)
    have := h.clm_apply (hasDerivAt_const t v)
    simpa using this
  have hk : ∀ t : ℝ, ‖v‖ ^ 2 - lam * ρ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (Wpot B μ)) (z + t • v) v v := by
    intro t; rw [hW3]; linarith [varz_le' B μ lam ρ hlam hρ (z + t • v) v]
  have ht := f4_taylor _ _ _ h1 h2 _ hk s
  simp only [zero_smul, add_zero] at ht
  rw [W_fderiv'] at ht
  have hn : ‖z + s • v‖ ^ 2 = ‖z‖ ^ 2 + 2 * (s * ⟪z, v⟫) + s ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hn]
  nlinarith

theorem grad_ent' (lam ρ : ℝ) (hl : 0 ≤ lam) (hr : 0 ≤ ρ) (hlam : OpBd B lam) (hρ : CovBd μ ρ)
    (f : (Fin n → Sphere N) → ℝ) (δ M : ℝ) (hf : Bdd f δ M) (z : Ez n N) :
    ‖fderiv ℝ (Fz B μ f) z‖ ^ 2 ≤ 2 * lam * ρ * Fz B μ f z * ent (nuz B μ z) f := by
  obtain ⟨hfm, hδ, hfb⟩ := hf
  have := f4_nuz_prob B μ z
  have hfabs : ∀ x, |f x| ≤ M := fun x => by
    rw [abs_of_pos (lt_of_lt_of_le hδ (hfb x).1)]; exact (hfb x).2
  obtain ⟨-, -, -, hfd⟩ := F_calc' B μ f hfm M hfabs
  have hFpos : 0 < Fz B μ f z := lt_of_lt_of_le hδ (Fz_bds' B μ f δ M ⟨hfm, hδ, hfb⟩ z).1
  have hFdef : Fz B μ f z = ∫ x, f x ∂(nuz B μ z) := rfl
  
  have hE0 : 0 ≤ ent (nuz B μ z) f := by
    have h := f4_dv (nuz B μ z) f hfm δ M hδ hfb (fun _ => 0) measurable_const 0 (fun _ => by simp)
    simpa using h
  have hv : ∀ v : Ez n N, (fderiv ℝ (Fz B μ f) z v) ^ 2 ≤
      (2 * lam * ρ * Fz B μ f z * ent (nuz B μ z) f) * ‖v‖ ^ 2 := by
    intro v
    have hq : 0 ≤ Fz B μ f z * (lam * ρ * ‖v‖ ^ 2) := by positivity
    have := f4_quad (fderiv ℝ (Fz B μ f) z v) (ent (nuz B μ z) f) _ hq (fun s => by
      obtain ⟨C, hC⟩ := f4_inner_bd B v
      have hdv := f4_dv (nuz B μ z) f hfm δ M hδ hfb (fun x => s * ⟪v, yv B x⟫)
        (measurable_const.mul (f4_inner_meas B v)) (|s| * C)
        (fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _))
      have hZ := f4_logZ B μ lam ρ hlam hρ z v s
      have e1 : ∫ x, f x * (s * ⟪v, yv B x⟫) ∂(nuz B μ z) = s * ∫ x, f x * ⟪v, yv B x⟫ ∂(nuz B μ z) := by
        rw [← integral_const_mul]; congr 1; funext x; ring
      rw [e1, ← hFdef] at hdv
      rw [hfd z v]
      have h3 := mul_le_mul_of_nonneg_left hZ hFpos.le
      nlinarith)
    nlinarith
  have ha : 0 ≤ 2 * lam * ρ * Fz B μ f z * ent (nuz B μ z) f := by positivity
  have hop : ‖fderiv ℝ (Fz B μ f) z‖ ≤ Real.sqrt (2 * lam * ρ * Fz B μ f z * ent (nuz B μ z) f) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    rw [Real.norm_eq_abs]
    have h := Real.abs_le_sqrt (hv v)
    rwa [Real.sqrt_mul ha, Real.sqrt_sq (norm_nonneg _)] at h
  calc ‖fderiv ℝ (Fz B μ f) z‖ ^ 2 ≤ (Real.sqrt (2 * lam * ρ * Fz B μ f z * ent (nuz B μ z) f)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = _ := Real.sq_sqrt ha

end TFIMPhaseDiagram.Classical.A13

end
end

section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace
noncomputable section

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical

section Gauss
variable {d : ℕ}

def f5_g (z : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-(‖z‖ ^ 2 / 2))

def f5_c1 (d : ℕ) : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), f5_g z

lemma f5_c1_eq : f5_c1 d = (Real.pi / (1/2)) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) / 2 : ℝ) := by
  rw [← GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) (by norm_num : (0:ℝ) < 1/2)]
  unfold f5_c1 f5_g; congr 1; funext z; congr 1; ring

lemma f5_c1_pos : 0 < f5_c1 d := by rw [f5_c1_eq]; positivity

lemma f5_g_int : Integrable (f5_g (d := d)) := by
  by_contra h
  have := integral_undef h
  have h2 := (f5_c1_pos (d := d)).ne'
  exact h2 this

lemma f5_gauss (u : EuclideanSpace ℝ (Fin d)) :
    ∫ z, f5_g z * Real.exp ⟪z, u⟫ = f5_c1 d * Real.exp (‖u‖ ^ 2 / 2) := by
  have e : ∀ z : EuclideanSpace ℝ (Fin d), f5_g z * Real.exp ⟪z, u⟫ = Real.exp (‖u‖ ^ 2 / 2) * f5_g (z - u) := by
    intro z; unfold f5_g; rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [norm_sub_sq_real]; rw [real_inner_comm]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => f5_g z) u, mul_comm]; rfl

lemma f5_gauss_int (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z => f5_g z * Real.exp ⟪z, u⟫) := by
  have e : (fun z : EuclideanSpace ℝ (Fin d) => f5_g z * Real.exp ⟪z, u⟫) = fun z => Real.exp (‖u‖ ^ 2 / 2) * f5_g (z - u) := by
    funext z; unfold f5_g; rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [norm_sub_sq_real]; rw [real_inner_comm]; ring
  rw [e]; exact (f5_g_int.comp_sub_right u).const_mul _

lemma f5_gauss_lint (u : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z, ENNReal.ofReal (f5_g z * Real.exp ⟪z, u⟫) = ENNReal.ofReal (f5_c1 d * Real.exp (‖u‖ ^ 2 / 2)) := by
  rw [← f5_gauss, ofReal_integral_eq_lintegral_ofReal (f5_gauss_int u)]
  exact Filter.Eventually.of_forall fun z => by unfold f5_g; positivity

end Gauss

section TiltGen
variable {A : Type} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P] (h : A → ℝ)

lemma f5_exp_int (hh : Measurable h) (c : ℝ) (hc : ∀ x, |h x| ≤ c) : Integrable (fun x => Real.exp (h x)) P := by
  refine Integrable.of_bound (C := Real.exp c) (hh.exp.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (le_trans (le_abs_self _) (hc x))

lemma f5_Z_eq (hh : Measurable h) (c : ℝ) (hc : ∀ x, |h x| ≤ c) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (h x)) ∂P = ENNReal.ofReal (∫ x, Real.exp (h x) ∂P) :=
  (ofReal_integral_eq_lintegral_ofReal (f5_exp_int P h hh c hc)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm

lemma f5_tilt_integral (hh : Measurable h) (c : ℝ) (hc : ∀ x, |h x| ≤ c) (g : A → ℝ) :
    ∫ x, g x ∂(tilt P h) = (∫ x, Real.exp (h x) * g x ∂P) / ∫ x, Real.exp (h x) ∂P := by
  unfold tilt
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (f := fun x => ENNReal.ofReal (Real.exp (h x))) (ENNReal.measurable_ofReal.comp hh.exp) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [f5_Z_eq P h hh c hc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (integral_nonneg fun x => (Real.exp_pos _).le)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rw [div_eq_inv_mul]

lemma f5_tilt_prob (hh : Measurable h) (c : ℝ) (hc : ∀ x, |h x| ≤ c) : IsProbabilityMeasure (tilt P h) := by
  constructor
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
  have hpos : 0 < ∫ x, Real.exp (h x) ∂P := integral_exp_pos (f5_exp_int P h hh c hc)
  rw [f5_Z_eq P h hh c hc]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top

end TiltGen
section Spec
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

lemma f5_y_cont : Continuous (yv B (N := N)) := by
  unfold yv; fun_prop

lemma f5_y_meas : Measurable (yv B (N := N)) := (f5_y_cont B).measurable

lemma f5_joint_meas : Measurable (fun p : Ez n N × (Fin n → Sphere N) => ⟪p.1, yv B p.2⟫) :=
  (continuous_fst.inner ((f5_y_cont B).comp continuous_snd)).measurable

lemma f5_ybd : ∃ R, 0 ≤ R ∧ ∀ x : Fin n → Sphere N, ‖yv B x‖ ≤ R := by
  obtain ⟨BV, hBV⟩ := Vint_bdd' B (N := N)
  refine ⟨|2 * BV + 1|, abs_nonneg _, fun x => le_trans ?_ (le_abs_self _)⟩
  · have h1 := hBV x; rw [Vint_eq'] at h1
    have h2 := le_abs_self (‖yv B x‖ ^ 2 / 2)
    nlinarith [sq_nonneg (‖yv B x‖ - 1)]

lemma f5_h_meas (z : Ez n N) : Measurable (fun x : Fin n → Sphere N => ⟪z, yv B x⟫) :=
  measurable_const.inner (f5_y_meas B)

lemma f5_h_bd (R : ℝ) (hR : ∀ x : Fin n → Sphere N, ‖yv B x‖ ≤ R) (z : Ez n N) (x : Fin n → Sphere N) :
    |⟪z, yv B x⟫| ≤ ‖z‖ * R :=
  le_trans (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left (hR x) (norm_nonneg _))

lemma f5_nuz_integral (z : Ez n N) (g : (Fin n → Sphere N) → ℝ) :
    ∫ x, g x ∂(nuz B μ z) = (∫ x, Real.exp ⟪z, yv B x⟫ * g x ∂(Measure.pi μ)) / Phi B μ z := by
  obtain ⟨R, -, hR⟩ := f5_ybd B (N := N)
  exact f5_tilt_integral _ _ (f5_h_meas B z) _ (f5_h_bd B R hR z) g

lemma f5_nuz_prob (z : Ez n N) : IsProbabilityMeasure (nuz B μ z) := by
  obtain ⟨R, -, hR⟩ := f5_ybd B (N := N)
  exact f5_tilt_prob _ _ (f5_h_meas B z) _ (f5_h_bd B R hR z)

lemma f5_nu_integral (g : (Fin n → Sphere N) → ℝ) :
    ∫ x, g x ∂(nu B μ) = (∫ x, Real.exp (Vint B x) * g x ∂(Measure.pi μ)) /
      ∫ x, Real.exp (Vint B x) ∂(Measure.pi μ) := by
  obtain ⟨BV, hBV⟩ := Vint_bdd' B (N := N)
  exact f5_tilt_integral _ _ (Vint_meas' B) BV hBV g

lemma f5_Zpos : 0 < ∫ x, Real.exp (Vint B x) ∂(Measure.pi μ) := by
  obtain ⟨BV, hBV⟩ := Vint_bdd' B (N := N)
  exact integral_exp_pos (f5_exp_int _ _ (Vint_meas' B) BV hBV)

lemma f5_star (g : (Fin n → Sphere N) → ℝ) (hg : Measurable g) (K : ℝ) (hK : ∀ x, |g x| ≤ K) :
    Integrable (fun z : Ez n N => f5_g z * ∫ x, Real.exp ⟪z, yv B x⟫ * g x ∂(Measure.pi μ)) ∧
    ∫ z : Ez n N, f5_g z * ∫ x, Real.exp ⟪z, yv B x⟫ * g x ∂(Measure.pi μ) =
      f5_c1 (n * N) * ∫ x, Real.exp (Vint B x) * g x ∂(Measure.pi μ) := by
  obtain ⟨R, hR0, hR⟩ := f5_ybd B (N := N)
  set F : Ez n N × (Fin n → Sphere N) → ℝ := fun p => f5_g p.1 * (Real.exp ⟪p.1, yv B p.2⟫ * g p.2) with hF
  have hgc : Continuous (f5_g (d := n * N)) := by unfold f5_g; fun_prop
  have hFm : Measurable F :=
    (hgc.measurable.comp measurable_fst).mul ((f5_joint_meas B).exp.mul (hg.comp measurable_snd))
  have hin : ∀ x : Fin n → Sphere N, ∫ z, F (z, x) = f5_c1 (n * N) * (Real.exp (Vint B x) * g x) := by
    intro x
    simp only [hF]
    have : (fun z : Ez n N => f5_g z * (Real.exp ⟪z, yv B x⟫ * g x)) =
        fun z => (f5_g z * Real.exp ⟪z, yv B x⟫) * g x := funext fun z => by ring
    rw [this, integral_mul_const, f5_gauss, Vint_eq']; ring
  have hinN : ∀ x : Fin n → Sphere N, ∫ z, ‖F (z, x)‖ = f5_c1 (n * N) * (Real.exp (Vint B x) * |g x|) := by
    intro x
    have : (fun z : Ez n N => ‖F (z, x)‖) = fun z => (f5_g z * Real.exp ⟪z, yv B x⟫) * |g x| := by
      funext z; simp only [hF, Real.norm_eq_abs, abs_mul]
      rw [abs_of_pos (by unfold f5_g; positivity), abs_of_pos (Real.exp_pos _)]; ring
    rw [this, integral_mul_const, f5_gauss, Vint_eq']; ring
  obtain ⟨BV, hBV⟩ := Vint_bdd' B (N := N)
  have hFi : Integrable F ((volume : Measure (Ez n N)).prod (Measure.pi μ)) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · have : (fun z : Ez n N => F (z, x)) = fun z => (f5_g z * Real.exp ⟪z, yv B x⟫) * g x :=
        funext fun z => by simp only [hF]; ring
      rw [this]; exact (f5_gauss_int _).mul_const _
    · simp_rw [hinN]
      refine Integrable.const_mul ?_ _
      refine Integrable.of_bound (C := Real.exp BV * K) (((Vint_meas' B).exp.mul hg.abs).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (Real.exp_le_exp.2 (le_trans (le_abs_self _) (hBV x))) (hK x) (abs_nonneg _)
        (Real.exp_pos _).le
  have e1 : ∀ z : Ez n N, ∫ x, F (z, x) ∂(Measure.pi μ) =
      f5_g z * ∫ x, Real.exp ⟪z, yv B x⟫ * g x ∂(Measure.pi μ) := fun z => by
    simp only [hF]; rw [integral_const_mul]
  constructor
  · have := hFi.integral_prod_left
    simp_rw [e1] at this; exact this
  · have hs := integral_integral_swap (f := fun z x => F (z, x)) hFi
    simp_rw [e1] at hs
    rw [hs]; simp_rw [hin]; rw [integral_const_mul]

lemma f5_c0_eq : c0 B μ = f5_c1 (n * N) * ∫ x, Real.exp (Vint B x) ∂(Measure.pi μ) := by
  have h := (f5_star B μ (fun _ => 1) measurable_const 1 (fun _ => by simp)).2
  simp only [mul_one] at h
  unfold c0 Phi; rw [← h]; rfl

lemma f5_c0_pos : 0 < c0 B μ := by
  rw [f5_c0_eq]; exact mul_pos f5_c1_pos (f5_Zpos B μ)

lemma f5_int_meas (g : (Fin n → Sphere N) → ℝ) (hg : Measurable g) :
    Measurable (fun z : Ez n N => ∫ x, Real.exp ⟪z, yv B x⟫ * g x ∂(Measure.pi μ)) := by
  have : StronglyMeasurable (Function.uncurry fun (z : Ez n N) (x : Fin n → Sphere N) =>
      Real.exp ⟪z, yv B x⟫ * g x) :=
    ((f5_joint_meas B).exp.mul (hg.comp measurable_snd)).stronglyMeasurable
  exact (this.integral_prod_right (ν := Measure.pi μ)).measurable

lemma f5_Phi_meas : Measurable (Phi B μ) := by
  have := f5_int_meas B μ (fun _ => 1) measurable_const
  simp only [mul_one] at this
  exact this

lemma f5_expW (z : Ez n N) : Real.exp (-Wpot B μ z) = f5_g z * Phi B μ z / c0 B μ := by
  unfold Wpot f5_g
  have h1 := Phi_pos' B μ z
  have h2 := f5_c0_pos B μ
  rw [show -(‖z‖ ^ 2 / 2 - Real.log (Phi B μ z) + Real.log (c0 B μ)) =
      -(‖z‖ ^ 2 / 2) + Real.log (Phi B μ z) - Real.log (c0 B μ) by ring]
  rw [Real.exp_sub, Real.exp_add, Real.exp_log h1, Real.exp_log h2]

lemma f5_gPhi_int : Integrable (fun z : Ez n N => f5_g z * Phi B μ z) := by
  have h := (f5_star B μ (fun _ => 1) measurable_const 1 (fun _ => by simp)).1
  simpa [Phi] using h

theorem piz_prob' : IsProbabilityMeasure (piz B μ) := by
  constructor
  unfold piz
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [f5_expW]
  rw [← ofReal_integral_eq_lintegral_ofReal ((f5_gPhi_int B μ).div_const _)
    (Filter.Eventually.of_forall fun z => by
      have := Phi_pos' B μ z; have := f5_c0_pos B μ; unfold f5_g; positivity)]
  rw [integral_div]
  have : ∫ z, f5_g z * Phi B μ z = c0 B μ := rfl
  rw [this, div_self (f5_c0_pos B μ).ne', ENNReal.ofReal_one]

lemma f5_Wmeas : Measurable (fun z => ENNReal.ofReal (Real.exp (-Wpot B μ z))) := by
  refine ENNReal.measurable_ofReal.comp (Measurable.exp ?_)
  unfold Wpot
  exact (((continuous_norm.pow 2).measurable.div_const _).sub (f5_Phi_meas B μ).log).add_const _ |>.neg

lemma f5_piz_integral (G : Ez n N → ℝ) :
    ∫ z, G z ∂(piz B μ) = ∫ z, Real.exp (-Wpot B μ z) * G z := by
  unfold piz
  rw [integral_withDensity_eq_integral_toReal_smul (f5_Wmeas B μ)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

theorem nu_mix' (g : (Fin n → Sphere N) → ℝ) (hg : Measurable g) (K : ℝ) (hK : ∀ x, |g x| ≤ K) :
    ∫ x, g x ∂(nu B μ) = ∫ z, (∫ x, g x ∂(nuz B μ z)) ∂(piz B μ) := by
  rw [f5_piz_integral]
  have e : ∀ z, Real.exp (-Wpot B μ z) * ∫ x, g x ∂(nuz B μ z) =
      (f5_g z * ∫ x, Real.exp ⟪z, yv B x⟫ * g x ∂(Measure.pi μ)) / c0 B μ := by
    intro z
    rw [f5_expW, f5_nuz_integral]
    have := (Phi_pos' B μ z).ne'
    field_simp
  simp_rw [e]
  rw [integral_div, (f5_star B μ g hg K hK).2, f5_c0_eq, f5_nu_integral]
  have := (f5_c1_pos (d := n * N)).ne'
  field_simp

lemma f5_xlogx_bd (δ M t : ℝ) (hδ : 0 < δ) (h1 : δ ≤ t) (h2 : t ≤ M) :
    |t * Real.log t| ≤ M * (|Real.log δ| + |Real.log M|) := by
  have ht : 0 < t := lt_of_lt_of_le hδ h1
  have l1 : Real.log δ ≤ Real.log t := Real.log_le_log hδ h1
  have l2 : Real.log t ≤ Real.log M := Real.log_le_log ht h2
  have hl : |Real.log t| ≤ |Real.log δ| + |Real.log M| := by
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log δ), abs_nonneg (Real.log M)]
    · linarith [le_abs_self (Real.log M), abs_nonneg (Real.log δ)]
  rw [abs_mul, abs_of_pos ht]
  exact mul_le_mul h2 hl (abs_nonneg _) (by linarith)

lemma f5_bdd_int (G : Ez n N → ℝ) (hG : Measurable G) (C : ℝ) (hC : ∀ z, |G z| ≤ C) :
    Integrable G (piz B μ) := by
  have := piz_prob' B μ
  exact Integrable.of_bound (C := C) hG.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC z)

lemma f5_nuz_meas (g : (Fin n → Sphere N) → ℝ) (hg : Measurable g) :
    Measurable (fun z : Ez n N => ∫ x, g x ∂(nuz B μ z)) := by
  simp_rw [f5_nuz_integral]
  exact (f5_int_meas B μ g hg).div (f5_Phi_meas B μ)

lemma f5_nuz_bd (g : (Fin n → Sphere N) → ℝ) (C : ℝ) (hC : ∀ x, |g x| ≤ C) (z : Ez n N) :
    |∫ x, g x ∂(nuz B μ z)| ≤ C := by
  have := f5_nuz_prob B μ z
  have h := norm_integral_le_of_norm_le_const (μ := nuz B μ z) (f := g) (C := C)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rw [Real.norm_eq_abs] at h
  simpa using h

theorem ent_chain' (f : (Fin n → Sphere N) → ℝ) (δ M : ℝ) (hf : Bdd f δ M) :
    Integrable (fun z => ent (nuz B μ z) f) (piz B μ) ∧
    ent (nu B μ) f = ∫ z, ent (nuz B μ z) f ∂(piz B μ) + ent (piz B μ) (Fz B μ f) := by
  obtain ⟨hfm, hδ, hfb⟩ := hf
  set KL := M * (|Real.log δ| + |Real.log M|) with hKL
  have hLm : Measurable (fun x => f x * Real.log (f x)) := hfm.mul hfm.log
  have hLb : ∀ x, |f x * Real.log (f x)| ≤ KL := fun x => f5_xlogx_bd δ M (f x) hδ (hfb x).1 (hfb x).2
  have hfK : ∀ x, |f x| ≤ M := fun x => by
    rw [abs_le]; constructor <;> linarith [(hfb x).1, (hfb x).2]
  have hAi : Integrable (fun z => ∫ x, f x * Real.log (f x) ∂(nuz B μ z)) (piz B μ) :=
    f5_bdd_int B μ _ (f5_nuz_meas B μ _ hLm) KL (f5_nuz_bd B μ _ KL hLb)
  have hFm : Measurable (Fz B μ f) := f5_nuz_meas B μ f hfm
  have hFLi : Integrable (fun z => Fz B μ f z * Real.log (Fz B μ f z)) (piz B μ) :=
    f5_bdd_int B μ _ (hFm.mul hFm.log) KL (fun z => f5_xlogx_bd δ M _ hδ
      (Fz_bds' B μ f δ M ⟨hfm, hδ, hfb⟩ z).1 (Fz_bds' B μ f δ M ⟨hfm, hδ, hfb⟩ z).2)
  have he : (fun z => ent (nuz B μ z) f) =
      fun z => (∫ x, f x * Real.log (f x) ∂(nuz B μ z)) - Fz B μ f z * Real.log (Fz B μ f z) := rfl
  refine ⟨by rw [he]; exact hAi.sub hFLi, ?_⟩
  rw [he, integral_sub hAi hFLi]
  have m1 := nu_mix' B μ _ hLm KL hLb
  have m2 := nu_mix' B μ f hfm M hfK
  unfold ent
  rw [m1, m2]
  have : ∫ z, (∫ x, f x ∂(nuz B μ z)) ∂(piz B μ) = ∫ z, Fz B μ f z ∂(piz B μ) := rfl
  rw [this]; ring

end Spec
end TFIMPhaseDiagram.Classical.A13

end
end

section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace
noncomputable section

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical

section F6gen

lemma f6_tilt_int {α : Type} [MeasurableSpace α] (m : Measure α) (V : α → ℝ) (hV : Measurable V)
    (g : α → ℝ) :
    ∫ x, g x ∂(tilt m V) = (∫ x, Real.exp (V x) * g x ∂m) / ∫ x, Real.exp (V x) ∂m := by
  unfold tilt
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (f := fun x => ENNReal.ofReal (Real.exp (V x)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hV))
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have h1 : ∫ x, Real.exp (V x) ∂m = (∫⁻ x, ENNReal.ofReal (Real.exp (V x)) ∂m).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
      (Real.measurable_exp.comp hV).aestronglyMeasurable
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ENNReal.toReal_inv, h1]
  ring

lemma f6_tilt_prob {α : Type} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
    (V : α → ℝ) (hV : Measurable V) (C : ℝ) (hC : ∀ x, |V x| ≤ C) : IsProbabilityMeasure (tilt m V) := by
  constructor
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
  apply ENNReal.inv_mul_cancel
  · apply ne_of_gt
    calc (0:ℝ≥0∞) < ENNReal.ofReal (Real.exp (-C)) := by simp [Real.exp_pos]
      _ = ∫⁻ _x, ENNReal.ofReal (Real.exp (-C)) ∂m := by simp
      _ ≤ _ := lintegral_mono fun x =>
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hC x)).1)
  · apply ne_of_lt
    calc _ ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp C) ∂m := lintegral_mono fun x =>
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (abs_le.mp (hC x)).2)
      _ < ∞ := by simp

def f6psi (c u : ℝ) : ℝ := u * Real.log u - u * Real.log c - u + c

lemma f6_psi_nonneg (c u : ℝ) (hc : 0 < c) (hu : 0 < u) : 0 ≤ f6psi c u := by
  unfold f6psi
  have h := Real.log_le_sub_one_of_pos (div_pos hc hu)
  rw [Real.log_div hc.ne' hu.ne'] at h
  have h2 : u * (Real.log c - Real.log u) ≤ u * (c / u - 1) := mul_le_mul_of_nonneg_left h hu.le
  have h3 : u * (c / u) = c := by field_simp
  nlinarith

def f6L (δ M : ℝ) : ℝ := |Real.log δ| + |Real.log M|

lemma f6_log_bd (δ M u : ℝ) (hδ : 0 < δ) (h1 : δ ≤ u) (h2 : u ≤ M) : |Real.log u| ≤ f6L δ M := by
  unfold f6L
  have hu : 0 < u := lt_of_lt_of_le hδ h1
  have a := Real.log_le_log hδ h1
  have b := Real.log_le_log hu h2
  rw [abs_le]; constructor
  · have := neg_abs_le (Real.log δ); have := abs_nonneg (Real.log M); linarith
  · have := le_abs_self (Real.log M); have := abs_nonneg (Real.log δ); linarith

lemma f6_ulogu_bd (δ M u : ℝ) (hδ : 0 < δ) (h1 : δ ≤ u) (h2 : u ≤ M) :
    |u * Real.log u| ≤ M * f6L δ M := by
  rw [abs_mul]
  have hu : 0 < u := lt_of_lt_of_le hδ h1
  rw [abs_of_pos hu]
  exact mul_le_mul h2 (f6_log_bd δ M u hδ h1 h2) (abs_nonneg _) (by linarith)

lemma f6_psi_bd (δ M c u : ℝ) (hδ : 0 < δ) (hc : δ ≤ c ∧ c ≤ M) (hu : δ ≤ u ∧ u ≤ M) :
    0 ≤ f6psi c u ∧ f6psi c u ≤ 2 * M * f6L δ M + M := by
  refine ⟨f6_psi_nonneg c u (by linarith) (by linarith), ?_⟩
  unfold f6psi
  have a := abs_le.mp (f6_ulogu_bd δ M u hδ hu.1 hu.2)
  have b := f6_log_bd δ M c hδ hc.1 hc.2
  have b' : |u * Real.log c| ≤ M * f6L δ M := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < u)]
    exact mul_le_mul hu.2 b (abs_nonneg _) (by linarith)
  have := (abs_le.mp b').1
  linarith [hu.1, hc.2]

variable {α : Type} [MeasurableSpace α]

lemma f6_int_bdd (m : Measure α) [IsFiniteMeasure m] (g : α → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ x, |g x| ≤ C) : Integrable g m :=
  Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

lemma f6_int_mem (m : Measure α) [IsProbabilityMeasure m] (h : α → ℝ) (hh : Measurable h) (δ M : ℝ)
    (hb : ∀ x, δ ≤ h x ∧ h x ≤ M) : δ ≤ ∫ x, h x ∂m ∧ ∫ x, h x ∂m ≤ M := by
  have hi : Integrable h m := f6_int_bdd m h hh (|δ| + |M|) (fun x => by
    rw [abs_le]; constructor
    · have := neg_abs_le δ; have := abs_nonneg M; linarith [(hb x).1]
    · have := le_abs_self M; have := abs_nonneg δ; linarith [(hb x).2])
  constructor
  · have := integral_mono (integrable_const δ) hi (fun x => (hb x).1); simpa using this
  · have := integral_mono hi (integrable_const M) (fun x => (hb x).2); simpa using this

lemma f6_ent_le (m : Measure α) [IsProbabilityMeasure m] (h : α → ℝ) (hh : Measurable h) (δ M : ℝ)
    (hδ : 0 < δ) (hb : ∀ x, δ ≤ h x ∧ h x ≤ M) (c : ℝ) (hc : 0 < c) :
    ent m h ≤ ∫ x, f6psi c (h x) ∂m ∧ (c = ∫ x, h x ∂m → ent m h = ∫ x, f6psi c (h x) ∂m) := by
  have hi : Integrable h m := f6_int_bdd m h hh (|δ| + |M|) (fun x => by
    rw [abs_le]; constructor
    · have := neg_abs_le δ; have := abs_nonneg M; linarith [(hb x).1]
    · have := le_abs_self M; have := abs_nonneg δ; linarith [(hb x).2])
  have hl : Integrable (fun x => h x * Real.log (h x)) m :=
    f6_int_bdd m _ (hh.mul (Real.measurable_log.comp hh)) _
      (fun x => f6_ulogu_bd δ M (h x) hδ (hb x).1 (hb x).2)
  have e : ∫ x, f6psi c (h x) ∂m =
      ∫ x, h x * Real.log (h x) ∂m - (∫ x, h x ∂m) * Real.log c - ∫ x, h x ∂m + c := by
    unfold f6psi
    have hA : Integrable (fun x => h x * Real.log (h x) - h x * Real.log c) m := hl.sub (hi.mul_const _)
    have hB : Integrable (fun x => h x * Real.log (h x) - h x * Real.log c - h x) m := hA.sub hi
    rw [integral_add hB (integrable_const c), integral_sub hA hi,
      integral_sub hl (hi.mul_const (Real.log c)), integral_mul_const, integral_const]
    simp
  have ha := f6_int_mem m h hh δ M hb
  have hp := f6_psi_nonneg c (∫ x, h x ∂m) hc (by linarith [ha.1])
  unfold f6psi at hp
  unfold ent
  rw [e]
  constructor
  · linarith
  · intro hca; rw [← hca]; ring

lemma f6_ent_bd (m : Measure α) [IsProbabilityMeasure m] (h : α → ℝ) (hh : Measurable h) (δ M : ℝ)
    (hδ : 0 < δ) (hb : ∀ x, δ ≤ h x ∧ h x ≤ M) : |ent m h| ≤ 2 * (M * f6L δ M) := by
  unfold ent
  have ha := f6_int_mem m h hh δ M hb
  have h1 : ‖∫ x, h x * Real.log (h x) ∂m‖ ≤ M * f6L δ M := by
    have := norm_integral_le_of_norm_le_const (μ := m) (C := M * f6L δ M)
      (f := fun x => h x * Real.log (h x)) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact f6_ulogu_bd δ M (h x) hδ (hb x).1 (hb x).2)
    simpa using this
  rw [Real.norm_eq_abs] at h1
  have h2 := f6_ulogu_bd δ M _ hδ ha.1 ha.2
  calc _ ≤ |∫ x, h x * Real.log (h x) ∂m| + |(∫ x, h x ∂m) * Real.log (∫ x, h x ∂m)| := abs_sub _ _
    _ ≤ _ := by linarith

lemma f6_resample {A : Type} [MeasurableSpace A] {n : ℕ} (m : Fin n → Measure A)
    [∀ i, IsProbabilityMeasure (m i)] (i : Fin n) (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, (∫⁻ t, F (Function.update x i t) ∂(m i)) ∂(Measure.pi m) = ∫⁻ x, F x ∂(Measure.pi m) := by
  rcases isEmpty_or_nonempty (Fin n → A) with he | ⟨⟨x0⟩⟩
  · simp [lintegral_of_isEmpty]
  have hG : Measurable (fun x => ∫⁻ t, F (Function.update x i t) ∂(m i)) :=
    Measurable.lintegral_prod_right' (f := fun p : (Fin n → A) × A => F (Function.update p.1 i p.2))
      (hF.comp measurable_update')
  rw [lintegral_eq_lmarginal_univ x0, lintegral_eq_lmarginal_univ x0,
    ← Finset.insert_erase (Finset.mem_univ i),
    lmarginal_insert' _ hG (Finset.notMem_erase i _), lmarginal_insert' _ hF (Finset.notMem_erase i _)]
  congr 1; funext x
  simp only [Function.update_idem]
  rw [lintegral_const, measure_univ, mul_one]

lemma f6_resample_real {A : Type} [MeasurableSpace A] {n : ℕ} (m : Fin n → Measure A)
    [∀ i, IsProbabilityMeasure (m i)] (i : Fin n) (g : (Fin n → A) → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ x, 0 ≤ g x ∧ g x ≤ C) :
    ∫ x, (∫ t, g (Function.update x i t) ∂(m i)) ∂(Measure.pi m) = ∫ x, g x ∂(Measure.pi m) := by
  have hgu : ∀ x, Measurable (fun t => g (Function.update x i t)) :=
    fun x => hg.comp (measurable_update x)
  have e1 : ∀ x, ∫ t, g (Function.update x i t) ∂(m i) =
      (∫⁻ t, ENNReal.ofReal (g (Function.update x i t)) ∂(m i)).toReal := fun x =>
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => (hC _).1) (hgu x).aestronglyMeasurable
  simp_rw [e1]
  have hF : Measurable (fun x => ENNReal.ofReal (g x)) := ENNReal.measurable_ofReal.comp hg
  have hG : Measurable (fun x => ∫⁻ t, ENNReal.ofReal (g (Function.update x i t)) ∂(m i)) :=
    Measurable.lintegral_prod_right'
      (f := fun p : (Fin n → A) × A => ENNReal.ofReal (g (Function.update p.1 i p.2)))
      (hF.comp measurable_update')
  have hfin : ∀ x, ∫⁻ t, ENNReal.ofReal (g (Function.update x i t)) ∂(m i) < ∞ := by
    intro x
    calc _ ≤ ∫⁻ _t, ENNReal.ofReal C ∂(m i) := lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hC _).2
      _ < ∞ := by simp
  rw [integral_toReal hG.aemeasurable (ae_of_all _ hfin), f6_resample m i _ hF,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (hC x).1) hg.aestronglyMeasurable]

end F6gen

section F6Base
variable {n : ℕ} {A : Type} [MeasurableSpace A] (μ : Fin n → Measure A) [hμ : ∀ i, IsProbabilityMeasure (μ i)]
  (V : (Fin n → A) → ℝ)

def f6Zi (x : Fin n → A) (i : Fin n) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i)

def f6Zg : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp (V x)) ∂(Measure.pi μ)

def f6Kr (x : Fin n → A) (i : Fin n) : Measure (Fin n → A) :=
  (conditionalLaw μ V x i).map (fun y => Function.update x i y)

variable {μ V}

lemma f6_exp_bounds (B : ℝ) (hB : ∀ x, |V x| ≤ B) (x : Fin n → A) :
    ENNReal.ofReal (Real.exp (-B)) ≤ ENNReal.ofReal (Real.exp (V x)) ∧
      ENNReal.ofReal (Real.exp (V x)) ≤ ENNReal.ofReal (Real.exp B) := by
  have h := abs_le.mp (hB x)
  exact ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.1), ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h.2)⟩

lemma f6_Zi_pos (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (x : Fin n → A) (i : Fin n) :
    f6Zi μ V x i ≠ 0 ∧ f6Zi μ V x i ≠ ∞ := by
  constructor
  · apply ne_of_gt
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-B)) := by simp [Real.exp_pos]
      _ = ∫⁻ _y, ENNReal.ofReal (Real.exp (-B)) ∂(μ i) := by simp
      _ ≤ f6Zi μ V x i := lintegral_mono (fun y => (f6_exp_bounds B hB _).1)
  · apply ne_of_lt
    calc f6Zi μ V x i ≤ ∫⁻ _y, ENNReal.ofReal (Real.exp B) ∂(μ i) := lintegral_mono (fun y => (f6_exp_bounds B hB _).2)
      _ < ∞ := by simp

lemma f6_Zg_pos (B : ℝ) (hB : ∀ x, |V x| ≤ B) : f6Zg μ V ≠ 0 ∧ f6Zg μ V ≠ ∞ := by
  constructor
  · apply ne_of_gt
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-B)) := by simp [Real.exp_pos]
      _ = ∫⁻ _x, ENNReal.ofReal (Real.exp (-B)) ∂(Measure.pi μ) := by simp
      _ ≤ f6Zg μ V := lintegral_mono (fun y => (f6_exp_bounds B hB _).1)
  · apply ne_of_lt
    calc f6Zg μ V ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp B) ∂(Measure.pi μ) := lintegral_mono (fun y => (f6_exp_bounds B hB _).2)
      _ < ∞ := by simp

lemma f6_meas_exp (hV : Measurable V) : Measurable (fun x => ENNReal.ofReal (Real.exp (V x))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hV)

lemma f6_lint_nu (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) (hV : Measurable V) :
    ∫⁻ x, F x ∂(tilt (Measure.pi μ) V) =
      (f6Zg μ V)⁻¹ * ∫⁻ x, F x * ENNReal.ofReal (Real.exp (V x)) ∂(Measure.pi μ) := by
  unfold tilt f6Zg
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (f6_meas_exp hV) hF]
  simp only [smul_eq_mul, Pi.mul_apply, mul_comm (ENNReal.ofReal _)]

lemma f6_lint_K (x : Fin n → A) (i : Fin n) (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) (hV : Measurable V) :
    ∫⁻ z, F z ∂(f6Kr μ V x i) =
      (f6Zi μ V x i)⁻¹ * ∫⁻ y, F (Function.update x i y) *
        ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i) := by
  unfold f6Kr conditionalLaw tilt f6Zi
  rw [lintegral_map hF (measurable_update x (a := i)), lintegral_smul_measure]
  have h := lintegral_withDensity_eq_lintegral_mul (μ i)
    (f := fun y => ENNReal.ofReal (Real.exp (V (Function.update x i y))))
    ((f6_meas_exp hV).comp (measurable_update x (a := i))) (hF.comp (measurable_update x (a := i)))
  simp only [Function.comp_def, Pi.mul_apply] at h
  rw [h]
  simp only [smul_eq_mul, mul_comm (ENNReal.ofReal _)]

lemma f6_Kr_update (x : Fin n → A) (i : Fin n) (y : A) : f6Kr μ V (Function.update x i y) i = f6Kr μ V x i := by
  unfold f6Kr conditionalLaw
  simp only [Function.update_idem]

lemma f6_Zi_update (x : Fin n → A) (i : Fin n) (y : A) : f6Zi μ V (Function.update x i y) i = f6Zi μ V x i := by
  unfold f6Zi
  simp only [Function.update_idem]

lemma f6_key (B : ℝ) (hB : ∀ x, |V x| ≤ B) (hV : Measurable V) (i : Fin n)
    (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) (s : (Fin n → A) → ℝ≥0∞) (hs : Measurable s)
    (hsi : ∀ x y, s (Function.update x i y) = s x)
    (hK : Measurable (fun x => ∫⁻ z, F z ∂(f6Kr μ V x i))) :
    ∫⁻ x, (∫⁻ z, F z ∂(f6Kr μ V x i)) * s x ∂(tilt (Measure.pi μ) V) =
      ∫⁻ x, F x * s x ∂(tilt (Measure.pi μ) V) := by
  rw [f6_lint_nu (fun x => (∫⁻ z, F z ∂(f6Kr μ V x i)) * s x) (hK.mul hs) hV,
    f6_lint_nu (fun x => F x * s x) (hF.mul hs) hV]
  congr 1
  rcases isEmpty_or_nonempty (Fin n → A) with he | ⟨⟨x0⟩⟩
  · simp [lintegral_of_isEmpty]
  have hm1 : Measurable (fun x => (∫⁻ z, F z ∂(f6Kr μ V x i)) * s x * ENNReal.ofReal (Real.exp (V x))) :=
    (hK.mul hs).mul (f6_meas_exp hV)
  have hm2 : Measurable (fun x => F x * s x * ENNReal.ofReal (Real.exp (V x))) := (hF.mul hs).mul (f6_meas_exp hV)
  rw [lintegral_eq_lmarginal_univ x0, lintegral_eq_lmarginal_univ x0,
    ← Finset.insert_erase (Finset.mem_univ i),
    lmarginal_insert' _ hm1 (Finset.notMem_erase i _), lmarginal_insert' _ hm2 (Finset.notMem_erase i _)]
  congr 1
  funext x
  obtain ⟨hz0, hzt⟩ := f6_Zi_pos (μ := μ) B hB hV x i
  simp only [f6_Kr_update, hsi]
  rw [f6_lint_K x i F hF hV]
  have hme : Measurable (fun y => ENNReal.ofReal (Real.exp (V (Function.update x i y)))) :=
    (f6_meas_exp hV).comp (measurable_update x (a := i))
  have hmF : Measurable (fun y => F (Function.update x i y) *
      ENNReal.ofReal (Real.exp (V (Function.update x i y)))) :=
    (hF.comp (measurable_update x (a := i))).mul hme
  rw [lintegral_const_mul _ hme]
  have e2 : ∀ y, F (Function.update x i y) * s x * ENNReal.ofReal (Real.exp (V (Function.update x i y))) =
      s x * (F (Function.update x i y) * ENNReal.ofReal (Real.exp (V (Function.update x i y)))) := by
    intro y; ring
  simp_rw [e2]
  rw [lintegral_const_mul _ hmF]
  change (f6Zi μ V x i)⁻¹ * _ * s x * f6Zi μ V x i = _
  calc (f6Zi μ V x i)⁻¹ * (∫⁻ y, F (Function.update x i y) *
        ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i)) * s x * f6Zi μ V x i
      = s x * (∫⁻ y, F (Function.update x i y) *
        ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i)) * ((f6Zi μ V x i)⁻¹ * f6Zi μ V x i) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hz0 hzt, mul_one]

lemma f6_lintK_meas (hV : Measurable V) (i : Fin n) (F : (Fin n → A) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun x => ∫⁻ z, F z ∂(f6Kr μ V x i)) := by
  have e : (fun x => ∫⁻ z, F z ∂(f6Kr μ V x i)) = fun x => (f6Zi μ V x i)⁻¹ *
      ∫⁻ y, F (Function.update x i y) * ENNReal.ofReal (Real.exp (V (Function.update x i y))) ∂(μ i) :=
    funext (fun x => f6_lint_K x i F hF hV)
  rw [e]
  apply Measurable.mul
  · unfold f6Zi
    exact (Measurable.lintegral_prod_right'
      (f := fun p : (Fin n → A) × A => ENNReal.ofReal (Real.exp (V (Function.update p.1 i p.2))))
      ((f6_meas_exp hV).comp (measurable_update' (a := i)))).inv
  · exact Measurable.lintegral_prod_right'
      (f := fun p : (Fin n → A) × A => F (Function.update p.1 i p.2) *
        ENNReal.ofReal (Real.exp (V (Function.update p.1 i p.2))))
      ((hF.comp (measurable_update' (a := i))).mul ((f6_meas_exp hV).comp (measurable_update' (a := i))))

lemma f6_Kr_meas (hV : Measurable V) (i : Fin n) : Measurable (fun x => f6Kr μ V x i) :=
  Measure.measurable_of_measurable_coe _ (fun E hE => by
    have := f6_lintK_meas (μ := μ) hV i (E.indicator 1) (measurable_one.indicator hE)
    simpa [lintegral_indicator_one hE] using this)

end F6Base

section F6main
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

omit hμ in
lemma f6_dot_bd (w : EuclideanSpace ℝ (Fin N)) (t : Sphere N) : |dot w t.val| ≤ ∑ k, |w k| := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  have := PiLp.norm_apply_le t.val k
  rw [t.2, Real.norm_eq_abs] at this
  exact mul_le_of_le_one_right (abs_nonneg _) this

omit hμ in
lemma f6_dot_meas (w : EuclideanSpace ℝ (Fin N)) : Measurable (fun t : Sphere N => dot w t.val) := by
  unfold dot; fun_prop

instance f6_tz_prob (z : Ez n N) (i : Fin n) : IsProbabilityMeasure (tz B μ z i) :=
  f6_tilt_prob (μ i) _ (f6_dot_meas _) _ (f6_dot_bd (wv B z i))

omit hμ in
lemma f6_wdot_meas (i : Fin n) :
    Measurable (fun p : Ez n N × Sphere N => dot (wv B p.1 i) p.2.val) := by
  unfold dot wv; fun_prop

omit hμ in
lemma f6_inner_meas : Measurable (fun p : Ez n N × (Fin n → Sphere N) => ⟪p.1, yv B p.2⟫) := by
  unfold yv; simp only [PiLp.inner_apply]; fun_prop

omit hμ in
lemma f6_inner_meas' (z : Ez n N) : Measurable (fun x : Fin n → Sphere N => ⟪z, yv B x⟫) := by
  unfold yv; simp only [PiLp.inner_apply]; fun_prop

lemma f6_fbd (f : (Fin n → Sphere N) → ℝ) (δ M : ℝ) (hf : Bdd f δ M) :
    ∀ x, |f x| ≤ |δ| + |M| := fun x => by
  obtain ⟨-, -, hfb⟩ := hf
  rw [abs_le]; constructor
  · have := neg_abs_le δ; have := abs_nonneg M; linarith [(hfb x).1]
  · have := le_abs_self M; have := abs_nonneg δ; linarith [(hfb x).2]

theorem ent_tens' (f : (Fin n → Sphere N) → ℝ) (δ M : ℝ) (hf : Bdd f δ M) (z : Ez n N) :
    ent (nuz B μ z) f ≤
      ∑ i, ∫ x, ent (tz B μ z i) (fun t => f (Function.update x i t)) ∂(nuz B μ z) := by
  have hb := f6_fbd f δ M hf
  obtain ⟨hfm, hδ, hfb⟩ := hf
  rw [nuz_eq_pi' B μ z]
  unfold ent
  exact GaussianMatrix.entropy_tensorization (fun i => tz B μ z i) f hfm
    (fun x => lt_of_lt_of_le hδ (hfb x).1) (f6_int_bdd _ f hfm _ hb)
    (f6_int_bdd _ _ (hfm.mul (Real.measurable_log.comp hfm)) _
      (fun x => f6_ulogu_bd δ M (f x) hδ (hfb x).1 (hfb x).2))

variable (f : (Fin n → Sphere N) → ℝ) (i : Fin n)

def f6c (x : Fin n → Sphere N) : ℝ := ∫ t, f (Function.update x i t) ∂(conditionalLaw μ (Vint B) x i)

def f6P (x : Fin n → Sphere N) : ℝ := f6psi (f6c B μ f i x) (f x)

omit hμ in
lemma f6_c_update (x : Fin n → Sphere N) (s : Sphere N) :
    f6c B μ f i (Function.update x i s) = f6c B μ f i x := by
  unfold f6c conditionalLaw; simp only [Function.update_idem]

lemma f6_c_meas (hfm : Measurable f) : Measurable (f6c B μ f i) := by
  have hV := Vint_meas' (N := N) B
  have e : f6c B μ f i = fun x =>
      (∫ t, Real.exp (Vint B (Function.update x i t)) * f (Function.update x i t) ∂(μ i)) /
        ∫ t, Real.exp (Vint B (Function.update x i t)) ∂(μ i) := by
    funext x
    unfold f6c conditionalLaw
    exact f6_tilt_int (μ i) _ (hV.comp (measurable_update x)) _
  rw [e]
  refine Measurable.div ?_ ?_
  · exact (StronglyMeasurable.integral_prod_right'
      (f := fun p : (Fin n → Sphere N) × Sphere N =>
        Real.exp (Vint B (Function.update p.1 i p.2)) * f (Function.update p.1 i p.2))
      ((Real.measurable_exp.comp (hV.comp measurable_update')).mul
        (hfm.comp measurable_update')).stronglyMeasurable).measurable
  · exact (StronglyMeasurable.integral_prod_right'
      (f := fun p : (Fin n → Sphere N) × Sphere N => Real.exp (Vint B (Function.update p.1 i p.2)))
      ((Real.measurable_exp.comp (hV.comp measurable_update'))).stronglyMeasurable).measurable

lemma f6_c_bds (δ M : ℝ) (hf : Bdd f δ M) (x : Fin n → Sphere N) :
    δ ≤ f6c B μ f i x ∧ f6c B μ f i x ≤ M := by
  obtain ⟨hfm, hδ, hfb⟩ := hf
  have := cond_prob' B μ x i
  exact f6_int_mem _ _ (hfm.comp (measurable_update x)) δ M (fun t => hfb _)

lemma f6_P_meas (hfm : Measurable f) : Measurable (f6P B μ f i) := by
  unfold f6P f6psi
  have hc := f6_c_meas B μ f i hfm
  fun_prop

lemma f6_P_bds (δ M : ℝ) (hf : Bdd f δ M) (x : Fin n → Sphere N) :
    0 ≤ f6P B μ f i x ∧ f6P B μ f i x ≤ 2 * M * f6L δ M + M :=
  f6_psi_bd δ M _ _ hf.2.1 (f6_c_bds B μ f i δ M hf x) (hf.2.2 x)

lemma f6_P_abs (δ M : ℝ) (hf : Bdd f δ M) (x : Fin n → Sphere N) :
    |f6P B μ f i x| ≤ 2 * M * f6L δ M + M := by
  have := f6_P_bds B μ f i δ M hf x
  rw [abs_of_nonneg this.1]; exact this.2

lemma f6_nu_side (δ M : ℝ) (hf : Bdd f δ M) :
    ∫ x, f6P B μ f i x ∂(nu B μ) =
      ∫ x, ent (conditionalLaw μ (Vint B) x i) (fun t => f (Function.update x i t)) ∂(nu B μ) := by
  have hf' := hf
  obtain ⟨hfm, hδ, hfb⟩ := hf
  obtain ⟨BV, hBV⟩ := Vint_bdd' (N := N) B
  have hV := Vint_meas' (N := N) B
  set E := fun x => ent (conditionalLaw μ (Vint B) x i) (fun t => f (Function.update x i t)) with hEdef
  set F : (Fin n → Sphere N) → ℝ≥0∞ := fun x => ENNReal.ofReal (f6P B μ f i x) with hFdef
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (f6_P_meas B μ f i hfm)
  have hK : ∀ x, ∫⁻ z, F z ∂(f6Kr μ (Vint B) x i) = ENNReal.ofReal (E x) := by
    intro x
    have := cond_prob' B μ x i
    have hc := f6_c_bds B μ f i δ M hf' x
    have hhm : Measurable (fun t => f (Function.update x i t)) := hfm.comp (measurable_update x)
    have hA := (f6_ent_le (conditionalLaw μ (Vint B) x i) _ hhm δ M hδ (fun t => hfb _)
      (f6c B μ f i x) (by linarith [hc.1])).2 rfl
    unfold f6Kr
    rw [lintegral_map hFm (measurable_update x)]
    have e1 : ∀ t, F (Function.update x i t) =
        ENNReal.ofReal (f6psi (f6c B μ f i x) (f (Function.update x i t))) := by
      intro t; simp only [hFdef, f6P, f6_c_update]
    simp_rw [e1]
    rw [hEdef]; simp only
    rw [hA, ofReal_integral_eq_lintegral_ofReal]
    · exact f6_int_bdd _ _ (by unfold f6psi; fun_prop) (2 * M * f6L δ M + M) (fun t => by
        have := f6_psi_bd δ M _ _ hδ hc (hfb (Function.update x i t))
        rw [abs_of_nonneg this.1]; exact this.2)
    · exact ae_of_all _ fun t => f6_psi_nonneg _ _ (by linarith [hc.1])
        (lt_of_lt_of_le hδ (hfb _).1)
  have hEn : ∀ x, 0 ≤ E x := fun x => by
    have := cond_prob' B μ x i
    exact ent_nonneg' _ _ (hfm.comp (measurable_update x)) δ M hδ (fun t => hfb _)
  have hEeq : E = fun x => (∫⁻ z, F z ∂(f6Kr μ (Vint B) x i)).toReal :=
    funext fun x => by rw [hK, ENNReal.toReal_ofReal (hEn x)]
  have hEm : Measurable E := by rw [hEeq]; exact (f6_lintK_meas hV i F hFm).ennreal_toReal
  have hkey := f6_key (μ := μ) BV hBV hV i F hFm (fun _ => 1) measurable_const (fun _ _ => rfl)
    (f6_lintK_meas hV i F hFm)
  simp only [mul_one] at hkey
  have := nu_prob' B μ
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (f6_P_bds B μ f i δ M hf' x).1)
      (f6_P_meas B μ f i hfm).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hEn) hEm.aestronglyMeasurable]
  congr 1
  show ∫⁻ x, F x ∂(tilt (Measure.pi μ) (Vint B)) = _
  rw [← hkey]
  simp_rw [hK]
  rfl

lemma f6_z_side (δ M : ℝ) (hf : Bdd f δ M) (z : Ez n N) :
    ∫ x, ent (tz B μ z i) (fun t => f (Function.update x i t)) ∂(nuz B μ z) ≤
      ∫ x, f6P B μ f i x ∂(nuz B μ z) := by
  have hf' := hf
  obtain ⟨hfm, hδ, hfb⟩ := hf
  have hPm := f6_P_meas B μ f i hfm
  rw [nuz_eq_pi' B μ z]
  have hQm : Measurable (fun x => ∫ t, f6P B μ f i (Function.update x i t) ∂(tz B μ z i)) :=
    (StronglyMeasurable.integral_prod_right'
      (f := fun p : (Fin n → Sphere N) × Sphere N => f6P B μ f i (Function.update p.1 i p.2))
      (hPm.comp measurable_update').stronglyMeasurable).measurable
  have hQi : Integrable (fun x => ∫ t, f6P B μ f i (Function.update x i t) ∂(tz B μ z i))
      (Measure.pi fun j => tz B μ z j) := by
    refine f6_int_bdd _ _ hQm (2 * M * f6L δ M + M) (fun x => ?_)
    have := norm_integral_le_of_norm_le_const (μ := tz B μ z i) (C := 2 * M * f6L δ M + M)
      (f := fun t => f6P B μ f i (Function.update x i t)) (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]; exact f6_P_abs B μ f i δ M hf' _)
    simpa using this
  calc _ ≤ ∫ x, ∫ t, f6P B μ f i (Function.update x i t) ∂(tz B μ z i) ∂(Measure.pi fun j => tz B μ z j) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => ent_nonneg' _ _
          (hfm.comp (measurable_update x)) δ M hδ (fun t => hfb _)) hQi (ae_of_all _ fun x => ?_)
        have hc := f6_c_bds B μ f i δ M hf' x
        have hA := (f6_ent_le (tz B μ z i) (fun t => f (Function.update x i t)) (hfm.comp (measurable_update x)) δ M hδ (fun t => hfb _)
          (f6c B μ f i x) (by linarith [hc.1])).1
        refine hA.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun t => ?_)))
        simp only [f6P, f6_c_update]
    _ = _ := f6_resample_real (fun j => tz B μ z j) i _ hPm (2 * M * f6L δ M + M)
        (f6_P_bds B μ f i δ M hf')

omit hμ in
lemma f6_nuz_meas [∀ j, IsProbabilityMeasure (μ j)] (H : Ez n N → (Fin n → Sphere N) → ℝ)
    (hH : Measurable (fun p : Ez n N × (Fin n → Sphere N) => H p.1 p.2)) :
    Measurable (fun z => ∫ x, H z x ∂(nuz B μ z)) := by
  have e : (fun z => ∫ x, H z x ∂(nuz B μ z)) = fun z =>
      (∫ x, Real.exp ⟪z, yv B x⟫ * H z x ∂(Measure.pi μ)) / ∫ x, Real.exp ⟪z, yv B x⟫ ∂(Measure.pi μ) := by
    funext z; unfold nuz; exact f6_tilt_int _ _ (f6_inner_meas' B z) _
  rw [e]
  refine Measurable.div ?_ ?_
  · exact (StronglyMeasurable.integral_prod_right'
      (f := fun p : Ez n N × (Fin n → Sphere N) => Real.exp ⟪p.1, yv B p.2⟫ * H p.1 p.2)
      ((Real.measurable_exp.comp (f6_inner_meas B)).mul hH).stronglyMeasurable).measurable
  · exact (StronglyMeasurable.integral_prod_right'
      (f := fun p : Ez n N × (Fin n → Sphere N) => Real.exp ⟪p.1, yv B p.2⟫)
      ((Real.measurable_exp.comp (f6_inner_meas B))).stronglyMeasurable).measurable

lemma f6_tz_meas (g : (Ez n N × (Fin n → Sphere N)) → Sphere N → ℝ)
    (hg : Measurable (fun q : (Ez n N × (Fin n → Sphere N)) × Sphere N => g q.1 q.2)) :
    Measurable (fun p : Ez n N × (Fin n → Sphere N) => ∫ t, g p t ∂(tz B μ p.1 i)) := by
  have e : (fun p : Ez n N × (Fin n → Sphere N) => ∫ t, g p t ∂(tz B μ p.1 i)) = fun p =>
      (∫ t, Real.exp (dot (wv B p.1 i) t.val) * g p t ∂(μ i)) /
        ∫ t, Real.exp (dot (wv B p.1 i) t.val) ∂(μ i) := by
    funext p; unfold tz; exact f6_tilt_int _ _ (f6_dot_meas _) _
  rw [e]
  have hw : Measurable (fun q : (Ez n N × (Fin n → Sphere N)) × Sphere N => dot (wv B q.1.1 i) q.2.val) := by
    unfold dot wv; fun_prop
  refine Measurable.div ?_ ?_
  · exact (StronglyMeasurable.integral_prod_right'
      (f := fun q : (Ez n N × (Fin n → Sphere N)) × Sphere N =>
        Real.exp (dot (wv B q.1.1 i) q.2.val) * g q.1 q.2)
      ((Real.measurable_exp.comp hw).mul hg).stronglyMeasurable).measurable
  · exact (StronglyMeasurable.integral_prod_right'
      (f := fun q : (Ez n N × (Fin n → Sphere N)) × Sphere N => Real.exp (dot (wv B q.1.1 i) q.2.val))
      ((Real.measurable_exp.comp hw)).stronglyMeasurable).measurable

lemma f6_G_meas (hfm : Measurable f) : Measurable (fun p : Ez n N × (Fin n → Sphere N) =>
    ent (tz B μ p.1 i) (fun t => f (Function.update p.2 i t))) := by
  unfold ent
  have hu : Measurable (fun q : (Ez n N × (Fin n → Sphere N)) × Sphere N => f (Function.update q.1.2 i q.2)) :=
    hfm.comp ((measurable_update' (a := i)).comp (measurable_fst.snd.prodMk measurable_snd))
  have h1 := f6_tz_meas B μ i (fun p t => f (Function.update p.2 i t) * Real.log (f (Function.update p.2 i t)))
    (hu.mul (Real.measurable_log.comp hu))
  have h2 := f6_tz_meas B μ i (fun p t => f (Function.update p.2 i t)) hu
  exact h1.sub (h2.mul (Real.measurable_log.comp h2))

end F6main

section F6fin
variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

theorem ent_conc' (f : (Fin n → Sphere N) → ℝ) (δ M : ℝ) (hf : Bdd f δ M) (i : Fin n) :
    Integrable (fun z => ∫ x, ent (tz B μ z i) (fun t => f (Function.update x i t)) ∂(nuz B μ z))
      (piz B μ) ∧
    ∫ z, (∫ x, ent (tz B μ z i) (fun t => f (Function.update x i t)) ∂(nuz B μ z)) ∂(piz B μ) ≤
      ∫ x, ent (conditionalLaw μ (Vint B) x i) (fun t => f (Function.update x i t)) ∂(nu B μ) := by
  have hf' := hf
  obtain ⟨hfm, hδ, hfb⟩ := hf
  have := piz_prob' B μ
  have hnz : ∀ z, IsProbabilityMeasure (nuz B μ z) := fun z => by rw [nuz_eq_pi']; infer_instance
  have hG := f6_nuz_meas B μ (fun z x => ent (tz B μ z i) (fun t => f (Function.update x i t)))
    (f6_G_meas B μ f i hfm)
  have hG' : Integrable (fun z => ∫ x, ent (tz B μ z i) (fun t => f (Function.update x i t)) ∂(nuz B μ z))
      (piz B μ) := by
    refine f6_int_bdd _ _ hG (2 * (M * f6L δ M)) (fun z => ?_)
    have := norm_integral_le_of_norm_le_const (μ := nuz B μ z) (C := 2 * (M * f6L δ M))
      (f := fun x => ent (tz B μ z i) (fun t => f (Function.update x i t)))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact f6_ent_bd _ _ (hfm.comp (measurable_update x)) δ M hδ (fun t => hfb _))
    simpa using this
  have hP := f6_nuz_meas B μ (fun _ x => f6P B μ f i x) ((f6_P_meas B μ f i hfm).comp measurable_snd)
  have hP' : Integrable (fun z => ∫ x, f6P B μ f i x ∂(nuz B μ z)) (piz B μ) := by
    refine f6_int_bdd _ _ hP (2 * M * f6L δ M + M) (fun z => ?_)
    have := norm_integral_le_of_norm_le_const (μ := nuz B μ z) (C := 2 * M * f6L δ M + M)
      (f := fun x => f6P B μ f i x)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact f6_P_abs B μ f i δ M hf' x)
    simpa using this
  refine ⟨hG', ?_⟩
  calc _ ≤ ∫ z, ∫ x, f6P B μ f i x ∂(nuz B μ z) ∂(piz B μ) :=
        integral_mono hG' hP' (fun z => f6_z_side B μ f i δ M hf' z)
    _ = ∫ x, f6P B μ f i x ∂(nu B μ) :=
        (nu_mix' B μ _ (f6_P_meas B μ f i hfm) _ (f6_P_abs B μ f i δ M hf')).symm
    _ = _ := f6_nu_side B μ f i δ M hf'

end F6fin

end TFIMPhaseDiagram.Classical.A13

end
end

section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace
noncomputable section

namespace TFIMPhaseDiagram.Classical.A13
open TFIMPhaseDiagram.Classical

variable {n N : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → Measure (Sphere N))
  [hμ : ∀ i, IsProbabilityMeasure (μ i)]

theorem lsi_step (lam ρ : ℝ) (hl : 0 ≤ lam) (hr : 0 ≤ ρ) (hκ : lam * ρ < 1) (hlam : OpBd B lam)
    (hρ : CovBd μ ρ) (f : (Fin n → Sphere N) → ℝ) (δ M : ℝ) (hf : Bdd f δ M) :
    ent (piz B μ) (Fz B μ f) ≤ (lam * ρ / (1 - lam * ρ)) * ∫ z, ent (nuz B μ z) f ∂(piz B μ) := by
  have hκ0 : 0 < 1 - lam * ρ := by linarith
  have := piz_prob' B μ
  obtain ⟨hW1, hW2, hW3⟩ := W_calc' B μ
  have hSLC : PhiSobBayes.IsStronglyLogConcave (piz B μ) (1 - lam * ρ) := by
    refine ⟨piz_prob' B μ, Wpot B μ, hW1, hW2, fun z v => ?_, rfl⟩
    rw [hW3]
    have := varz_le' B μ lam ρ hlam hρ z v
    nlinarith
  have hLS := (PhiSobBayes.fact_A_22 (piz B μ) (1 - lam * ρ) hκ0 hSLC).2.1
  obtain ⟨hfm, hδ, hfb⟩ := hf
  have hK : ∀ x, |f x| ≤ M := fun x => by
    rw [abs_le]; constructor <;> linarith [(hfb x).1, (hfb x).2]
  obtain ⟨hFd, hFc, ⟨CF, hCF⟩, -⟩ := F_calc' B μ f hfm M hK
  have hbd := Fz_bds' B μ f δ M ⟨hfm, hδ, hfb⟩
  have hFpos : ∀ z, 0 < Fz B μ f z := fun z => lt_of_lt_of_le hδ (hbd z).1
  set F := Fz B μ f with hFdef
  set G : Ez n N → ℝ := fun z => Real.sqrt (F z) with hGdef
  have hGd : ∀ z, HasFDerivAt G ((1 / (2 * Real.sqrt (F z))) • fderiv ℝ F z) z := by
    intro z
    have h1 := (hFd z).hasFDerivAt
    have h2 := h1.sqrt (hFpos z).ne'
    convert h2 using 1
  have hGfd : fderiv ℝ G = fun z => (1 / (2 * Real.sqrt (F z))) • fderiv ℝ F z :=
    funext fun z => (hGd z).fderiv
  have hFcont : Continuous F := hFd.continuous
  have hGdiff : Differentiable ℝ G := fun z => (hGd z).differentiableAt
  have hGc : Continuous (fderiv ℝ G) := by
    rw [hGfd]
    refine Continuous.smul (f := fun z => 1 / (2 * Real.sqrt (F z))) ?_ hFc
    refine continuous_const.div (continuous_const.mul (Real.continuous_sqrt.comp hFcont)) ?_
    intro z; have := Real.sqrt_pos.2 (hFpos z); positivity
  have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hGb : ∀ z, ‖fderiv ℝ G z‖ ≤ CF / (2 * Real.sqrt δ) := by
    intro z
    rw [hGfd]; simp only
    rw [norm_smul, Real.norm_eq_abs]
    have hs : Real.sqrt δ ≤ Real.sqrt (F z) := Real.sqrt_le_sqrt (hbd z).1
    have hp : 0 < Real.sqrt (F z) := Real.sqrt_pos.2 (hFpos z)
    rw [abs_of_pos (by positivity)]
    have hc : 0 ≤ CF := le_trans (norm_nonneg _) (hCF z)
    calc 1 / (2 * Real.sqrt (F z)) * ‖fderiv ℝ F z‖ ≤ 1 / (2 * Real.sqrt δ) * CF := by
          apply mul_le_mul _ (hCF z) (norm_nonneg _) (by positivity)
          apply one_div_le_one_div_of_le (by positivity); linarith
      _ = CF / (2 * Real.sqrt δ) := by ring
  have hLSI := lsi_extend' (piz B μ) (1 / (1 - lam * ρ)) (by positivity) hLS G hGdiff hGc
    (Real.sqrt δ) (Real.sqrt M) hsd
    (fun z => ⟨Real.sqrt_le_sqrt (hbd z).1, Real.sqrt_le_sqrt (hbd z).2⟩) _ hGb
  have hG2 : (fun z => G z ^ 2) = F := funext fun z => Real.sq_sqrt (hFpos z).le
  rw [hG2] at hLSI
  obtain ⟨hint, -⟩ := ent_chain' B μ f δ M ⟨hfm, hδ, hfb⟩
  
  have hpt : ∀ z, ‖fderiv ℝ G z‖ ^ 2 ≤ (lam * ρ / 2) * ent (nuz B μ z) f := by
    intro z
    have hg := grad_ent' B μ lam ρ hl hr hlam hρ f δ M ⟨hfm, hδ, hfb⟩ z
    rw [hGfd]; simp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hp : 0 < F z := hFpos z
    have hs : Real.sqrt (F z) ^ 2 = F z := Real.sq_sqrt hp.le
    have e1 : (1 / (2 * Real.sqrt (F z))) ^ 2 = 1 / (4 * F z) := by
      rw [div_pow, mul_pow, hs]; norm_num
    rw [e1]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hGint : Integrable (fun z => ‖fderiv ℝ G z‖ ^ 2) (piz B μ) := by
    refine Integrable.of_bound (C := (CF / (2 * Real.sqrt δ)) ^ 2)
      ((hGc.norm.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGb z) 2
  have hmono : ∫ z, ‖fderiv ℝ G z‖ ^ 2 ∂(piz B μ) ≤ (lam * ρ / 2) * ∫ z, ent (nuz B μ z) f ∂(piz B μ) := by
    rw [← integral_const_mul]
    exact integral_mono hGint (hint.const_mul _) hpt
  calc ent (piz B μ) F ≤ 2 * (1 / (1 - lam * ρ)) * ∫ z, ‖fderiv ℝ G z‖ ^ 2 ∂(piz B μ) := hLSI
    _ ≤ 2 * (1 / (1 - lam * ρ)) * ((lam * ρ / 2) * ∫ z, ent (nuz B μ z) f ∂(piz B μ)) := by
        apply mul_le_mul_of_nonneg_left hmono; positivity
    _ = (lam * ρ / (1 - lam * ρ)) * ∫ z, ent (nuz B μ z) f ∂(piz B μ) := by
        field_simp

theorem ate_real (lam ρ : ℝ) (hl : 0 ≤ lam) (hr : 0 ≤ ρ) (hκ : lam * ρ < 1) (hlam : OpBd B lam)
    (hρ : CovBd μ ρ) (f : (Fin n → Sphere N) → ℝ) (δ M : ℝ) (hf : Bdd f δ M) :
    ent (nu B μ) f ≤ (1 / (1 - lam * ρ)) *
      ∑ i, ∫ x, ent (conditionalLaw μ (Vint B) x i) (fun t => f (Function.update x i t)) ∂(nu B μ) := by
  have hκ0 : 0 < 1 - lam * ρ := by linarith
  have := piz_prob' B μ
  obtain ⟨hint, hch⟩ := ent_chain' B μ f δ M hf
  have hL := lsi_step B μ lam ρ hl hr hκ hlam hρ f δ M hf
  have hT : ∫ z, ent (nuz B μ z) f ∂(piz B μ) ≤
      ∑ i, ∫ x, ent (conditionalLaw μ (Vint B) x i) (fun t => f (Function.update x i t)) ∂(nu B μ) := by
    calc ∫ z, ent (nuz B μ z) f ∂(piz B μ)
        ≤ ∫ z, ∑ i, ∫ x, ent (tz B μ z i) (fun t => f (Function.update x i t)) ∂(nuz B μ z) ∂(piz B μ) :=
          integral_mono hint (integrable_finsetSum _ fun i _ => (ent_conc' B μ f δ M hf i).1)
            (fun z => ent_tens' B μ f δ M hf z)
      _ = ∑ i, ∫ z, ∫ x, ent (tz B μ z i) (fun t => f (Function.update x i t)) ∂(nuz B μ z) ∂(piz B μ) :=
          integral_finsetSum _ fun i _ => (ent_conc' B μ f δ M hf i).1
      _ ≤ _ := Finset.sum_le_sum fun i _ => (ent_conc' B μ f δ M hf i).2
  have e : 1 + lam * ρ / (1 - lam * ρ) = 1 / (1 - lam * ρ) := by field_simp; ring
  calc ent (nu B μ) f = ∫ z, ent (nuz B μ z) f ∂(piz B μ) + ent (piz B μ) (Fz B μ f) := hch
    _ ≤ (1 + lam * ρ / (1 - lam * ρ)) * ∫ z, ent (nuz B μ z) f ∂(piz B μ) := by linarith
    _ = (1 / (1 - lam * ρ)) * ∫ z, ent (nuz B μ z) f ∂(piz B μ) := by rw [e]
    _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)

end TFIMPhaseDiagram.Classical.A13

namespace TFIMPhaseDiagram.Classical
open A13

theorem theorem_13_ate' (n N : ℕ) (hn : 0 < n) (hN : 0 < N)
    (μ : Fin n → Measure (Sphere N)) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.PosSemidef)
    (ρ : ℝ) (hsemi : ∀ i (w : EuclideanSpace ℝ (Fin N)),
      sphereCovNorm (tilt (μ i) (fun x => dot w x.val)) ≤ ρ)
    (hsub : realOpNorm J * ρ < 1) :
    ATE (tilt (Measure.pi μ) (sphereInteraction J)) (1 / (1 - realOpNorm J * ρ)) := by
  obtain ⟨B, hJB, hop⟩ := constr' J hJ
  have hr : 0 ≤ ρ := rho_nonneg' μ hN ρ hsemi hn
  have hl : 0 ≤ realOpNorm J := lam_nonneg' J
  have hκ0 : 0 < 1 - realOpNorm J * ρ := by linarith
  have hnu : tilt (Measure.pi μ) (sphereInteraction J) = nu B μ := by
    unfold nu Vint; rw [hJB]
  rw [hnu]
  have := nu_prob' B μ
  obtain ⟨BV, hBV⟩ := Vint_bdd' B (N := N)
  apply ate_of_bdd' (nu B μ) _ (by positivity)
  intro f hf δ M hδ hfb
  rw [entropy_eq' (nu B μ) f hf δ M hδ hfb]
  have hc : ∀ i, conditionalEntropy (nu B μ) f i = ENNReal.ofReal (∫ x, ent (conditionalLaw μ (Vint B) x i)
      (fun t => f (Function.update x i t)) ∂(nu B μ)) :=
    fun i => condEnt_eq' μ (Vint B) (Vint_meas' B) BV hBV f hf δ M hδ hfb i
  simp_rw [hc]
  have hnn : ∀ i, 0 ≤ ∫ x, ent (conditionalLaw μ (Vint B) x i) (fun t => f (Function.update x i t)) ∂(nu B μ) := by
    intro i
    refine integral_nonneg fun x => ?_
    have := cond_prob' B μ x i
    exact ent_nonneg' _ _ (hf.comp (measurable_update x)) δ M hδ (fun t => hfb _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (ate_real B μ _ ρ hl hr hsub hop hsemi f δ M ⟨hf, hδ, hfb⟩)

end TFIMPhaseDiagram.Classical

end
end

open MeasureTheory ProbabilityTheory TFIMPhaseDiagram.Classical in
theorem solution (n N : ℕ) (hn : 0 < n) (hN : 0 < N)
    (μ : Fin n → Measure (Sphere N)) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.PosSemidef)
    (ρ : ℝ) (hsemi : ∀ i (w : EuclideanSpace ℝ (Fin N)),
      sphereCovNorm (tilt (μ i) (fun x => dot w x.val)) ≤ ρ)
    (hsub : realOpNorm J * ρ < 1) :
    ATE (tilt (Measure.pi μ) (sphereInteraction J)) (1 / (1 - realOpNorm J * ρ)) :=
  TFIMPhaseDiagram.Classical.theorem_13_ate' n N hn hN μ hμ J hJ ρ hsemi hsub
