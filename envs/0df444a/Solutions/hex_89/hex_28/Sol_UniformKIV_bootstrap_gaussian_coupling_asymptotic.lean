-- Prove2me | solution 1 for UniformKIV.bootstrap_gaussian_coupling_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:20:46.2785+00:00
-- url     : https://prove2.me/submissions/ab7c702e-d774-4c6d-8b2c-1ec63dcb3daf

import Theorems.hex_72.hex_59.Thm_UniformKIV_U_bounded
import Theorems.hex_f2.hex_57.Thm_UniformKIV_posTrace_cov_le
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

import Theorems.hex_f4.hex_2d.Thm_UniformKIV_bootstrap_hilbert_coupling
import Theorems.hex_4b.hex_07.Thm_UniformKIV_localWidth_Sigma_asymptotic
import Theorems.hex_e9.hex_5e.Thm_UniformKIV_U_norm_asymptotic
import Theorems.hex_f1.hex_8f.Thm_UniformKIV_localWidth_polyDecay
import Theorems.hex_c4.hex_49.Thm_UniformKIV_cov_op_upper_asymptotic
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory Filter

namespace UniformKIV.D1

open UniformKIV

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma isUnit_add_smul (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {c : ℝ} (hc : 0 < c) :
    IsUnit (A + c • (1 : E →L[ℝ] E)) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := c.toNNReal)
    (Real.toNNReal_pos.2 hc) ?_
  intro x
  have h1 : ⟪(A + c • (1 : E →L[ℝ] E)) x, x⟫_ℝ = ⟪A x, x⟫_ℝ + c * ‖x‖ ^ 2 := by
    simp [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  rw [h1, Real.norm_eq_abs, abs_of_nonneg (by have := hpos x; positivity)]
  rw [Real.coe_toNNReal _ hc.le]
  nlinarith [hpos x]

lemma inverse_apply_cancel {A : E →L[ℝ] E} (hu : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  have : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel A hu
  simpa using congrArg (fun F : E →L[ℝ] E => F x) this

lemma inverse_apply_of_eq {A : E →L[ℝ] E} (hu : IsUnit A) {x y : E} (h : A y = x) :
    Ring.inverse A x = y := by
  have : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hu
  have := congrArg (fun F : E →L[ℝ] E => F y) this
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
  rw [← h]; exact this

/-- Cauchy–Schwarz for a positive symmetric operator. -/
lemma cs_pos (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (x y : E) :
    ⟪A x, y⟫_ℝ ^ 2 ≤ ⟪A x, x⟫_ℝ * ⟪A y, y⟫_ℝ := by
  have key : ∀ t : ℝ, 0 ≤ ⟪A x, x⟫_ℝ + 2 * t * ⟪A x, y⟫_ℝ + t ^ 2 * ⟪A y, y⟫_ℝ := by
    intro t
    have := hpos (x + t • y)
    have e : ⟪A (x + t • y), x + t • y⟫_ℝ
        = ⟪A x, x⟫_ℝ + 2 * t * ⟪A x, y⟫_ℝ + t ^ 2 * ⟪A y, y⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      rw [hsym y x, real_inner_comm (A x) y]
      ring
    linarith
  set a := ⟪A x, x⟫_ℝ
  set b := ⟪A x, y⟫_ℝ
  set c := ⟪A y, y⟫_ℝ
  have ha : 0 ≤ a := hpos x
  have hc : 0 ≤ c := hpos y
  by_cases hc0 : c = 0
  · have hb : b = 0 := by
      by_contra hb
      have h1 := key (-(a + 1) / (2 * b))
      have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
      rw [hc0, h2] at h1
      linarith
    rw [hb, hc0]; simp
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := key (-b / c)
    have h2 : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp; ring
    rw [h2] at h1
    have h3 : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hcp] at h3
    linarith

end General

section Outer

variable {Ω : Type*} [MeasurableSpace Ω] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma outer_apply (x : F) (y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x : F) (y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : F × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma integrable_outer (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → F} {g : Ω → E}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) {a b : ℝ}
    (hfa : ∀ᵐ o ∂P, ‖f o‖ ≤ a) (hgb : ∀ᵐ o ∂P, ‖g o‖ ≤ b) :
    Integrable (fun o => outer (f o) (g o)) P := by
  have hm : AEStronglyMeasurable (fun o => outer (f o) (g o)) P :=
    continuous_outer.comp_aestronglyMeasurable (hf.prodMk hg)
  refine Integrable.of_bound (C := a * b) hm ?_
  filter_upwards [hfa, hgb] with o h1 h2
  refine (norm_outer_le _ _).trans ?_
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

lemma inner_integral_outer (P : Measure Ω) {f : Ω → F} {g : Ω → E}
    (hint : Integrable (fun o => outer (f o) (g o)) P) (y : F) (x : E) :
    ⟪y, (∫ o, outer (f o) (g o) ∂P) x⟫_ℝ = ∫ o, ⟪y, f o⟫_ℝ * ⟪g o, x⟫_ℝ ∂P := by
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun o => outer (f o) (g o) x) P :=
    (ContinuousLinearMap.apply ℝ F x).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; ext o
  rw [outer_apply, inner_smul_right, mul_comm]

end Outer

section Model

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]

omit [CompleteSpace Hx] [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [CompleteSpace Hz] [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma zSigma_le : zSigma (𝒵 := 𝒵) (𝒳 := 𝒳) ≤ (inferInstance : MeasurableSpace (𝒵 × 𝒳 × ℝ)) :=
  measurable_fst.comap_le

lemma integral_mul_condExp {P : Measure (𝒵 × 𝒳 × ℝ)} [IsFiniteMeasure P]
    {φ f : 𝒵 × 𝒳 × ℝ → ℝ} (hφ : StronglyMeasurable[zSigma] φ)
    (hφf : Integrable (φ * f) P) (hf : Integrable f P) :
    ∫ o, φ o * f o ∂P = ∫ o, φ o * (P[f | zSigma]) o ∂P := by
  have h1 := integral_condExp (μ := P) (f := φ * f) (zSigma_le (𝒳 := 𝒳) (𝒵 := 𝒵))
  rw [← show (∫ o, (φ * f) o ∂P) = ∫ o, φ o * f o ∂P from rfl, ← h1]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hφ hφf hf] with o ho
  simpa using ho

variable (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

lemma psi_aesm (hM : Standing M κx κz σbar) :
    AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1) M.P :=
  (hM.2.1.comp (measurable_fst.comp measurable_snd)).stronglyMeasurable.aestronglyMeasurable

lemma phi_aesm (hM : Standing M κx κz σbar) :
    AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1) M.P :=
  (hM.2.2.1.comp measurable_fst).stronglyMeasurable.aestronglyMeasurable

lemma psi_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖M.ψ o.2.1‖ ≤ κx :=
  Filter.Eventually.of_forall fun o => hM.2.2.2.2.2.2.1 _

lemma phi_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖M.ϕ o.1‖ ≤ κz :=
  Filter.Eventually.of_forall fun o => hM.2.2.2.2.2.2.2.1 _

lemma cme_aesm : AEStronglyMeasurable (cme M) M.P :=
  ((stronglyMeasurable_condExp (m := zSigma) (μ := M.P)
    (f := fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1)).mono (zSigma_le (𝒳 := 𝒳) (𝒵 := 𝒵))).aestronglyMeasurable

lemma cme_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖cme M o‖ ≤ κx :=
  ae_bdd_norm_condExp_of_ae_bdd_norm (psi_bdd M hM)

lemma inner_Sz (hM : Standing M κx κz σbar) (a b : Hz) :
    ⟪a, Sz M b⟫_ℝ = ∫ o, ⟪a, M.ϕ o.1⟫_ℝ * ⟪M.ϕ o.1, b⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (phi_aesm M hM) (phi_aesm M hM)
    (phi_bdd M hM) (phi_bdd M hM)) a b

lemma inner_S (hM : Standing M κx κz σbar) (g : Hz) (x : Hx) :
    ⟪g, S M x⟫_ℝ = ∫ o, ⟪g, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, x⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (phi_aesm M hM) (psi_aesm M hM)
    (phi_bdd M hM) (psi_bdd M hM)) g x

lemma inner_T (hM : Standing M κx κz σbar) (w x : Hx) :
    ⟪w, T M x⟫_ℝ = ∫ o, ⟪w, cme M o⟫_ℝ * ⟪cme M o, x⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (cme_aesm M) (cme_aesm M)
    (cme_bdd M hM) (cme_bdd M hM)) w x

lemma integrable_psi (hM : Standing M κx κz σbar) :
    Integrable (fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1) M.P := by
  have := hM.1
  exact Integrable.of_bound (psi_aesm M hM) κx (psi_bdd M hM)

lemma inner_cme (hM : Standing M κx κz σbar) (f : Hx) :
    (fun o => ⟪f, cme M o⟫_ℝ) =ᵐ[M.P]
      M.P[fun o => ⟪f, M.ψ o.2.1⟫_ℝ | zSigma] := by
  have := (innerSL ℝ f).comp_condExp_comm (m := zSigma) (integrable_psi M hM)
  simpa [Function.comp_def, cme] using this


lemma T_eq_Sz (hM : Standing M κx κz σbar) {w x : Hx} {uw ux : Hz}
    (hw : M.P[fun o => ⟪w, M.ψ o.2.1⟫_ℝ | zSigma] =ᵐ[M.P] fun o => ⟪uw, M.ϕ o.1⟫_ℝ)
    (hx : M.P[fun o => ⟪x, M.ψ o.2.1⟫_ℝ | zSigma] =ᵐ[M.P] fun o => ⟪ux, M.ϕ o.1⟫_ℝ) :
    ⟪w, T M x⟫_ℝ = ⟪uw, Sz M ux⟫_ℝ := by
  rw [inner_T M hM, inner_Sz M hM]
  refine integral_congr_ae ?_
  filter_upwards [(inner_cme M hM w).trans hw, (inner_cme M hM x).trans hx] with o h1 h2
  rw [real_inner_comm x (cme M o), real_inner_comm ux (M.ϕ o.1)]
  rw [h1, h2]

lemma S_eq_Sz (hM : Standing M κx κz σbar) {x : Hx} {ux : Hz}
    (hx : M.P[fun o => ⟪x, M.ψ o.2.1⟫_ℝ | zSigma] =ᵐ[M.P] fun o => ⟪ux, M.ϕ o.1⟫_ℝ) :
    S M x = Sz M ux := by
  have := hM.1
  refine ext_inner_left ℝ fun g => ?_
  rw [inner_S M hM, inner_Sz M hM]
  have hφm : Measurable fun z : 𝒵 => ⟪g, M.ϕ z⟫_ℝ := (measurable_const.inner hM.2.2.1)
  have hφ : StronglyMeasurable[zSigma] (fun o : 𝒵 × 𝒳 × ℝ => ⟪g, M.ϕ o.1⟫_ℝ) :=
    (hφm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hfm : AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪x, M.ψ o.2.1⟫_ℝ) M.P :=
    ((measurable_const.inner hM.2.1).comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
  have hφm' : AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪g, M.ϕ o.1⟫_ℝ) M.P :=
    (hφm.comp measurable_fst).aestronglyMeasurable
  have hf : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪x, M.ψ o.2.1⟫_ℝ) M.P := by
    refine Integrable.of_bound hfm (‖x‖ * κx) (Filter.Eventually.of_forall fun o => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hφf : Integrable ((fun o : 𝒵 × 𝒳 × ℝ => ⟪g, M.ϕ o.1⟫_ℝ) *
      fun o : 𝒵 × 𝒳 × ℝ => ⟪x, M.ψ o.2.1⟫_ℝ) M.P := by
    refine Integrable.of_bound (hφm'.mul hfm) (‖g‖ * κz * (‖x‖ * κx))
      (Filter.Eventually.of_forall fun o => ?_)
    simp only [Pi.mul_apply, norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by have := hM.2.2.2.2.1; positivity)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _)
        (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.1 _)
        (norm_nonneg _))
  have e1 : ∫ o, ⟪g, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, x⟫_ℝ ∂M.P
      = ∫ o, ⟪g, M.ϕ o.1⟫_ℝ * ⟪x, M.ψ o.2.1⟫_ℝ ∂M.P := by
    congr 1; ext o; rw [real_inner_comm x (M.ψ o.2.1)]
  rw [e1, integral_mul_condExp hφ hφf hf]
  refine integral_congr_ae ?_
  filter_upwards [hx] with o ho
  rw [ho, real_inner_comm ux]

end Model

section Ops

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
include hM

lemma Sz_sym (a b : Hz) : ⟪Sz M a, b⟫_ℝ = ⟪a, Sz M b⟫_ℝ := by
  rw [real_inner_comm, inner_Sz M hM, inner_Sz M hM]
  congr 1; ext o; rw [real_inner_comm b, real_inner_comm a]; ring

lemma Sz_pos (a : Hz) : 0 ≤ ⟪Sz M a, a⟫_ℝ := by
  rw [Sz_sym M hM, inner_Sz M hM]
  refine integral_nonneg fun o => ?_
  simp only [Pi.zero_apply]
  rw [real_inner_comm (M.ϕ o.1) a]; exact mul_self_nonneg _

lemma T_sym (a b : Hx) : ⟪T M a, b⟫_ℝ = ⟪a, T M b⟫_ℝ := by
  rw [real_inner_comm, inner_T M hM, inner_T M hM]
  congr 1; ext o; rw [real_inner_comm b, real_inner_comm a]; ring

lemma T_pos (a : Hx) : 0 ≤ ⟪T M a, a⟫_ℝ := by
  rw [T_sym M hM, inner_T M hM]
  refine integral_nonneg fun o => ?_
  simp only [Pi.zero_apply]
  rw [real_inner_comm (cme M o) a]; exact mul_self_nonneg _

variable {μ : ℝ} (hμ : 0 < μ)
include hμ

lemma Rz_unit : IsUnit (Sz M + μ • (1 : Hz →L[ℝ] Hz)) := isUnit_add_smul _ (Sz_pos M hM) hμ

lemma Sz_Rz (a : Hz) : Sz M (Rz M μ a) = a - μ • Rz M μ a := by
  have h := inverse_apply_cancel (Rz_unit M hM hμ) a
  rw [eq_sub_iff_add_eq]
  simpa [Rz] using h

lemma Rz_Sz (a : Hz) : Rz M μ (Sz M a) = a - μ • Rz M μ a := by
  have hu := Rz_unit M hM hμ
  unfold Rz
  refine inverse_apply_of_eq hu ?_
  have h := inverse_apply_cancel hu a
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, map_sub, map_smul] at h ⊢
  rw [h]; abel

lemma Rz_sym (a b : Hz) : ⟪Rz M μ a, b⟫_ℝ = ⟪a, Rz M μ b⟫_ℝ := by
  have hu := Rz_unit M hM hμ
  have ha := inverse_apply_cancel hu a
  have hb := inverse_apply_cancel hu b
  unfold Rz
  set a' := Ring.inverse (Sz M + μ • (1 : Hz →L[ℝ] Hz)) a
  set b' := Ring.inverse (Sz M + μ • (1 : Hz →L[ℝ] Hz)) b
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [Sz_sym M hM]

lemma Rz_pos (a : Hz) : 0 ≤ ⟪Rz M μ a, a⟫_ℝ := by
  have hu := Rz_unit M hM hμ
  have ha := inverse_apply_cancel hu a
  unfold Rz
  set a' := Ring.inverse (Sz M + μ • (1 : Hz →L[ℝ] Hz)) a
  conv_rhs => rw [← ha]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right]
  have h1 := Sz_pos M hM a'
  rw [real_inner_comm] at h1
  have h2 : 0 ≤ ⟪a', a'⟫_ℝ := real_inner_self_nonneg
  positivity


lemma Tmu_inner (w x : Hx) : ⟪w, Tmu M μ x⟫_ℝ = ⟪S M w, Rz M μ (S M x)⟫_ℝ := by
  unfold Tmu Sstar
  simp [ContinuousLinearMap.adjoint_inner_right]

lemma Tmu_sym (a b : Hx) : ⟪Tmu M μ a, b⟫_ℝ = ⟪a, Tmu M μ b⟫_ℝ := by
  rw [real_inner_comm, Tmu_inner M hM hμ, Tmu_inner M hM hμ, ← Rz_sym M hM hμ, real_inner_comm]

lemma Tmu_pos (a : Hx) : 0 ≤ ⟪Tmu M μ a, a⟫_ℝ := by
  rw [real_inner_comm, Tmu_inner M hM hμ, real_inner_comm]
  exact Rz_pos M hM hμ _



/-- `⟪R y, S_z R y⟫ ≤ ⟪R y, y⟫` since `S_z R = I - μ R`. -/
lemma Rz_quad_le (y : Hz) : ⟪Rz M μ y, Sz M (Rz M μ y)⟫_ℝ ≤ ⟪Rz M μ y, y⟫_ℝ := by
  rw [Sz_Rz M hM hμ, inner_sub_right, inner_smul_right]
  have : 0 ≤ ⟪Rz M μ y, Rz M μ y⟫_ℝ := real_inner_self_nonneg
  nlinarith

/-- `μ ‖R y‖² ≤ ⟪R y, y⟫`. -/
lemma Rz_norm_sq (y : Hz) : μ * ‖Rz M μ y‖ ^ 2 ≤ ⟪Rz M μ y, y⟫_ℝ := by
  have h : (Sz M + μ • (1 : Hz →L[ℝ] Hz)) (Rz M μ y) = y :=
    inverse_apply_cancel (Rz_unit M hM hμ) y
  have h1 := Sz_pos M hM (Rz M μ y)
  have e : ⟪Rz M μ y, (Sz M + μ • (1 : Hz →L[ℝ] Hz)) (Rz M μ y)⟫_ℝ =
      ⟪Sz M (Rz M μ y), Rz M μ y⟫_ℝ + μ * ‖Rz M μ y‖ ^ 2 := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm]
  rw [h] at e
  linarith

/-- Projected bias: `⟪S d, R S d⟫ ≤ κx² ‖d‖²`. -/
lemma proj_bias_le (d : Hx) : ⟪S M d, Rz M μ (S M d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2 := by
  have := hM.1
  set y := Rz M μ (S M d)
  have hA : ⟪y, S M d⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ ∂M.P := inner_S M hM y d
  have hQ : ⟪y, Sz M y⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM y y]; congr 1; funext o; rw [real_inner_comm (M.ϕ o.1) y, sq]
  have hle : ⟪y, Sz M y⟫_ℝ ≤ ⟪y, S M d⟫_ℝ := Rz_quad_le M hM hμ (S M d)
  have hm1 : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ) :=
    (measurable_const.inner hM.2.2.1).comp measurable_fst
  have hm2 : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, d⟫_ℝ) :=
    (hM.2.1.inner measurable_const).comp (measurable_fst.comp measurable_snd)
  have hb1 : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪y, M.ϕ o.1⟫_ℝ| ≤ ‖y‖ * κz := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hb2 : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪M.ψ o.2.1, d⟫_ℝ| ≤ κx * ‖d‖ := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hb22 : ∀ o : 𝒵 × 𝒳 × ℝ, ⟪M.ψ o.2.1, d⟫_ℝ ^ 2 ≤ (κx * ‖d‖) ^ 2 := fun o => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb2 o) 2
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ o, |f o| ≤ C) →
      Integrable f M.P := by
    intro f hf C hb
    refine Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall ?_)
    intro o; rw [Real.norm_eq_abs]; exact hb o
  have iab : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ) M.P := by
    refine intb _ (hm1.mul hm2) (‖y‖ * κz * (κx * ‖d‖)) fun o => ?_
    rw [abs_mul]
    exact mul_le_mul (hb1 o) (hb2 o) (abs_nonneg _) ((abs_nonneg _).trans (hb1 o))
  have ia2 : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ ^ 2) M.P := by
    refine intb _ (hm1.pow_const 2) ((‖y‖ * κz) ^ 2) fun o => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb1 o) 2
  have ib2 : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, d⟫_ℝ ^ 2) M.P := by
    refine intb _ (hm2.pow_const 2) ((κx * ‖d‖) ^ 2) fun o => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb2 o) 2
  have h2ab : ∫ o, 2 * (⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ) ∂M.P ≤
      ∫ o, (⟪y, M.ϕ o.1⟫_ℝ ^ 2 + ⟪M.ψ o.2.1, d⟫_ℝ ^ 2) ∂M.P :=
    integral_mono (iab.const_mul 2) (ia2.add ib2) fun o => by
      nlinarith [sq_nonneg (⟪y, M.ϕ o.1⟫_ℝ - ⟪M.ψ o.2.1, d⟫_ℝ)]
  have hb2i : ∫ o, ⟪M.ψ o.2.1, d⟫_ℝ ^ 2 ∂M.P ≤ (κx * ‖d‖) ^ 2 := by
    have := integral_mono ib2 (integrable_const ((κx * ‖d‖) ^ 2)) hb22
    simpa [integral_const, probReal_univ] using this
  rw [integral_const_mul, integral_add ia2 ib2, ← hA, ← hQ] at h2ab
  rw [real_inner_comm]
  nlinarith

variable {lam : ℝ} (hlam : 0 < lam)
include hlam

lemma Tml_unit : IsUnit (Tml M μ lam) := isUnit_add_smul _ (Tmu_pos M hM hμ) hlam

lemma Tml_inv (x : Hx) : Tml M μ lam (TmlInv M μ lam x) = x :=
  inverse_apply_cancel (Tml_unit M hM hμ hlam) x

lemma TmlInv_sym (a b : Hx) : ⟪TmlInv M μ lam a, b⟫_ℝ = ⟪a, TmlInv M μ lam b⟫_ℝ := by
  have ha := Tml_inv M hM hμ hlam a
  have hb := Tml_inv M hM hμ hlam b
  set a' := TmlInv M μ lam a
  set b' := TmlInv M μ lam b
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  simp only [Tml, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [Tmu_sym M hM hμ]

/-- `λ ‖g‖² ≤ ⟪g, h⟫` for `g = T_{μ,λ}^{-1} h`. -/
lemma TmlInv_coercive (h : Hx) :
    lam * ‖TmlInv M μ lam h‖ ^ 2 + ⟪Tmu M μ (TmlInv M μ lam h), TmlInv M μ lam h⟫_ℝ =
      ⟪TmlInv M μ lam h, h⟫_ℝ := by
  have hh := Tml_inv M hM hμ hlam h
  set g := TmlInv M μ lam h
  conv_rhs => rw [← hh]
  simp only [Tml, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm]; ring

lemma TmlInv_norm (h : Hx) : ‖TmlInv M μ lam h‖ ≤ ‖h‖ / lam := by
  have e := TmlInv_coercive M hM hμ hlam h
  have hp := Tmu_pos M hM hμ (TmlInv M μ lam h)
  have hcs := real_inner_le_norm (TmlInv M μ lam h) h
  rw [le_div_iff₀ hlam]
  set t := ‖TmlInv M μ lam h‖
  have ht : 0 ≤ t := norm_nonneg _
  by_cases ht0 : t = 0
  · rw [ht0, zero_mul]; exact norm_nonneg _
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    nlinarith

/-- `⟪q, S_z q⟫ ≤ ‖h‖²/λ` for `q = R S T_{μ,λ}^{-1} h`. -/
lemma quad_q (h : Hx) :
    ⟪Rz M μ (S M (TmlInv M μ lam h)), Sz M (Rz M μ (S M (TmlInv M μ lam h)))⟫_ℝ ≤
      ‖h‖ ^ 2 / lam := by
  set g := TmlInv M μ lam h
  have h1 := Rz_quad_le M hM hμ (S M g)
  have h2 : ⟪Rz M μ (S M g), S M g⟫_ℝ = ⟪Tmu M μ g, g⟫_ℝ := by
    rw [real_inner_comm, Tmu_sym M hM hμ, Tmu_inner M hM hμ]
  have e := TmlInv_coercive M hM hμ hlam h
  have hcs := real_inner_le_norm g h
  have hn := TmlInv_norm M hM hμ hlam h
  have hg0 : 0 ≤ ‖g‖ := norm_nonneg _
  have : ‖g‖ * ‖h‖ ≤ ‖h‖ ^ 2 / lam := by
    calc ‖g‖ * ‖h‖ ≤ ‖h‖ / lam * ‖h‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ = ‖h‖ ^ 2 / lam := by ring
  nlinarith [sq_nonneg ‖g‖]



/-- Pointwise expansion of `⟪U(o), h⟫`. -/
lemma U_inner (h : Hx) (o : 𝒵 × 𝒳 × ℝ) :
    ⟪U M μ lam o, h⟫_ℝ =
      (⟪M.ψ o.2.1, M.h0 - hml M μ lam⟫_ℝ * ⟪M.ϕ o.1, Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ -
        ⟪S M (M.h0 - hml M μ lam), Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ) +
      (⟪M.ψ o.2.1, TmlInv M μ lam h⟫_ℝ * ⟪M.ϕ o.1, Rz M μ (S M (M.h0 - hml M μ lam))⟫_ℝ -
        ⟪Rz M μ (S M (M.h0 - hml M μ lam)), S M (TmlInv M μ lam h)⟫_ℝ) +
      (⟪Sz M (Rz M μ (S M (M.h0 - hml M μ lam))), Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ -
        ⟪M.ϕ o.1, Rz M μ (S M (M.h0 - hml M μ lam))⟫_ℝ *
          ⟪M.ϕ o.1, Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ) +
      resid M o * ⟪M.ϕ o.1, Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ := by
  set d := M.h0 - hml M μ lam
  set g := TmlInv M μ lam h
  have hR := Rz_sym M hM hμ
  have t1 : ⟪(Sstar M ∘L Rz M μ ∘L (outer (M.ϕ o.1) (M.ψ o.2.1) - S M)) d, g⟫_ℝ =
      ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, Rz M μ (S M g)⟫_ℝ - ⟪S M d, Rz M μ (S M g)⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, Sstar, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.sub_apply]
    rw [hR, inner_sub_left, outer_apply, inner_smul_left, RCLike.conj_to_real]
  have t2 : ⟪ContinuousLinearMap.adjoint
      (Sstar M ∘L Rz M μ ∘L (outer (M.ϕ o.1) (M.ψ o.2.1) - S M)) d, g⟫_ℝ =
      ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ - ⟪Rz M μ (S M d), S M g⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearMap.comp_apply, Sstar, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.sub_apply]
    rw [← hR, inner_sub_right, outer_apply, inner_smul_right, real_inner_comm (M.ϕ o.1)]
  have t3 : ⟪(Sstar M ∘L Rz M μ ∘L (Sz M - outer (M.ϕ o.1) (M.ϕ o.1)) ∘L Rz M μ ∘L S M) d, g⟫_ℝ =
      ⟪Sz M (Rz M μ (S M d)), Rz M μ (S M g)⟫_ℝ -
        ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ * ⟪M.ϕ o.1, Rz M μ (S M g)⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, Sstar, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.sub_apply]
    rw [hR, inner_sub_left, outer_apply, inner_smul_left, RCLike.conj_to_real]
  have t4 : ⟪Sstar M (Rz M μ (resid M o • M.ϕ o.1)), g⟫_ℝ =
      resid M o * ⟪M.ϕ o.1, Rz M μ (S M g)⟫_ℝ := by
    rw [Sstar, ContinuousLinearMap.adjoint_inner_left, hR, inner_smul_left, RCLike.conj_to_real]
  have hU : U M μ lam o = TmlInv M μ lam
      (((Sstar M ∘L Rz M μ ∘L (outer (M.ϕ o.1) (M.ψ o.2.1) - S M)) +
        ContinuousLinearMap.adjoint (Sstar M ∘L Rz M μ ∘L (outer (M.ϕ o.1) (M.ψ o.2.1) - S M)) +
        (Sstar M ∘L Rz M μ ∘L (Sz M - outer (M.ϕ o.1) (M.ϕ o.1)) ∘L Rz M μ ∘L S M)) d) +
      TmlInv M μ lam (Sstar M (Rz M μ (resid M o • M.ϕ o.1))) := rfl
  rw [hU, inner_add_left, TmlInv_sym M hM hμ hlam, TmlInv_sym M hM hμ hlam,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_left, inner_add_left,
    t1, t2, t3, t4]

end Ops

lemma var_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) :
    ∫ o, (X o - ∫ o', X o' ∂P) ^ 2 ∂P ≤ ∫ o, X o ^ 2 ∂P := by
  have h1 := variance_eq_integral hX.aemeasurable
  have h2 := variance_eq_sub hX
  rw [h1] at h2
  simp only [Pi.pow_apply] at h2
  rw [h2]; nlinarith [sq_nonneg (∫ o, X o ∂P)]



section Core

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
    {μ : ℝ} (hμ : 0 < μ) {lam : ℝ} (hlam : 0 < lam)
include hM hμ hlam

lemma sq_bdd {f : 𝒵 × 𝒳 × ℝ → ℝ} {C : ℝ} (hb : ∀ᵐ o ∂M.P, |f o| ≤ C) :
    ∀ᵐ o ∂M.P, |f o ^ 2| ≤ C ^ 2 := by
  filter_upwards [hb] with o ho
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ho 2

/-- Lemma D.1 (covariance upper bound), operator-norm form with explicit bias terms. -/
lemma cov_core (h : Hx) :
    ⟪h, SigmaU M μ lam h⟫_ℝ ≤ 4 * (‖h‖ ^ 2 / lam) *
      (κx ^ 2 * ‖M.h0 - hml M μ lam‖ ^ 2 + κz ^ 2 * (κx ^ 2 * ‖M.h0 - hml M μ lam‖ ^ 2 / μ) +
        σbar ^ 2 + κx ^ 2 * (κx ^ 2 * ‖M.h0 - hml M μ lam‖ ^ 2) / lam) := by
  haveI := hM.1
  obtain ⟨hUm, aU, haU⟩ := U_bounded M κx κz σbar hM μ lam hμ hlam
  have hint := integrable_outer M.P hUm hUm haU haU
  rw [SigmaU, inner_integral_outer M.P hint h h]
  have hM' := hM
  obtain ⟨_, hψm, hϕm, hκx, hκz, hσ, hψb, hϕb, -, -, hres, -⟩ := hM'
  set d := M.h0 - hml M μ lam with hd
  set g := TmlInv M μ lam h with hg
  set q := Rz M μ (S M g) with hq
  set p := Rz M μ (S M d) with hp
  have mφ : ∀ v : Hz, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, v⟫_ℝ) := fun v =>
    (hϕm.comp measurable_fst).inner measurable_const
  have mψ : ∀ v : Hx, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, v⟫_ℝ) := fun v =>
    (hψm.comp (measurable_fst.comp measurable_snd)).inner measurable_const
  have mres : Measurable (resid M) := by
    show Measurable fun o : 𝒵 × 𝒳 × ℝ => o.2.2 - ⟪M.h0, M.ψ o.2.1⟫_ℝ
    exact (measurable_snd.comp measurable_snd).sub
      (measurable_const.inner (hψm.comp (measurable_fst.comp measurable_snd)))
  have bφ : ∀ (v : Hz), ∀ᵐ o ∂M.P, |⟪M.ϕ o.1, v⟫_ℝ| ≤ κz * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hϕb _) (norm_nonneg _))
  have bψ : ∀ (v : Hx), ∀ᵐ o ∂M.P, |⟪M.ψ o.2.1, v⟫_ℝ| ≤ κx * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hψb _) (norm_nonneg _))
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ᵐ o ∂M.P, |f o| ≤ C) →
      Integrable f M.P := fun f hf C hb =>
    Integrable.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [hb] with o ho; rwa [Real.norm_eq_abs])
  have memb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ᵐ o ∂M.P, |f o| ≤ C) →
      MemLp f 2 M.P := fun f hf C hb =>
    MemLp.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [hb] with o ho; rwa [Real.norm_eq_abs])
  have mulb : ∀ {f1 f2 : 𝒵 × 𝒳 × ℝ → ℝ} {C1 C2 : ℝ}, (∀ᵐ o ∂M.P, |f1 o| ≤ C1) →
      (∀ᵐ o ∂M.P, |f2 o| ≤ C2) → ∀ᵐ o ∂M.P, |f1 o * f2 o| ≤ C1 * C2 := by
    intro f1 f2 C1 C2 h1 h2
    filter_upwards [h1, h2] with o o1 o2
    rw [abs_mul]; exact mul_le_mul o1 o2 (abs_nonneg _) ((abs_nonneg _).trans o1)
  -- the four summands
  set X1 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX1
  set X2 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ with hX2
  set X3 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX3
  set X4 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => resid M o * ⟪M.ϕ o.1, q⟫_ℝ with hX4
  have m1 : Measurable X1 := (mψ d).mul (mφ q)
  have m2 : Measurable X2 := (mψ g).mul (mφ p)
  have m3 : Measurable X3 := (mφ p).mul (mφ q)
  have m4 : Measurable X4 := mres.mul (mφ q)
  have b1 : ∀ᵐ o ∂M.P, |X1 o| ≤ κx * ‖d‖ * (κz * ‖q‖) := mulb (bψ d) (bφ q)
  have b2 : ∀ᵐ o ∂M.P, |X2 o| ≤ κx * ‖g‖ * (κz * ‖p‖) := mulb (bψ g) (bφ p)
  have b3 : ∀ᵐ o ∂M.P, |X3 o| ≤ κz * ‖p‖ * (κz * ‖q‖) := mulb (bφ p) (bφ q)
  have b4 : ∀ᵐ o ∂M.P, |X4 o| ≤ σbar * (κz * ‖q‖) := mulb hres (bφ q)
  have hc1 : ⟪S M d, q⟫_ℝ = ∫ o, X1 o ∂M.P := by
    rw [real_inner_comm, inner_S M hM q d]
    congr 1; funext o; rw [hX1]; simp only; rw [real_inner_comm q (M.ϕ o.1)]; ring
  have hc2 : ⟪p, S M g⟫_ℝ = ∫ o, X2 o ∂M.P := by
    rw [inner_S M hM p g]
    congr 1; funext o; rw [hX2]; simp only; rw [real_inner_comm p (M.ϕ o.1)]; ring
  have hc3 : ⟪Sz M p, q⟫_ℝ = ∫ o, X3 o ∂M.P := by
    rw [Sz_sym M hM, inner_Sz M hM p q]
    congr 1; funext o; rw [hX3]; simp only; rw [real_inner_comm p (M.ϕ o.1)]
  have hQ : ⟪q, Sz M q⟫_ℝ = ∫ o, ⟪M.ϕ o.1, q⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM q q]
    congr 1; funext o; rw [real_inner_comm q (M.ϕ o.1), sq]
  have hP : ⟪p, Sz M p⟫_ℝ = ∫ o, ⟪M.ϕ o.1, p⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM p p]
    congr 1; funext o; rw [real_inner_comm p (M.ϕ o.1), sq]
  -- pointwise bound
  have hpt : ∀ o, ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ ≤
      4 * ((X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
        (X3 o - ∫ o, X3 o ∂M.P) ^ 2 + X4 o ^ 2) := by
    intro o
    rw [real_inner_comm (U M μ lam o) h, U_inner M hM hμ hlam h o, ← hc1, ← hc2, ← hc3]
    simp only [hX1, hX2, hX3, hX4]
    set A := ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ - ⟪S M d, q⟫_ℝ
    set B := ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ - ⟪p, S M g⟫_ℝ
    set Cc := ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ - ⟪Sz M p, q⟫_ℝ
    set D := resid M o * ⟪M.ϕ o.1, q⟫_ℝ
    have : ⟪Sz M p, q⟫_ℝ - ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ = -Cc := by simp only [Cc]; ring
    rw [this]
    nlinarith [sq_nonneg (A - B), sq_nonneg (A + Cc), sq_nonneg (A - D), sq_nonneg (B + Cc),
      sq_nonneg (B - D), sq_nonneg (Cc + D)]
  have hnn : ∀ o, 0 ≤ ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ := fun o => by
    rw [real_inner_comm h]; exact mul_self_nonneg _
  -- integrability of the dominating terms
  have iv : ∀ (X : 𝒵 × 𝒳 × ℝ → ℝ), Measurable X → ∀ C, (∀ᵐ o ∂M.P, |X o| ≤ C) →
      Integrable (fun o => (X o - ∫ o, X o ∂M.P) ^ 2) M.P := by
    intro X hX C hb
    refine intb _ ((hX.sub measurable_const).pow_const 2) ((C + |∫ o, X o ∂M.P|) ^ 2) ?_
    refine sq_bdd M hM hμ hlam ?_
    filter_upwards [hb] with o ho
    exact (abs_sub _ _).trans (by linarith)
  have i1 := iv X1 m1 _ b1
  have i2 := iv X2 m2 _ b2
  have i3 := iv X3 m3 _ b3
  have i4 : Integrable (fun o => X4 o ^ 2) M.P := intb _ (m4.pow_const 2) _ (sq_bdd M hM hμ hlam b4)
  have i12 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2)
      M.P := i1.add i2
  have i123 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
      (X3 o - ∫ o, X3 o ∂M.P) ^ 2) M.P := i12.add i3
  have iS : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
      (X3 o - ∫ o, X3 o ∂M.P) ^ 2 + X4 o ^ 2) M.P := i123.add i4
  have hmain := integral_mono_of_nonneg (Filter.Eventually.of_forall hnn)
    (iS.const_mul 4) (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3,
    integral_add i1 i2] at hmain
  -- variance bounds
  have v1 := var_le M.P X1 (memb _ m1 _ b1)
  have v2 := var_le M.P X2 (memb _ m2 _ b2)
  have v3 := var_le M.P X3 (memb _ m3 _ b3)
  -- second-moment bounds
  have iq : Integrable (fun o => ⟪M.ϕ o.1, q⟫_ℝ ^ 2) M.P :=
    intb _ ((mφ q).pow_const 2) _ (sq_bdd M hM hμ hlam (bφ q))
  have ip : Integrable (fun o => ⟪M.ϕ o.1, p⟫_ℝ ^ 2) M.P :=
    intb _ ((mφ p).pow_const 2) _ (sq_bdd M hM hμ hlam (bφ p))
  have smb : ∀ {f F : 𝒵 × 𝒳 × ℝ → ℝ} {c : ℝ}, (∀ᵐ o ∂M.P, |f o| ≤ c) →
      ∀ᵐ o ∂M.P, (f o * F o) ^ 2 ≤ c ^ 2 * F o ^ 2 := by
    intro f F c hf
    filter_upwards [hf] with o ho
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ho 2)
      (sq_nonneg _)
  have s1 : ∫ o, X1 o ^ 2 ∂M.P ≤ (κx * ‖d‖) ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m1.pow_const 2) _ (sq_bdd M hM hμ hlam b1))
      (iq.const_mul _) (smb (bψ d))
  have s2 : ∫ o, X2 o ^ 2 ∂M.P ≤ (κx * ‖g‖) ^ 2 * ⟪p, Sz M p⟫_ℝ := by
    rw [hP, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m2.pow_const 2) _ (sq_bdd M hM hμ hlam b2))
      (ip.const_mul _) (smb (bψ g))
  have s3 : ∫ o, X3 o ^ 2 ∂M.P ≤ (κz * ‖p‖) ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m3.pow_const 2) _ (sq_bdd M hM hμ hlam b3))
      (iq.const_mul _) (smb (bφ p))
  have s4 : ∫ o, X4 o ^ 2 ∂M.P ≤ σbar ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae i4 (iq.const_mul _) (smb hres)
  -- operator bounds
  have hQq : ⟪q, Sz M q⟫_ℝ ≤ ‖h‖ ^ 2 / lam := quad_q M hM hμ hlam h
  have hQ0 : 0 ≤ ⟪q, Sz M q⟫_ℝ := by rw [← Sz_sym M hM]; exact Sz_pos M hM q
  have hPp : ⟪p, Sz M p⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2 := by
    have h1 := Rz_quad_le M hM hμ (S M d)
    have h2 := proj_bias_le M hM hμ d
    rw [real_inner_comm] at h2
    linarith
  have hP0 : 0 ≤ ⟪p, Sz M p⟫_ℝ := by rw [← Sz_sym M hM]; exact Sz_pos M hM p
  have hpn : ‖p‖ ^ 2 ≤ κx ^ 2 * ‖d‖ ^ 2 / μ := by
    have h1 := Rz_norm_sq M hM hμ (S M d)
    have h2 := proj_bias_le M hM hμ d
    rw [real_inner_comm] at h2
    rw [le_div_iff₀ hμ]; linarith
  have hgn : ‖g‖ ^ 2 ≤ ‖h‖ ^ 2 / lam ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (TmlInv_norm M hM hμ hlam h) 2
    rwa [div_pow] at this
  -- combine
  have hk1 : (κx * ‖d‖) ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ (‖h‖ ^ 2 / lam) * (κx ^ 2 * ‖d‖ ^ 2) := by
    rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right hQq (by positivity)
  have hk2 : (κx * ‖g‖) ^ 2 * ⟪p, Sz M p⟫_ℝ ≤
      (‖h‖ ^ 2 / lam) * (κx ^ 2 * (κx ^ 2 * ‖d‖ ^ 2) / lam) := by
    rw [mul_pow]
    calc κx ^ 2 * ‖g‖ ^ 2 * ⟪p, Sz M p⟫_ℝ ≤ κx ^ 2 * (‖h‖ ^ 2 / lam ^ 2) * (κx ^ 2 * ‖d‖ ^ 2) := by
          gcongr
      _ = (‖h‖ ^ 2 / lam) * (κx ^ 2 * (κx ^ 2 * ‖d‖ ^ 2) / lam) := by
          field_simp
  have hk3 : (κz * ‖p‖) ^ 2 * ⟪q, Sz M q⟫_ℝ ≤
      (‖h‖ ^ 2 / lam) * (κz ^ 2 * (κx ^ 2 * ‖d‖ ^ 2 / μ)) := by
    rw [mul_pow]
    calc κz ^ 2 * ‖p‖ ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ κz ^ 2 * (κx ^ 2 * ‖d‖ ^ 2 / μ) * (‖h‖ ^ 2 / lam) := by
          gcongr
      _ = _ := by ring
  have hk4 : σbar ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ (‖h‖ ^ 2 / lam) * σbar ^ 2 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hQq (sq_nonneg _)
  calc ∫ o, ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ ∂M.P
      ≤ 4 * (∫ o, (X1 o - ∫ o, X1 o ∂M.P) ^ 2 ∂M.P + ∫ o, (X2 o - ∫ o, X2 o ∂M.P) ^ 2 ∂M.P +
        ∫ o, (X3 o - ∫ o, X3 o ∂M.P) ^ 2 ∂M.P + ∫ o, X4 o ^ 2 ∂M.P) := hmain
    _ ≤ 4 * ((‖h‖ ^ 2 / lam) * (κx ^ 2 * ‖d‖ ^ 2) +
        (‖h‖ ^ 2 / lam) * (κx ^ 2 * (κx ^ 2 * ‖d‖ ^ 2) / lam) +
        (‖h‖ ^ 2 / lam) * (κz ^ 2 * (κx ^ 2 * ‖d‖ ^ 2 / μ)) + (‖h‖ ^ 2 / lam) * σbar ^ 2) := by
        gcongr
        · exact v1.trans (s1.trans hk1)
        · exact v2.trans (s2.trans hk2)
        · exact v3.trans (s3.trans hk3)
        · exact s4.trans hk4
    _ = _ := by ring

end Core

lemma specConst_nonneg {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) : 0 ≤ specConst ν := by
  unfold specConst
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg h0 _)

lemma specConst_le_one {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) : specConst ν ≤ 1 := by
  unfold specConst
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - ν) (w₂ := ν) (p₁ := 1 - ν) (p₂ := ν)
    (by linarith) h0 (by linarith) h0 (by ring)
  nlinarith
section D2General

variable {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma int_sq {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} (hX : AEStronglyMeasurable X P)
    {C : ℝ} (hb : ∀ᵐ o ∂P, ‖X o‖ ≤ C) : Integrable (fun o => ‖X o‖ ^ 2) P := by
  refine Integrable.of_bound (C := C ^ 2) (hX.norm.pow 2) ?_
  filter_upwards [hb] with o ho
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) ho 2

lemma int_sq_sub {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} (hX : AEStronglyMeasurable X P)
    {C : ℝ} (hb : ∀ᵐ o ∂P, ‖X o‖ ≤ C) (c : E) : Integrable (fun o => ‖X o - c‖ ^ 2) P := by
  refine int_sq (C := C + ‖c‖) (hX.sub aestronglyMeasurable_const) ?_
  filter_upwards [hb] with o ho
  exact (norm_sub_le _ _).trans (by linarith)

/-- Centering reduces the second moment: `E‖Y - EY‖² ≤ E‖Y‖²`, with `EY` given weakly. -/
lemma center_le (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → E}
    (hY : AEStronglyMeasurable Y P) {C : ℝ} (hb : ∀ᵐ o ∂P, ‖Y o‖ ≤ C) (c : E)
    (hc : ∀ h, ⟪c, h⟫_ℝ = ∫ o, ⟪Y o, h⟫_ℝ ∂P) :
    ∫ o, ‖Y o - c‖ ^ 2 ∂P ≤ ∫ o, ‖Y o‖ ^ 2 ∂P := by
  have hYi : Integrable Y P := Integrable.of_bound hY C hb
  have h1 := int_sq hY hb
  have h2 : Integrable (fun o => ⟪Y o, c⟫_ℝ) P := hYi.inner_const c
  have e : ∀ o, ‖Y o - c‖ ^ 2 = ‖Y o‖ ^ 2 - 2 * ⟪Y o, c⟫_ℝ + ‖c‖ ^ 2 :=
    fun o => norm_sub_sq_real _ _
  simp_rw [e]
  have i3 : Integrable (fun o => ‖Y o‖ ^ 2 - 2 * ⟪Y o, c⟫_ℝ) P := h1.sub (h2.const_mul 2)
  rw [integral_add i3 (integrable_const _), integral_sub h1 (h2.const_mul 2),
    integral_const, integral_const_mul, ← hc c, real_inner_self_eq_norm_sq]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg ‖c‖]

end D2General

section D2Def

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]

/-- `V = T_{μ,λ}^{-1} S* (S_z + μ)^{-1}`. -/
noncomputable def Vop (M : KIVModel 𝒵 𝒳 Hx Hz) (μ lam : ℝ) : Hz →L[ℝ] Hx :=
  TmlInv M μ lam ∘L Sstar M ∘L Rz M μ

end D2Def

section D2

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
    {μ : ℝ} (hμ : 0 < μ) {lam : ℝ} (hlam : 0 < lam)
include hM hμ hlam

lemma V_inner (z : Hz) (h : Hx) :
    ⟪Vop M μ lam z, h⟫_ℝ = ⟪z, Rz M μ (S M (TmlInv M μ lam h))⟫_ℝ := by
  show ⟪TmlInv M μ lam (Sstar M (Rz M μ z)), h⟫_ℝ = _
  rw [TmlInv_sym M hM hμ hlam, Sstar, ContinuousLinearMap.adjoint_inner_left, Rz_sym M hM hμ]

lemma Vphi_meas : Measurable (fun o : 𝒵 × 𝒳 × ℝ => Vop M μ lam (M.ϕ o.1)) :=
  (Vop M μ lam).continuous.measurable.comp (hM.2.2.1.comp measurable_fst)

lemma Vphi_bdd (o : 𝒵 × 𝒳 × ℝ) : ‖Vop M μ lam (M.ϕ o.1)‖ ≤ ‖Vop M μ lam‖ * κz :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _) (norm_nonneg _))

lemma mt_op_eq : TmlInv M μ lam ∘L Sstar M ∘L Rz M μ ∘L Sz M ∘L Rz M μ ∘L S M ∘L TmlInv M μ lam
    = ∫ o, outer (Vop M μ lam (M.ϕ o.1)) (Vop M μ lam (M.ϕ o.1)) ∂M.P := by
  haveI := hM.1
  have hm : AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => Vop M μ lam (M.ϕ o.1)) M.P :=
    (Vphi_meas M hM hμ hlam).aestronglyMeasurable
  have hb := Filter.Eventually.of_forall (f := ae M.P) (Vphi_bdd M hM hμ hlam)
  have hint := integrable_outer M.P hm hm hb hb
  ext x
  refine ext_inner_left ℝ fun h => ?_
  rw [inner_integral_outer M.P hint h x]
  show ⟪h, Vop M μ lam (Sz M (Rz M μ (S M (TmlInv M μ lam x))))⟫_ℝ = _
  rw [real_inner_comm (Vop M μ lam _) h, V_inner M hM hμ hlam,
    real_inner_comm _ (Sz M _), inner_Sz M hM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
  simp only
  rw [real_inner_comm (Vop M μ lam _) h, V_inner M hM hμ hlam, V_inner M hM hμ hlam,
    real_inner_comm (M.ϕ o.1) (Rz M μ (S M (TmlInv M μ lam h)))]

lemma mt_le : mtilde M μ lam ≤ ∫ o, ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P := by
  haveI := hM.1
  rw [mtilde, mt_op_eq M hM hμ hlam]
  exact posTrace_cov_le M.P _ (Vphi_meas M hM hμ hlam).aestronglyMeasurable
    (int_sq (Vphi_meas M hM hμ hlam).aestronglyMeasurable
      (Filter.Eventually.of_forall (Vphi_bdd M hM hμ hlam)))

lemma resid_meas : Measurable (resid M) :=
  (measurable_snd.comp measurable_snd).sub
    (measurable_const.inner (hM.2.1.comp (measurable_fst.comp measurable_snd)))

/-- Step for `Σ₂₂`: the noise part has second moment at least `σ̲² E‖Vϕ(Z)‖²`. -/
lemma noise_lb {σlow : ℝ} (hNF : NoiseFloor M σlow) :
    σlow ^ 2 * ∫ o, ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P ≤
      ∫ o, ‖resid M o • Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P := by
  haveI := hM.1
  set g : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 with hg
  have hgm : Measurable fun z : 𝒵 => ‖Vop M μ lam (M.ϕ z)‖ ^ 2 :=
    ((Vop M μ lam).continuous.measurable.comp hM.2.2.1).norm.pow_const 2
  have hφ : StronglyMeasurable[zSigma] g :=
    (hgm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hgae : AEStronglyMeasurable g M.P := (hgm.comp measurable_fst).aestronglyMeasurable
  have hgb : ∀ᵐ o ∂M.P, ‖g o‖ ≤ (‖Vop M μ lam‖ * κz) ^ 2 :=
    Filter.Eventually.of_forall fun o => by
      rw [hg, Real.norm_eq_abs, abs_pow, abs_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (Vphi_bdd M hM hμ hlam o) 2
  have hr2 : Integrable (fun o => resid M o ^ 2) M.P := by
    refine Integrable.of_bound ((resid_meas M hM hμ hlam).pow_const 2).aestronglyMeasurable
      (σbar ^ 2) ?_
    filter_upwards [hM.2.2.2.2.2.2.2.2.2.2.1] with o ho
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ho 2
  have hgi : Integrable g M.P := Integrable.of_bound hgae _ hgb
  have hgr : Integrable (g * fun o => resid M o ^ 2) M.P := hr2.bdd_mul hgae hgb
  have hgc : Integrable (fun o => g o * (M.P[fun o => resid M o ^ 2 | zSigma]) o) M.P :=
    integrable_condExp.bdd_mul hgae hgb
  have e1 : ∫ o, ‖resid M o • Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P =
      ∫ o, g o * (fun o => resid M o ^ 2) o ∂M.P := by
    congr 1; ext o
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  calc σlow ^ 2 * ∫ o, ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P = ∫ o, σlow ^ 2 * g o ∂M.P :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ o, g o * (M.P[fun o => resid M o ^ 2 | zSigma]) o ∂M.P := by
        refine integral_mono_ae (hgi.const_mul _) hgc ?_
        filter_upwards [hNF.2] with o ho
        have : 0 ≤ g o := by positivity
        nlinarith
    _ = ∫ o, g o * (fun o => resid M o ^ 2) o ∂M.P := (integral_mul_condExp hφ hgr hr2).symm
    _ = _ := e1.symm

lemma e_Mi (o : 𝒵 × 𝒳 × ℝ) (d : Hx) :
    TmlInv M μ lam (Mi M μ o d) =
      ⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d) := by
  show TmlInv M μ lam (Sstar M (Rz M μ (outer (M.ϕ o.1) (M.ψ o.2.1) d - S M d))) = _
  rw [outer_apply, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul]
  rfl

lemma adj_Mi (o : 𝒵 × 𝒳 × ℝ) (d : Hx) :
    ContinuousLinearMap.adjoint (Mi M μ o) d =
      ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • M.ψ o.2.1 - Sstar M (Rz M μ (S M d)) := by
  refine ext_inner_right ℝ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have e : Mi M μ o x = Sstar M (Rz M μ (⟪M.ψ o.2.1, x⟫_ℝ • M.ϕ o.1 - S M x)) := by
    show Sstar M (Rz M μ (outer (M.ϕ o.1) (M.ψ o.2.1) x - S M x)) = _
    rw [outer_apply]
  rw [e, Sstar, ContinuousLinearMap.adjoint_inner_right, ← Rz_sym M hM hμ, inner_sub_right,
    inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm (M.ϕ o.1)]
  ring

lemma e_adj (o : 𝒵 × 𝒳 × ℝ) (d : Hx) :
    TmlInv M μ lam (ContinuousLinearMap.adjoint (Mi M μ o) d) =
      ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) -
        TmlInv M μ lam (Sstar M (Rz M μ (S M d))) := by
  rw [adj_Mi M hM hμ hlam, map_sub, map_smul]

lemma e_Ni (o : 𝒵 × 𝒳 × ℝ) (d : Hx) :
    TmlInv M μ lam (Ni M μ o d) =
      Vop M μ lam (Sz M (Rz M μ (S M d))) -
        ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • Vop M μ lam (M.ϕ o.1) := by
  show TmlInv M μ lam (Sstar M (Rz M μ (Sz M (Rz M μ (S M d)) -
    outer (M.ϕ o.1) (M.ϕ o.1) (Rz M μ (S M d))))) = _
  rw [outer_apply, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul]
  rfl

lemma U_decomp (o : 𝒵 × 𝒳 × ℝ) :
    U M μ lam o =
      (⟪M.ψ o.2.1, M.h0 - hml M μ lam⟫_ℝ • Vop M μ lam (M.ϕ o.1) -
          Vop M μ lam (S M (M.h0 - hml M μ lam))) +
        (⟪M.ϕ o.1, Rz M μ (S M (M.h0 - hml M μ lam))⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) -
          TmlInv M μ lam (Sstar M (Rz M μ (S M (M.h0 - hml M μ lam))))) +
        (Vop M μ lam (Sz M (Rz M μ (S M (M.h0 - hml M μ lam)))) -
          ⟪M.ϕ o.1, Rz M μ (S M (M.h0 - hml M μ lam))⟫_ℝ • Vop M μ lam (M.ϕ o.1)) +
        resid M o • Vop M μ lam (M.ϕ o.1) := by
  have hU : U M μ lam o = TmlInv M μ lam (Mi M μ o (M.h0 - hml M μ lam)) +
      TmlInv M μ lam (ContinuousLinearMap.adjoint (Mi M μ o) (M.h0 - hml M μ lam)) +
      TmlInv M μ lam (Ni M μ o (M.h0 - hml M μ lam)) +
      TmlInv M μ lam (Sstar M (Rz M μ (resid M o • M.ϕ o.1))) := by
    simp only [U, ContinuousLinearMap.add_apply, map_add]
  have e4 : TmlInv M μ lam (Sstar M (Rz M μ (resid M o • M.ϕ o.1))) =
      resid M o • Vop M μ lam (M.ϕ o.1) := by
    rw [map_smul, map_smul, map_smul]; rfl
  rw [hU, e_Mi M hM hμ hlam, e_adj M hM hμ hlam, e_Ni M hM hμ hlam, e4]

/-- weak mean identities -/
lemma w1 (d : Hx) (h : Hx) : ⟪Vop M μ lam (S M d), h⟫_ℝ =
    ∫ o, ⟪⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1), h⟫_ℝ ∂M.P := by
  rw [V_inner M hM hμ hlam, real_inner_comm, inner_S M hM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
  simp only
  rw [inner_smul_left, RCLike.conj_to_real, V_inner M hM hμ hlam,
    real_inner_comm (M.ϕ o.1) (Rz M μ (S M (TmlInv M μ lam h))), real_inner_comm d]
  ring

lemma w2 (p : Hz) (h : Hx) : ⟪TmlInv M μ lam (Sstar M p), h⟫_ℝ =
    ∫ o, ⟪⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1), h⟫_ℝ ∂M.P := by
  rw [TmlInv_sym M hM hμ hlam, Sstar, ContinuousLinearMap.adjoint_inner_left, inner_S M hM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
  simp only
  rw [inner_smul_left, RCLike.conj_to_real, TmlInv_sym M hM hμ hlam, real_inner_comm p]

lemma w3 (p : Hz) (h : Hx) : ⟪Vop M μ lam (Sz M p), h⟫_ℝ =
    ∫ o, ⟪⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1), h⟫_ℝ ∂M.P := by
  rw [V_inner M hM hμ hlam, Sz_sym M hM, inner_Sz M hM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
  simp only
  rw [inner_smul_left, RCLike.conj_to_real, V_inner M hM hμ hlam, real_inner_comm p]

end D2


section UNorm

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
    {μ : ℝ} (hμ : 0 < μ) {lam : ℝ} (hlam : 0 < lam)
include hM hμ hlam

/-- `‖T_{μ,λ}^{-1} S* (S_z+μ)^{-1} y‖ ≤ ‖y‖ / (2 √(λμ))` (the operator bound behind Lemma D.6). -/
lemma V_norm_le (y : Hz) : ‖Vop M μ lam y‖ ≤ ‖y‖ / (2 * Real.sqrt (lam * μ)) := by
  set g := Vop M μ lam y with hg
  have hcoer := TmlInv_coercive M hM hμ hlam (Sstar M (Rz M μ y))
  have hg' : TmlInv M μ lam (Sstar M (Rz M μ y)) = g := rfl
  rw [hg'] at hcoer
  have e1 : ⟪g, Sstar M (Rz M μ y)⟫_ℝ = ⟪Rz M μ y, S M g⟫_ℝ := by
    rw [real_inner_comm, Sstar, ContinuousLinearMap.adjoint_inner_left]
  have e2 : ⟪Tmu M μ g, g⟫_ℝ = ⟪Rz M μ (S M g), S M g⟫_ℝ := by
    rw [real_inner_comm, Tmu_inner M hM hμ, real_inner_comm]
  set A := ⟪Rz M μ (S M g), S M g⟫_ℝ with hA
  set q := ⟪Rz M μ y, y⟫_ℝ with hq
  set t := ⟪Rz M μ y, S M g⟫_ℝ with ht
  have hA0 : 0 ≤ A := Rz_pos M hM hμ _
  have hq0 : 0 ≤ q := Rz_pos M hM hμ _
  have hcs : t ^ 2 ≤ q * A := cs_pos (Rz M μ) (Rz_pos M hM hμ) (Rz_sym M hM hμ) y (S M g)
  have hsum : lam * ‖g‖ ^ 2 + A = t := by rw [← e1, ← e2]; exact hcoer
  have hkey : lam * ‖g‖ ^ 2 ≤ q / 4 := by
    rcases eq_or_lt_of_le hA0 with h0 | h0
    · rw [← h0] at hcs hsum
      have : t = 0 := by nlinarith [sq_nonneg t]
      nlinarith
    · nlinarith [sq_nonneg (t - 2 * A)]
  have hRy : μ * ‖Rz M μ y‖ ^ 2 ≤ q := Rz_norm_sq M hM hμ y
  have hqle : q ≤ ‖Rz M μ y‖ * ‖y‖ := real_inner_le_norm _ _
  have hq2 : q ≤ ‖y‖ ^ 2 / μ := by
    rw [le_div_iff₀ hμ]
    have h1 : μ * ‖Rz M μ y‖ ≤ ‖y‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (Rz M μ y)) with h | h
      · rw [← h]; simp
      · nlinarith
    nlinarith [norm_nonneg (Rz M μ y), norm_nonneg y]
  have hg2 : ‖g‖ ^ 2 ≤ (‖y‖ / (2 * Real.sqrt (lam * μ))) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [le_div_iff₀ (by positivity)]
    have : lam * ‖g‖ ^ 2 ≤ ‖y‖ ^ 2 / μ / 4 := hkey.trans (by linarith)
    rw [div_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hg2

omit hμ hlam in
lemma S_norm_le (d : Hx) : ‖S M d‖ ≤ κx * κz * ‖d‖ := by
  haveI := hM.1
  have hb : ∀ o : 𝒵 × 𝒳 × ℝ, ‖outer (M.ϕ o.1) (M.ψ o.2.1)‖ ≤ κz * κx := fun o =>
    (norm_outer_le _ _).trans (mul_le_mul (hM.2.2.2.2.2.2.2.1 _) (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _) hM.2.2.2.2.1.le)
  have hS : ‖S M‖ ≤ κz * κx := by
    unfold S
    have := norm_integral_le_of_norm_le_const (μ := M.P) (Filter.Eventually.of_forall hb)
    simpa using this
  calc ‖S M d‖ ≤ ‖S M‖ * ‖d‖ := (S M).le_opNorm d
    _ ≤ κz * κx * ‖d‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
    _ = κx * κz * ‖d‖ := by ring

omit hμ hlam in
lemma Sz_norm_le (a : Hz) : ‖Sz M a‖ ≤ κz ^ 2 * ‖a‖ := by
  haveI := hM.1
  have hb : ∀ o : 𝒵 × 𝒳 × ℝ, ‖outer (M.ϕ o.1) (M.ϕ o.1)‖ ≤ κz ^ 2 := fun o =>
    (norm_outer_le _ _).trans (by
      rw [sq]; exact mul_le_mul (hM.2.2.2.2.2.2.2.1 _) (hM.2.2.2.2.2.2.2.1 _)
        (norm_nonneg _) hM.2.2.2.2.1.le)
  have hS : ‖Sz M‖ ≤ κz ^ 2 := by
    unfold Sz
    have := norm_integral_le_of_norm_le_const (μ := M.P) (Filter.Eventually.of_forall hb)
    simpa using this
  exact ((Sz M).le_opNorm a).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))

omit hlam in
lemma RzS_norm_le (d : Hx) : ‖Rz M μ (S M d)‖ ≤ κx * ‖d‖ / Real.sqrt μ := by
  have h1 := Rz_norm_sq M hM hμ (S M d)
  have h2 := proj_bias_le M hM hμ d
  rw [real_inner_comm] at h2
  have h3 : ‖Rz M μ (S M d)‖ ^ 2 ≤ (κx * ‖d‖ / Real.sqrt μ) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hμ.le, le_div_iff₀ hμ]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (div_nonneg (mul_nonneg hM.2.2.2.1.le (norm_nonneg _)) (Real.sqrt_nonneg _)) two_ne_zero).1 h3

/-- Lemma D.6 (form used here): pointwise bound on `‖U‖` when `|ε| ≤ σ̄`. -/
lemma U_norm_le (o : 𝒵 × 𝒳 × ℝ) (hres : |resid M o| ≤ σbar) :
    ‖U M μ lam o‖ ≤
      (3 * κx * κz * ‖M.h0 - hml M μ lam‖ + 2 * κz ^ 2 * ‖Rz M μ (S M (M.h0 - hml M μ lam))‖ +
        σbar * κz) / (2 * Real.sqrt (lam * μ)) +
      κx * κz * ‖Rz M μ (S M (M.h0 - hml M μ lam))‖ / lam := by
  set d := M.h0 - hml M μ lam with hd
  set p := Rz M μ (S M d) with hp
  have hκx := hM.2.2.2.1
  have hκz := hM.2.2.2.2.1
  have hψ := hM.2.2.2.2.2.2.1 o.2.1
  have hϕ := hM.2.2.2.2.2.2.2.1 o.1
  set D := 2 * Real.sqrt (lam * μ) with hD
  have hD0 : 0 < D := by positivity
  have hV := V_norm_le M hM hμ hlam
  rw [U_decomp M hM hμ hlam o]
  -- rewrite the pieces through `V`
  have e1 : ⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d) =
      Vop M μ lam (⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d) := by
    rw [map_sub (Vop M μ lam), map_smul (Vop M μ lam)]
  have e2 : TmlInv M μ lam (Sstar M (Rz M μ (S M d))) = Vop M μ lam (S M d) := rfl
  have e3 : Vop M μ lam (Sz M p) - ⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1) =
      Vop M μ lam (Sz M p - ⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1) := by
    rw [map_sub (Vop M μ lam), map_smul (Vop M μ lam)]
  have e4 : resid M o • Vop M μ lam (M.ϕ o.1) = Vop M μ lam (resid M o • M.ϕ o.1) := by
    rw [map_smul (Vop M μ lam)]
  rw [e1, e2, e3, e4]
  -- bounds for the four pieces
  have hSd := S_norm_le M hM d
  have n1 : ‖⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d‖ ≤ 2 * κx * κz * ‖d‖ := by
    calc _ ≤ ‖⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1‖ + ‖S M d‖ := norm_sub_le _ _
      _ ≤ κx * ‖d‖ * κz + κx * κz * ‖d‖ := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right hψ (norm_nonneg _))) hϕ (norm_nonneg _) (by positivity)
      _ = 2 * κx * κz * ‖d‖ := by ring
  have n3 : ‖Sz M p - ⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1‖ ≤ 2 * κz ^ 2 * ‖p‖ := by
    calc _ ≤ ‖Sz M p‖ + ‖⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1‖ := norm_sub_le _ _
      _ ≤ κz ^ 2 * ‖p‖ + κz * ‖p‖ * κz := by
          gcongr
          · exact Sz_norm_le M hM p
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right hϕ (norm_nonneg _))) hϕ (norm_nonneg _) (by positivity)
      _ = 2 * κz ^ 2 * ‖p‖ := by ring
  have n4 : ‖resid M o • M.ϕ o.1‖ ≤ σbar * κz := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hres hϕ (norm_nonneg _) hM.2.2.2.2.2.1.le
  have n2 : ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1)‖ ≤ κx * κz * ‖p‖ / lam := by
    rw [norm_smul, Real.norm_eq_abs]
    have a1 : |⟪M.ϕ o.1, p⟫_ℝ| ≤ κz * ‖p‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hϕ (norm_nonneg _))
    have a2 : ‖TmlInv M μ lam (M.ψ o.2.1)‖ ≤ κx / lam :=
      (TmlInv_norm M hM hμ hlam _).trans (div_le_div_of_nonneg_right hψ hlam.le)
    calc _ ≤ κz * ‖p‖ * (κx / lam) := mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
      _ = κx * κz * ‖p‖ / lam := by ring
  have v1 := (hV (⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d)).trans
    (div_le_div_of_nonneg_right n1 hD0.le)
  have v2 := (hV (S M d)).trans (div_le_div_of_nonneg_right hSd hD0.le)
  have v3 := (hV (Sz M p - ⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1)).trans (div_le_div_of_nonneg_right n3 hD0.le)
  have v4 := (hV (resid M o • M.ϕ o.1)).trans (div_le_div_of_nonneg_right n4 hD0.le)
  have tri : ‖Vop M μ lam (⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d) +
      (⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - Vop M μ lam (S M d)) +
      Vop M μ lam (Sz M p - ⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1) + Vop M μ lam (resid M o • M.ϕ o.1)‖ ≤
      ‖Vop M μ lam (⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d)‖ +
      ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - Vop M μ lam (S M d)‖ +
      ‖Vop M μ lam (Sz M p - ⟪M.ϕ o.1, p⟫_ℝ • M.ϕ o.1)‖ + ‖Vop M μ lam (resid M o • M.ϕ o.1)‖ :=
    norm_add₄_le
  have t2 : ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - Vop M μ lam (S M d)‖ ≤
      κx * κz * ‖p‖ / lam + κx * κz * ‖d‖ / D := (norm_sub_le _ _).trans (add_le_add n2 v2)
  have : (2 * κx * κz * ‖d‖) / D + (κx * κz * ‖p‖ / lam + κx * κz * ‖d‖ / D) +
      (2 * κz ^ 2 * ‖p‖) / D + (σbar * κz) / D =
      (3 * κx * κz * ‖d‖ + 2 * κz ^ 2 * ‖p‖ + σbar * κz) / D + κx * κz * ‖p‖ / lam := by
    field_simp; ring
  linarith

lemma U_meas : Measurable (U M μ lam) := by
  have hψm := hM.2.1
  have hϕm := hM.2.2.1
  have e : U M μ lam = fun o => _ := funext (U_decomp M hM hμ hlam)
  rw [e]
  have mψd : ∀ v : Hx, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, v⟫_ℝ) := fun v =>
    (hψm.comp (measurable_fst.comp measurable_snd)).inner measurable_const
  have mϕp : ∀ v : Hz, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, v⟫_ℝ) := fun v =>
    (hϕm.comp measurable_fst).inner measurable_const
  have mV := Vphi_meas M hM hμ hlam
  have mT : Measurable (fun o : 𝒵 × 𝒳 × ℝ => TmlInv M μ lam (M.ψ o.2.1)) :=
    (TmlInv M μ lam).continuous.measurable.comp (hψm.comp (measurable_fst.comp measurable_snd))
  have mr := resid_meas M hM hμ hlam
  exact ((((mψd _).smul mV).sub measurable_const).add (((mϕp _).smul mT).sub measurable_const)
    |>.add (measurable_const.sub ((mϕp _).smul mV))).add (mr.smul mV)

lemma U_inner_mean (h : Hx) : ∫ o, ⟪U M μ lam o, h⟫_ℝ ∂M.P = 0 := by
  haveI := hM.1
  have hM' := hM
  obtain ⟨_, hψm, hϕm, hκx, hκz, hσ, hψb, hϕb, -, -, hres, hce⟩ := hM'
  set d := M.h0 - hml M μ lam with hd
  set g := TmlInv M μ lam h with hg
  set q := Rz M μ (S M g) with hq
  set p := Rz M μ (S M d) with hp
  have mφ : ∀ v : Hz, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, v⟫_ℝ) := fun v =>
    (hϕm.comp measurable_fst).inner measurable_const
  have mψ : ∀ v : Hx, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, v⟫_ℝ) := fun v =>
    (hψm.comp (measurable_fst.comp measurable_snd)).inner measurable_const
  have mres := resid_meas M hM hμ hlam
  have bφ : ∀ (v : Hz), ∀ᵐ o ∂M.P, |⟪M.ϕ o.1, v⟫_ℝ| ≤ κz * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hϕb _) (norm_nonneg _))
  have bψ : ∀ (v : Hx), ∀ᵐ o ∂M.P, |⟪M.ψ o.2.1, v⟫_ℝ| ≤ κx * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hψb _) (norm_nonneg _))
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ᵐ o ∂M.P, |f o| ≤ C) →
      Integrable f M.P := fun f hf C hb =>
    Integrable.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [hb] with o ho; rwa [Real.norm_eq_abs])
  have mulb : ∀ {f1 f2 : 𝒵 × 𝒳 × ℝ → ℝ} {C1 C2 : ℝ}, (∀ᵐ o ∂M.P, |f1 o| ≤ C1) →
      (∀ᵐ o ∂M.P, |f2 o| ≤ C2) → ∀ᵐ o ∂M.P, |f1 o * f2 o| ≤ C1 * C2 := by
    intro f1 f2 C1 C2 h1 h2
    filter_upwards [h1, h2] with o o1 o2
    rw [abs_mul]; exact mul_le_mul o1 o2 (abs_nonneg _) ((abs_nonneg _).trans o1)
  set X1 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX1
  set X2 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ with hX2
  set X3 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX3
  set X4 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => resid M o * ⟪M.ϕ o.1, q⟫_ℝ with hX4
  have i1 : Integrable X1 M.P := intb _ ((mψ d).mul (mφ q)) _ (mulb (bψ d) (bφ q))
  have i2 : Integrable X2 M.P := intb _ ((mψ g).mul (mφ p)) _ (mulb (bψ g) (bφ p))
  have i3 : Integrable X3 M.P := intb _ ((mφ p).mul (mφ q)) _ (mulb (bφ p) (bφ q))
  have i4 : Integrable X4 M.P := intb _ (mres.mul (mφ q)) _ (mulb hres (bφ q))
  have hc1 : ⟪S M d, q⟫_ℝ = ∫ o, X1 o ∂M.P := by
    rw [real_inner_comm, inner_S M hM q d]
    congr 1; funext o; rw [hX1]; simp only; rw [real_inner_comm q (M.ϕ o.1)]; ring
  have hc2 : ⟪p, S M g⟫_ℝ = ∫ o, X2 o ∂M.P := by
    rw [inner_S M hM p g]
    congr 1; funext o; rw [hX2]; simp only; rw [real_inner_comm p (M.ϕ o.1)]; ring
  have hc3 : ⟪Sz M p, q⟫_ℝ = ∫ o, X3 o ∂M.P := by
    rw [Sz_sym M hM, inner_Sz M hM p q]
    congr 1; funext o; rw [hX3]; simp only; rw [real_inner_comm p (M.ϕ o.1)]
  have h4 : ∫ o, X4 o ∂M.P = 0 := by
    have hφm : Measurable fun z : 𝒵 => ⟪M.ϕ z, q⟫_ℝ := hϕm.inner measurable_const
    have hφ : StronglyMeasurable[zSigma] (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, q⟫_ℝ) :=
      (hφm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hri : Integrable (resid M) M.P := intb _ mres _ hres
    have hφf : Integrable ((fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, q⟫_ℝ) * resid M) M.P := by
      have := i4
      refine this.congr (Filter.Eventually.of_forall fun o => ?_)
      simp only [hX4, Pi.mul_apply]; ring
    have e := integral_mul_condExp (P := M.P) hφ hφf hri
    have e2 : ∫ o, X4 o ∂M.P = ∫ o, ⟪M.ϕ o.1, q⟫_ℝ * resid M o ∂M.P := by
      congr 1; funext o; simp only [hX4]; ring
    rw [e2, e]
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
      filter_upwards [hce] with o ho
      rw [ho]; simp)]
    simp
  have hpt : ∀ o, ⟪U M μ lam o, h⟫_ℝ =
      (X1 o - ∫ o, X1 o ∂M.P) + (X2 o - ∫ o, X2 o ∂M.P) - (X3 o - ∫ o, X3 o ∂M.P) + X4 o := by
    intro o
    rw [U_inner M hM hμ hlam h o, ← hc1, ← hc2, ← hc3]
    simp only [hX1, hX2, hX3, hX4]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have j1 : Integrable (fun o => X1 o - ∫ o, X1 o ∂M.P) M.P := i1.sub (integrable_const _)
  have j2 : Integrable (fun o => X2 o - ∫ o, X2 o ∂M.P) M.P := i2.sub (integrable_const _)
  have j3 : Integrable (fun o => X3 o - ∫ o, X3 o ∂M.P) M.P := i3.sub (integrable_const _)
  have j12 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) + (X2 o - ∫ o, X2 o ∂M.P)) M.P :=
    j1.add j2
  have j123 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) + (X2 o - ∫ o, X2 o ∂M.P) -
      (X3 o - ∫ o, X3 o ∂M.P)) M.P := j12.sub j3
  rw [integral_add j123 i4, integral_sub j12 j3, integral_add j1 j2, integral_sub i1 (integrable_const _),
    integral_sub i2 (integrable_const _), integral_sub i3 (integrable_const _), h4]
  simp

lemma U_mean : ∫ o, U M μ lam o ∂M.P = 0 := by
  haveI := hM.1
  obtain ⟨hUm, aU, haU⟩ := U_bounded M κx κz σbar hM μ lam hμ hlam
  have hUi : Integrable (U M μ lam) M.P := Integrable.of_bound hUm aU haU
  have h1 := U_inner_mean M hM hμ hlam (∫ o, U M μ lam o ∂M.P)
  have h2 : ∫ o, ⟪∫ o, U M μ lam o ∂M.P, U M μ lam o⟫_ℝ ∂M.P = 0 := by
    rw [← h1]; congr 1; funext o; exact real_inner_comm _ _
  rw [integral_inner hUi] at h2
  exact inner_self_eq_zero.1 h2

end UNorm


section LWSigma

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

lemma inner_Sx (hM : Standing M κx κz σbar) (a b : Hx) :
    ⟪a, Sx M b⟫_ℝ = ∫ o, ⟪a, M.ψ o.2.1⟫_ℝ * ⟪M.ψ o.2.1, b⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (psi_aesm M hM) (psi_aesm M hM)
    (psi_bdd M hM) (psi_bdd M hM)) a b

variable (hM : Standing M κx κz σbar) {μ : ℝ} (hμ : 0 < μ)
include hM hμ

/-- `⟪Sg, (S_z+μ)^{-1} S g⟫ ≤ ⟪g, S_x g⟫`, i.e. `T_μ ⪯ S_x`. -/
lemma SRS_le_Sx (g : Hx) : ⟪S M g, Rz M μ (S M g)⟫_ℝ ≤ ⟪g, Sx M g⟫_ℝ := by
  haveI := hM.1
  set y := Rz M μ (S M g) with hy
  have hB := Rz_quad_le M hM hμ (S M g)
  rw [← hy] at hB
  have hQ : ⟪y, S M g⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, g⟫_ℝ ∂M.P := inner_S M hM y g
  have hBz : ⟪y, Sz M y⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ϕ o.1, y⟫_ℝ ∂M.P := inner_Sz M hM y y
  have hC : ⟪g, Sx M g⟫_ℝ = ∫ o, ⟪g, M.ψ o.2.1⟫_ℝ * ⟪M.ψ o.2.1, g⟫_ℝ ∂M.P := inner_Sx M hM g g
  have mφ : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ) :=
    measurable_const.inner (hM.2.2.1.comp measurable_fst)
  have mψ : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, g⟫_ℝ) :=
    (hM.2.1.comp (measurable_fst.comp measurable_snd)).inner measurable_const
  have ba : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪y, M.ϕ o.1⟫_ℝ| ≤ ‖y‖ * κz := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have bb : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪M.ψ o.2.1, g⟫_ℝ| ≤ κx * ‖g‖ := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ o, |f o| ≤ C) →
      Integrable f M.P := fun f hf C hb =>
    Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun o => by rw [Real.norm_eq_abs]; exact hb o)
  have bab : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, g⟫_ℝ| ≤ ‖y‖ * κz * (κx * ‖g‖) := by
    intro o
    rw [abs_mul]
    exact mul_le_mul (ba o) (bb o) (abs_nonneg _) ((abs_nonneg _).trans (ba o))
  have i1 : Integrable (fun o => ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, g⟫_ℝ) M.P :=
    intb _ (mφ.mul mψ) _ bab
  have i2 : Integrable (fun o => ⟪y, M.ϕ o.1⟫_ℝ ^ 2) M.P :=
    intb _ (mφ.pow_const 2) _ (fun o => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ba o) 2)
  have i3 : Integrable (fun o => ⟪M.ψ o.2.1, g⟫_ℝ ^ 2) M.P :=
    intb _ (mψ.pow_const 2) _ (fun o => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bb o) 2)
  have hBz' : ⟪y, Sz M y⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ ^ 2 ∂M.P := by
    rw [hBz]; congr 1; funext o; rw [real_inner_comm (M.ϕ o.1) y, sq]
  have hC' : ⟪g, Sx M g⟫_ℝ = ∫ o, ⟪M.ψ o.2.1, g⟫_ℝ ^ 2 ∂M.P := by
    rw [hC]; congr 1; funext o; rw [real_inner_comm g (M.ψ o.2.1), sq]
  have h2 : 2 * ⟪y, S M g⟫_ℝ ≤ ⟪y, Sz M y⟫_ℝ + ⟪g, Sx M g⟫_ℝ := by
    rw [hQ, hBz', hC', ← integral_const_mul, ← integral_add i2 i3]
    exact integral_mono (i1.const_mul 2) (i2.add i3) (fun o => by
      nlinarith [sq_nonneg (⟪y, M.ϕ o.1⟫_ℝ - ⟪M.ψ o.2.1, g⟫_ℝ)])
  have e : ⟪S M g, y⟫_ℝ = ⟪y, S M g⟫_ℝ := real_inner_comm _ _
  rw [e]; linarith

variable {lam : ℝ} (hlam : 0 < lam)
include hlam

lemma cov_le_Sx (h : Hx) :
    ⟪h, SigmaU M μ lam h⟫_ℝ ≤ 4 * (κx ^ 2 * ‖M.h0 - hml M μ lam‖ ^ 2 +
      2 * κz ^ 2 * ‖Rz M μ (S M (M.h0 - hml M μ lam))‖ ^ 2 + σbar ^ 2) *
      ⟪TmlInv M μ lam h, Sx M (TmlInv M μ lam h)⟫_ℝ := by
  haveI := hM.1
  obtain ⟨hUm, aU, haU⟩ := U_bounded M κx κz σbar hM μ lam hμ hlam
  have hint := integrable_outer M.P hUm hUm haU haU
  rw [SigmaU, inner_integral_outer M.P hint h h]
  have hM' := hM
  obtain ⟨_, hψm, hϕm, hκx, hκz, hσ, hψb, hϕb, -, -, hres, -⟩ := hM'
  set d := M.h0 - hml M μ lam with hd
  set g := TmlInv M μ lam h with hg
  set q := Rz M μ (S M g) with hq
  set p := Rz M μ (S M d) with hp
  have mφ : ∀ v : Hz, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, v⟫_ℝ) := fun v =>
    (hϕm.comp measurable_fst).inner measurable_const
  have mψ : ∀ v : Hx, Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, v⟫_ℝ) := fun v =>
    (hψm.comp (measurable_fst.comp measurable_snd)).inner measurable_const
  have mres : Measurable (resid M) := by
    show Measurable fun o : 𝒵 × 𝒳 × ℝ => o.2.2 - ⟪M.h0, M.ψ o.2.1⟫_ℝ
    exact (measurable_snd.comp measurable_snd).sub
      (measurable_const.inner (hψm.comp (measurable_fst.comp measurable_snd)))
  have bφ : ∀ (v : Hz), ∀ᵐ o ∂M.P, |⟪M.ϕ o.1, v⟫_ℝ| ≤ κz * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hϕb _) (norm_nonneg _))
  have bψ : ∀ (v : Hx), ∀ᵐ o ∂M.P, |⟪M.ψ o.2.1, v⟫_ℝ| ≤ κx * ‖v‖ := fun v =>
    Filter.Eventually.of_forall fun o => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hψb _) (norm_nonneg _))
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ᵐ o ∂M.P, |f o| ≤ C) →
      Integrable f M.P := fun f hf C hb =>
    Integrable.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [hb] with o ho; rwa [Real.norm_eq_abs])
  have memb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ᵐ o ∂M.P, |f o| ≤ C) →
      MemLp f 2 M.P := fun f hf C hb =>
    MemLp.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [hb] with o ho; rwa [Real.norm_eq_abs])
  have mulb : ∀ {f1 f2 : 𝒵 × 𝒳 × ℝ → ℝ} {C1 C2 : ℝ}, (∀ᵐ o ∂M.P, |f1 o| ≤ C1) →
      (∀ᵐ o ∂M.P, |f2 o| ≤ C2) → ∀ᵐ o ∂M.P, |f1 o * f2 o| ≤ C1 * C2 := by
    intro f1 f2 C1 C2 h1 h2
    filter_upwards [h1, h2] with o o1 o2
    rw [abs_mul]; exact mul_le_mul o1 o2 (abs_nonneg _) ((abs_nonneg _).trans o1)
  -- the four summands
  set X1 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX1
  set X2 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ with hX2
  set X3 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ with hX3
  set X4 : 𝒵 × 𝒳 × ℝ → ℝ := fun o => resid M o * ⟪M.ϕ o.1, q⟫_ℝ with hX4
  have m1 : Measurable X1 := (mψ d).mul (mφ q)
  have m2 : Measurable X2 := (mψ g).mul (mφ p)
  have m3 : Measurable X3 := (mφ p).mul (mφ q)
  have m4 : Measurable X4 := mres.mul (mφ q)
  have b1 : ∀ᵐ o ∂M.P, |X1 o| ≤ κx * ‖d‖ * (κz * ‖q‖) := mulb (bψ d) (bφ q)
  have b2 : ∀ᵐ o ∂M.P, |X2 o| ≤ κx * ‖g‖ * (κz * ‖p‖) := mulb (bψ g) (bφ p)
  have b3 : ∀ᵐ o ∂M.P, |X3 o| ≤ κz * ‖p‖ * (κz * ‖q‖) := mulb (bφ p) (bφ q)
  have b4 : ∀ᵐ o ∂M.P, |X4 o| ≤ σbar * (κz * ‖q‖) := mulb hres (bφ q)
  have hc1 : ⟪S M d, q⟫_ℝ = ∫ o, X1 o ∂M.P := by
    rw [real_inner_comm, inner_S M hM q d]
    congr 1; funext o; rw [hX1]; simp only; rw [real_inner_comm q (M.ϕ o.1)]; ring
  have hc2 : ⟪p, S M g⟫_ℝ = ∫ o, X2 o ∂M.P := by
    rw [inner_S M hM p g]
    congr 1; funext o; rw [hX2]; simp only; rw [real_inner_comm p (M.ϕ o.1)]; ring
  have hc3 : ⟪Sz M p, q⟫_ℝ = ∫ o, X3 o ∂M.P := by
    rw [Sz_sym M hM, inner_Sz M hM p q]
    congr 1; funext o; rw [hX3]; simp only; rw [real_inner_comm p (M.ϕ o.1)]
  have hQ : ⟪q, Sz M q⟫_ℝ = ∫ o, ⟪M.ϕ o.1, q⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM q q]
    congr 1; funext o; rw [real_inner_comm q (M.ϕ o.1), sq]
  have hP : ⟪p, Sz M p⟫_ℝ = ∫ o, ⟪M.ϕ o.1, p⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM p p]
    congr 1; funext o; rw [real_inner_comm p (M.ϕ o.1), sq]
  -- pointwise bound
  have hpt : ∀ o, ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ ≤
      4 * ((X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
        (X3 o - ∫ o, X3 o ∂M.P) ^ 2 + X4 o ^ 2) := by
    intro o
    rw [real_inner_comm (U M μ lam o) h, U_inner M hM hμ hlam h o, ← hc1, ← hc2, ← hc3]
    simp only [hX1, hX2, hX3, hX4]
    set A := ⟪M.ψ o.2.1, d⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ - ⟪S M d, q⟫_ℝ
    set B := ⟪M.ψ o.2.1, g⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ - ⟪p, S M g⟫_ℝ
    set Cc := ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ - ⟪Sz M p, q⟫_ℝ
    set D := resid M o * ⟪M.ϕ o.1, q⟫_ℝ
    have : ⟪Sz M p, q⟫_ℝ - ⟪M.ϕ o.1, p⟫_ℝ * ⟪M.ϕ o.1, q⟫_ℝ = -Cc := by simp only [Cc]; ring
    rw [this]
    nlinarith [sq_nonneg (A - B), sq_nonneg (A + Cc), sq_nonneg (A - D), sq_nonneg (B + Cc),
      sq_nonneg (B - D), sq_nonneg (Cc + D)]
  have hnn : ∀ o, 0 ≤ ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ := fun o => by
    rw [real_inner_comm h]; exact mul_self_nonneg _
  -- integrability of the dominating terms
  have iv : ∀ (X : 𝒵 × 𝒳 × ℝ → ℝ), Measurable X → ∀ C, (∀ᵐ o ∂M.P, |X o| ≤ C) →
      Integrable (fun o => (X o - ∫ o, X o ∂M.P) ^ 2) M.P := by
    intro X hX C hb
    refine intb _ ((hX.sub measurable_const).pow_const 2) ((C + |∫ o, X o ∂M.P|) ^ 2) ?_
    refine sq_bdd M hM hμ hlam ?_
    filter_upwards [hb] with o ho
    exact (abs_sub _ _).trans (by linarith)
  have i1 := iv X1 m1 _ b1
  have i2 := iv X2 m2 _ b2
  have i3 := iv X3 m3 _ b3
  have i4 : Integrable (fun o => X4 o ^ 2) M.P := intb _ (m4.pow_const 2) _ (sq_bdd M hM hμ hlam b4)
  have i12 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2)
      M.P := i1.add i2
  have i123 : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
      (X3 o - ∫ o, X3 o ∂M.P) ^ 2) M.P := i12.add i3
  have iS : Integrable (fun o => (X1 o - ∫ o, X1 o ∂M.P) ^ 2 + (X2 o - ∫ o, X2 o ∂M.P) ^ 2 +
      (X3 o - ∫ o, X3 o ∂M.P) ^ 2 + X4 o ^ 2) M.P := i123.add i4
  have hmain := integral_mono_of_nonneg (Filter.Eventually.of_forall hnn)
    (iS.const_mul 4) (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3,
    integral_add i1 i2] at hmain
  -- variance bounds
  have v1 := var_le M.P X1 (memb _ m1 _ b1)
  have v2 := var_le M.P X2 (memb _ m2 _ b2)
  have v3 := var_le M.P X3 (memb _ m3 _ b3)
  -- second-moment bounds
  have iq : Integrable (fun o => ⟪M.ϕ o.1, q⟫_ℝ ^ 2) M.P :=
    intb _ ((mφ q).pow_const 2) _ (sq_bdd M hM hμ hlam (bφ q))
  have ip : Integrable (fun o => ⟪M.ϕ o.1, p⟫_ℝ ^ 2) M.P :=
    intb _ ((mφ p).pow_const 2) _ (sq_bdd M hM hμ hlam (bφ p))
  have smb : ∀ {f F : 𝒵 × 𝒳 × ℝ → ℝ} {c : ℝ}, (∀ᵐ o ∂M.P, |f o| ≤ c) →
      ∀ᵐ o ∂M.P, (f o * F o) ^ 2 ≤ c ^ 2 * F o ^ 2 := by
    intro f F c hf
    filter_upwards [hf] with o ho
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ho 2)
      (sq_nonneg _)
  have s1 : ∫ o, X1 o ^ 2 ∂M.P ≤ (κx * ‖d‖) ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m1.pow_const 2) _ (sq_bdd M hM hμ hlam b1))
      (iq.const_mul _) (smb (bψ d))
  have s2 : ∫ o, X2 o ^ 2 ∂M.P ≤ (κx * ‖g‖) ^ 2 * ⟪p, Sz M p⟫_ℝ := by
    rw [hP, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m2.pow_const 2) _ (sq_bdd M hM hμ hlam b2))
      (ip.const_mul _) (smb (bψ g))
  have s3 : ∫ o, X3 o ^ 2 ∂M.P ≤ (κz * ‖p‖) ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae (intb _ (m3.pow_const 2) _ (sq_bdd M hM hμ hlam b3))
      (iq.const_mul _) (smb (bφ p))
  have s4 : ∫ o, X4 o ^ 2 ∂M.P ≤ σbar ^ 2 * ⟪q, Sz M q⟫_ℝ := by
    rw [hQ, ← integral_const_mul]
    exact integral_mono_ae i4 (iq.const_mul _) (smb hres)
  -- operator bounds, now against `⟪g, S_x g⟫`
  have hGx : ⟪g, Sx M g⟫_ℝ = ∫ o, ⟪M.ψ o.2.1, g⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sx M hM g g]; congr 1; funext o; rw [real_inner_comm g (M.ψ o.2.1), sq]
  have hQq : ⟪q, Sz M q⟫_ℝ ≤ ⟪g, Sx M g⟫_ℝ := by
    have h1 := Rz_quad_le M hM hμ (S M g)
    have h2 := SRS_le_Sx M hM hμ g
    have e : ⟪S M g, Rz M μ (S M g)⟫_ℝ = ⟪Rz M μ (S M g), S M g⟫_ℝ := real_inner_comm _ _
    linarith
  have ig : Integrable (fun o => ⟪M.ψ o.2.1, g⟫_ℝ ^ 2) M.P :=
    intb _ ((mψ g).pow_const 2) _ (sq_bdd M hM hμ hlam (bψ g))
  have s2' : ∫ o, X2 o ^ 2 ∂M.P ≤ (κz * ‖p‖) ^ 2 * ⟪g, Sx M g⟫_ℝ := by
    rw [hGx, ← integral_const_mul]
    refine integral_mono_ae (intb _ (m2.pow_const 2) _ (sq_bdd M hM hμ hlam b2))
      (ig.const_mul _) ?_
    filter_upwards [smb (F := fun o => ⟪M.ψ o.2.1, g⟫_ℝ) (bφ p)] with o ho
    simp only [hX2] at ho ⊢
    rw [mul_comm (⟪M.ψ o.2.1, g⟫_ℝ)]; exact ho
  have hG0 : 0 ≤ ⟪g, Sx M g⟫_ℝ := by rw [hGx]; exact integral_nonneg fun o => sq_nonneg _
  have hk1 : (κx * ‖d‖) ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ (κx * ‖d‖) ^ 2 * ⟪g, Sx M g⟫_ℝ :=
    mul_le_mul_of_nonneg_left hQq (sq_nonneg _)
  have hk3 : (κz * ‖p‖) ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ (κz * ‖p‖) ^ 2 * ⟪g, Sx M g⟫_ℝ :=
    mul_le_mul_of_nonneg_left hQq (sq_nonneg _)
  have hk4 : σbar ^ 2 * ⟪q, Sz M q⟫_ℝ ≤ σbar ^ 2 * ⟪g, Sx M g⟫_ℝ :=
    mul_le_mul_of_nonneg_left hQq (sq_nonneg _)
  calc ∫ o, ⟪h, U M μ lam o⟫_ℝ * ⟪U M μ lam o, h⟫_ℝ ∂M.P
      ≤ 4 * (∫ o, (X1 o - ∫ o, X1 o ∂M.P) ^ 2 ∂M.P + ∫ o, (X2 o - ∫ o, X2 o ∂M.P) ^ 2 ∂M.P +
        ∫ o, (X3 o - ∫ o, X3 o ∂M.P) ^ 2 ∂M.P + ∫ o, X4 o ^ 2 ∂M.P) := hmain
    _ ≤ 4 * ((κx * ‖d‖) ^ 2 * ⟪g, Sx M g⟫_ℝ + (κz * ‖p‖) ^ 2 * ⟪g, Sx M g⟫_ℝ +
        (κz * ‖p‖) ^ 2 * ⟪g, Sx M g⟫_ℝ + σbar ^ 2 * ⟪g, Sx M g⟫_ℝ) := by
        gcongr
        · exact v1.trans (s1.trans hk1)
        · exact v2.trans s2'
        · exact v3.trans (s3.trans hk3)
        · exact s4.trans hk4
    _ = _ := by ring

lemma Sigma_pos (h : Hx) : 0 ≤ ⟪h, SigmaU M μ lam h⟫_ℝ := by
  haveI := hM.1
  obtain ⟨hUm, aU, haU⟩ := U_bounded M κx κz σbar hM μ lam hμ hlam
  have hint := integrable_outer M.P hUm hUm haU haU
  rw [SigmaU, inner_integral_outer M.P hint h h]
  exact integral_nonneg fun o => by rw [real_inner_comm h]; exact mul_self_nonneg _

end LWSigma

section CF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma eig_nonneg (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (s : ℕ) : 0 ≤ eigenvalue A s :=
  Real.iInf_nonneg fun _ => Real.iSup_nonneg fun x => hA x

lemma bdd_quad (B : E →L[ℝ] E) (V : Submodule ℝ E) :
    BddAbove (Set.range fun x : {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} => ⟪(x : E), B x⟫_ℝ) := by
  refine ⟨‖B‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc ⟪(x : E), B x⟫_ℝ ≤ ‖(x : E)‖ * ‖B x‖ := real_inner_le_norm _ _
    _ ≤ ‖(x : E)‖ * (‖B‖ * ‖(x : E)‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
    _ = ‖B‖ := by rw [x.2.2]; ring

/-- Weyl monotonicity for the min–max eigenvalues. -/
lemma eig_mono (A B : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ)
    (hAB : ∀ x, ⟪x, A x⟫_ℝ ≤ ⟪x, B x⟫_ℝ) (s : ℕ) : eigenvalue A s ≤ eigenvalue B s := by
  unfold eigenvalue
  refine ciInf_mono ⟨0, ?_⟩ fun V => ciSup_mono (bdd_quad B V.1) fun x => hAB x
  rintro _ ⟨V, rfl⟩
  exact Real.iSup_nonneg fun x => hA x

lemma eig_bdd_below (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (s : ℕ) :
    BddBelow (Set.range fun V : {V : Submodule ℝ E // FiniteDimensional ℝ V ∧
      Module.finrank ℝ V + 1 ≤ s} => ⨆ x : {x : E // x ∈ V.1ᗮ ∧ ‖x‖ = 1}, ⟪(x : E), A x⟫_ℝ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨V, rfl⟩
  exact Real.iSup_nonneg fun x => hA x

/-- `ν_s(T B T) ≤ L² ν_s(B)` for symmetric `T` with `‖T x‖ ≤ L ‖x‖`. -/
lemma eig_conj_le (T B : E →L[ℝ] E) (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hTL : ∀ x, ‖T x‖ ≤ L * ‖x‖) (hB : ∀ x, 0 ≤ ⟪x, B x⟫_ℝ) (s : ℕ) (hs : 1 ≤ s) :
    eigenvalue (T ∘L B ∘L T) s ≤ L ^ 2 * eigenvalue B s := by
  have hTBT : ∀ x, ⟪x, (T ∘L B ∘L T) x⟫_ℝ = ⟪T x, B (T x)⟫_ℝ := fun x => by
    simp only [ContinuousLinearMap.comp_apply]; rw [← hT]
  have hpos : ∀ x, 0 ≤ ⟪x, (T ∘L B ∘L T) x⟫_ℝ := fun x => by rw [hTBT]; exact hB _
  haveI : Nonempty {V : Submodule ℝ E // FiniteDimensional ℝ V ∧ Module.finrank ℝ V + 1 ≤ s} :=
    ⟨⟨⊥, inferInstance, by simp; omega⟩⟩
  unfold eigenvalue
  rw [Real.mul_iInf_of_nonneg (sq_nonneg L)]
  refine le_ciInf fun V' => ?_
  haveI := V'.2.1
  let V : Submodule ℝ E := V'.1.map (T : E →ₗ[ℝ] E)
  have hVf : FiniteDimensional ℝ V := inferInstance
  have hVr : Module.finrank ℝ V + 1 ≤ s :=
    (Nat.add_le_add_right (Submodule.finrank_map_le _ _) 1).trans V'.2.2
  refine (ciInf_le (eig_bdd_below _ hpos s) ⟨V, hVf, hVr⟩).trans ?_
  have hsup0 : 0 ≤ ⨆ x : {x : E // x ∈ V'.1ᗮ ∧ ‖x‖ = 1}, ⟪(x : E), B x⟫_ℝ :=
    Real.iSup_nonneg fun x => hB x
  rcases isEmpty_or_nonempty {x : E // x ∈ Vᗮ ∧ ‖x‖ = 1} with he | hne
  · rw [Real.iSup_of_isEmpty]; positivity
  refine ciSup_le fun x => ?_
  rw [hTBT]
  have hTx : T x ∈ V'.1ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have := (Submodule.mem_orthogonal V (x : E)).1 x.2.1 (T v) (Submodule.mem_map_of_mem hv)
    rw [← hT]; exact this
  have hnorm : ‖T x‖ ≤ L := by have := hTL x; rwa [x.2.2, mul_one] at this
  by_cases h0 : T x = 0
  · rw [h0]; simp; positivity
  set c := ‖T x‖ with hc
  have hcpos : 0 < c := norm_pos_iff.2 h0
  set u : E := c⁻¹ • T x with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hcpos.ne']
  have huV : u ∈ V'.1ᗮ := Submodule.smul_mem _ _ hTx
  have hTxu : T x = c • u := by rw [hu, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  have hle : ⟪u, B u⟫_ℝ ≤ ⨆ x : {x : E // x ∈ V'.1ᗮ ∧ ‖x‖ = 1}, ⟪(x : E), B x⟫_ℝ :=
    le_ciSup (f := fun x : {x : E // x ∈ V'.1ᗮ ∧ ‖x‖ = 1} => ⟪(x : E), B x⟫_ℝ)
      (bdd_quad B V'.1) ⟨u, huV, hu1⟩
  rw [hTxu, map_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have hc2 : c * c ≤ L ^ 2 := by nlinarith
  calc c * (c * ⟪u, B u⟫_ℝ) = (c * c) * ⟪u, B u⟫_ℝ := by ring
    _ ≤ L ^ 2 * ⨆ x : {x : E // x ∈ V'.1ᗮ ∧ ‖x‖ = 1}, ⟪(x : E), B x⟫_ℝ :=
      mul_le_mul hc2 hle (hB u) (sq_nonneg L)

lemma lwSq_le (A B : E →L[ℝ] E) {k : ℝ} (hk : 0 ≤ k) (m : ℕ)
    (hA : ∀ s, 1 ≤ s → 0 ≤ eigenvalue A s) (hAB : ∀ s, 1 ≤ s → eigenvalue A s ≤ k * eigenvalue B s)
    (hBs : Summable fun s : ℕ => if m < s then eigenvalue B s else 0) :
    localWidthSq A m ≤ k * localWidthSq B m := by
  unfold localWidthSq
  rw [← tsum_mul_left]
  have hle : ∀ s : ℕ, (if m < s then eigenvalue A s else 0) ≤
      k * (if m < s then eigenvalue B s else 0) := by
    intro s; split_ifs with h
    · exact hAB s (by omega)
    · simp
  have hA0 : ∀ s : ℕ, 0 ≤ (if m < s then eigenvalue A s else 0) := by
    intro s; split_ifs with h
    · exact hA s (by omega)
    · exact le_rfl
  apply Real.tsum_le_of_sum_range_le hA0
  intro N
  exact (Finset.sum_le_sum fun s _ => hle s).trans
    ((hBs.mul_left k).sum_le_tsum _ (fun s _ => (hA0 s).trans (hle s)))

end CF

section NZ

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar) {μ : ℝ} (hμ : 0 < μ)
include hM hμ

lemma A_quad (x : Hz) : ⟪x, (Rz M μ ∘L Rz M μ ∘L Sz M) x⟫_ℝ =
    ⟪Rz M μ x, Sz M (Rz M μ x)⟫_ℝ := by
  simp only [ContinuousLinearMap.comp_apply]
  rw [← Rz_sym M hM hμ x, Rz_Sz M hM hμ, ← Sz_Rz M hM hμ]

lemma A_pos (x : Hz) : 0 ≤ ⟪x, (Rz M μ ∘L Rz M μ ∘L Sz M) x⟫_ℝ := by
  rw [A_quad M hM hμ, real_inner_comm]; exact Sz_pos M hM _

lemma nz_nonneg : 0 ≤ nz M μ := by
  unfold nz posTrace localWidthSq
  refine tsum_nonneg fun s => ?_
  split_ifs
  · exact eig_nonneg _ (A_pos M hM hμ) s
  · exact le_rfl

/-- The effective dimension `n_z(µ)` is either `0` (non-summable eigenvalues, Lean convention) or
bounded below by a constant determined by the top eigenvalue of `S_z`. -/
lemma nz_lower {c : ℝ} (hc : 0 < c) (h1 : c ≤ eigenvalue (Sz M) 1) (hμ1 : μ ≤ 1) :
    nz M μ = 0 ∨ c / (2 * (κz ^ 2 + 1) ^ 2) ≤ nz M μ := by
  set A := Rz M μ ∘L Rz M μ ∘L Sz M with hA
  have hSzpos : ∀ x, 0 ≤ ⟪x, Sz M x⟫_ℝ := fun x => by
    rw [real_inner_comm]; exact Sz_pos M hM x
  have hbot : FiniteDimensional ℝ (⊥ : Submodule ℝ Hz) ∧
      Module.finrank ℝ (⊥ : Submodule ℝ Hz) + 1 ≤ 1 := ⟨inferInstance, by simp⟩
  have hle1 : eigenvalue (Sz M) 1 ≤ ⨆ x : {x : Hz // x ∈ (⊥ : Submodule ℝ Hz)ᗮ ∧ ‖x‖ = 1},
      ⟪(x : Hz), Sz M x⟫_ℝ :=
    ciInf_le (eig_bdd_below _ hSzpos 1) ⟨⊥, hbot⟩
  have hlt : c / 2 < ⨆ x : {x : Hz // x ∈ (⊥ : Submodule ℝ Hz)ᗮ ∧ ‖x‖ = 1},
      ⟪(x : Hz), Sz M x⟫_ℝ := by linarith
  rcases isEmpty_or_nonempty {x : Hz // x ∈ (⊥ : Submodule ℝ Hz)ᗮ ∧ ‖x‖ = 1} with he | hne
  · rw [Real.iSup_of_isEmpty] at hlt; linarith
  obtain ⟨w, hv⟩ := exists_lt_of_lt_ciSup hlt
  set v : Hz := (w : Hz) with hvw
  have hv1 : ‖v‖ = 1 := w.2.2
  set x := Sz M v + μ • v with hx
  have hRx : Rz M μ x = v := by
    unfold Rz
    refine inverse_apply_of_eq (Rz_unit M hM hμ) ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, hx]
  have hAx : ⟪x, A x⟫_ℝ = ⟪v, Sz M v⟫_ℝ := by rw [hA, A_quad M hM hμ, hRx]
  have hxn : ‖x‖ ≤ κz ^ 2 + 1 := by
    calc ‖x‖ ≤ ‖Sz M v‖ + ‖μ • v‖ := norm_add_le _ _
      _ ≤ κz ^ 2 * ‖v‖ + μ * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
          linarith [Sz_norm_le M hM v]
      _ ≤ κz ^ 2 + 1 := by rw [hv1]; linarith
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hAx; linarith
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set y := ‖x‖⁻¹ • x with hy
  have hy1 : ‖y‖ = 1 := by
    rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
  have hAy : ⟪y, A y⟫_ℝ = ‖x‖⁻¹ ^ 2 * ⟪v, Sz M v⟫_ℝ := by
    rw [hy, map_smul, inner_smul_left, inner_smul_right, hAx]; simp only [conj_trivial]; ring
  have hyv : c / (2 * (κz ^ 2 + 1) ^ 2) ≤ ⟪y, A y⟫_ℝ := by
    rw [hAy]
    have hk : 0 < κz ^ 2 + 1 := by positivity
    have h2 : 1 / (κz ^ 2 + 1) ^ 2 ≤ ‖x‖⁻¹ ^ 2 := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hxpos.le hxn 2)
    calc c / (2 * (κz ^ 2 + 1) ^ 2) = 1 / (κz ^ 2 + 1) ^ 2 * (c / 2) := by field_simp
      _ ≤ ‖x‖⁻¹ ^ 2 * ⟪v, Sz M v⟫_ℝ :=
        mul_le_mul h2 hv.le (by positivity) (by positivity)
  -- `ν₁(A) ≥ ⟪y, A y⟫`
  have hnu1 : ⟪y, A y⟫_ℝ ≤ eigenvalue A 1 := by
    unfold eigenvalue
    haveI : Nonempty {V : Submodule ℝ Hz // FiniteDimensional ℝ V ∧
        Module.finrank ℝ V + 1 ≤ 1} := ⟨⟨⊥, hbot⟩⟩
    refine le_ciInf fun V => ?_
    haveI := V.2.1
    have hV0 : Module.finrank ℝ V.1 = 0 := by have := V.2.2; omega
    have hVb : V.1 = ⊥ := Submodule.finrank_eq_zero.1 hV0
    have hyV : y ∈ V.1ᗮ := by rw [hVb, Submodule.bot_orthogonal_eq_top]; trivial
    exact le_ciSup (f := fun x : {x : Hz // x ∈ V.1ᗮ ∧ ‖x‖ = 1} => ⟪(x : Hz), A x⟫_ℝ)
      (bdd_quad A V.1) ⟨y, hyV, hy1⟩
  unfold nz posTrace localWidthSq
  by_cases hs : Summable fun s : ℕ => if 0 < s then eigenvalue A s else 0
  · right
    have := hs.le_tsum 1 (fun j _ => by
      split_ifs
      · exact eig_nonneg _ (A_pos M hM hμ) j
      · exact le_rfl)
    simp only [Nat.lt_irrefl, if_true, zero_lt_one] at this
    exact hyv.trans (hnu1.trans this)
  · left; exact tsum_eq_zero_of_not_summable hs


/-- Quadratic-form comparison for `B = (S_z+µ)^{-2} S_z` (all through `z = (S_z+µ)^{-1} x`). -/
lemma B_bounds (x : Hz) :
    μ ^ 2 * ⟪x, (Rz M μ ∘L Rz M μ ∘L Sz M) x⟫_ℝ ≤ ⟪x, Sz M x⟫_ℝ ∧
    4 * μ * ⟪x, (Rz M μ ∘L Rz M μ ∘L Sz M) x⟫_ℝ ≤ ‖x‖ ^ 2 ∧
    ⟪x, Sz M x⟫_ℝ ≤ (κz ^ 2 + μ) ^ 2 * ⟪x, (Rz M μ ∘L Rz M μ ∘L Sz M) x⟫_ℝ := by
  rw [A_quad M hM hμ]
  set z := Rz M μ x with hz
  have hx : x = Sz M z + μ • z := by rw [hz, Sz_Rz M hM hμ]; abel
  set a := ⟪z, Sz M z⟫_ℝ with ha
  set b := ⟪Sz M z, Sz M z⟫_ℝ with hb
  set c3 := ⟪Sz M z, Sz M (Sz M z)⟫_ℝ with hc3
  set w := ⟪z, z⟫_ℝ with hw
  have ha0 : 0 ≤ a := by rw [ha, real_inner_comm]; exact Sz_pos M hM z
  have hb0 : 0 ≤ b := real_inner_self_nonneg
  have hc0 : 0 ≤ c3 := by rw [hc3, real_inner_comm]; exact Sz_pos M hM _
  have hw0 : 0 ≤ w := real_inner_self_nonneg
  have hsym : ⟪z, Sz M (Sz M z)⟫_ℝ = b := by rw [← Sz_sym M hM]
  have hza : ⟪Sz M z, z⟫_ℝ = a := real_inner_comm _ _
  have hxSx : ⟪x, Sz M x⟫_ℝ = c3 + 2 * μ * b + μ ^ 2 * a := by
    rw [hx]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [hsym]
    simp only [← hb, ← ha, ← hc3, hza]
    ring
  have hxx : ‖x‖ ^ 2 = b + 2 * μ * a + μ ^ 2 * w := by
    rw [← real_inner_self_eq_norm_sq, hx]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    simp only [← hb, ← ha, ← hw, hza]
    ring
  -- Cauchy–Schwarz `a² ≤ w b`
  have hcs : a ^ 2 ≤ w * b := by
    have h := abs_real_inner_le_norm z (Sz M z)
    have h2 : a ^ 2 ≤ (‖z‖ * ‖Sz M z‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h2
    exact h2
  -- `c3 ≤ κz² b` and `b ≤ κz² a`
  have hκz0 : 0 ≤ κz := hM.2.2.2.2.1.le
  have hSn : ∀ y : Hz, ‖Sz M y‖ ≤ κz ^ 2 * ‖y‖ := Sz_norm_le M hM
  have hc3b : c3 ≤ κz ^ 2 * b := by
    have h1 := real_inner_le_norm (Sz M z) (Sz M (Sz M z))
    have h2 := hSn (Sz M z)
    have hbn : b = ‖Sz M z‖ ^ 2 := real_inner_self_eq_norm_sq _
    calc c3 ≤ ‖Sz M z‖ * ‖Sz M (Sz M z)‖ := h1
      _ ≤ ‖Sz M z‖ * (κz ^ 2 * ‖Sz M z‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = κz ^ 2 * b := by rw [hbn]; ring
  have hba : b ≤ κz ^ 2 * a := by
    have h := cs_pos (Sz M) (Sz_pos M hM) (Sz_sym M hM) z (Sz M z)
    -- h : b ^ 2 ≤ ⟪Sz z, z⟫ * ⟪Sz (Sz z), Sz z⟫
    rw [← real_inner_comm (Sz M (Sz M z)) (Sz M z)] at h
    simp only [← hb, ← hc3, hza] at h
    have h' : b ^ 2 ≤ a * (κz ^ 2 * b) := h.trans (mul_le_mul_of_nonneg_left hc3b ha0)
    rcases hb0.lt_or_eq with hbp | hbz
    · nlinarith
    · rw [← hbz]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hxSx]; nlinarith
  · rw [hxx]
    have h1 : (2 * μ * a) ^ 2 ≤ (b + μ ^ 2 * w) ^ 2 := by
      have : (2 * μ * a) ^ 2 = 4 * μ ^ 2 * a ^ 2 := by ring
      rw [this]
      have h4 : 4 * μ ^ 2 * a ^ 2 ≤ 4 * μ ^ 2 * (w * b) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      nlinarith [sq_nonneg (b - μ ^ 2 * w)]
    have h2 : 2 * μ * a ≤ b + μ ^ 2 * w :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
    linarith
  · rw [hxSx]
    have : c3 + 2 * μ * b ≤ κz ^ 2 * (κz ^ 2 * a) + 2 * μ * (κz ^ 2 * a) := by
      have := mul_le_mul_of_nonneg_left hba (by positivity : (0:ℝ) ≤ 2 * μ)
      have h2 := mul_le_mul_of_nonneg_left hba (sq_nonneg κz)
      linarith
    nlinarith

end NZ

end UniformKIV.D1

namespace UniformKIV.BGCA

open UniformKIV UniformKIV.D1

section Shift

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)

/-- The population bootstrap summand at an observation. -/
noncomputable def Wv (μ lam : ℝ) (o : 𝒵 × 𝒳 × ℝ) : Hx :=
  TmlInv M μ lam
    (Sstar M (Rz M μ ((o.2.2 - ⟪hml M μ lam, M.ψ o.2.1⟫_ℝ) • M.ϕ o.1)) +
      outer (M.ψ o.2.1) (M.ϕ o.1) (Rz M μ (S M (M.h0 - hml M μ lam))) -
      Sstar M (Rz M μ (Szi M o (Rz M μ (S M (M.h0 - hml M μ lam))))))

/-- The constant shift between `U` and the bootstrap summand. -/
noncomputable def cshift (μ lam : ℝ) : Hx :=
  TmlInv M μ lam (Sstar M (Rz M μ (Sz M (Rz M μ (S M (M.h0 - hml M μ lam))))) -
    (2 : ℝ) • Sstar M (Rz M μ (S M (M.h0 - hml M μ lam))))

include hM hμ hlam in
lemma U_eq (o : 𝒵 × 𝒳 × ℝ) : U M μ lam o = Wv M μ lam o + cshift M μ lam := by
  set d := M.h0 - hml M μ lam with hd
  have hU : U M μ lam o = TmlInv M μ lam (Mi M μ o d + ContinuousLinearMap.adjoint (Mi M μ o) d +
      Ni M μ o d + Sstar M (Rz M μ (resid M o • M.ϕ o.1))) := by
    simp only [U, ContinuousLinearMap.add_apply, map_add, hd]
  have e1 : Mi M μ o d = Sstar M (Rz M μ (⟪M.ψ o.2.1, d⟫_ℝ • M.ϕ o.1 - S M d)) := by
    show Sstar M (Rz M μ (outer (M.ϕ o.1) (M.ψ o.2.1) d - S M d)) = _
    rw [outer_apply]
  have e2 := adj_Mi M hM hμ hlam o d
  have e3 : Ni M μ o d = Sstar M (Rz M μ (Sz M (Rz M μ (S M d)) -
      ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • M.ϕ o.1)) := by
    show Sstar M (Rz M μ (Sz M (Rz M μ (S M d)) - outer (M.ϕ o.1) (M.ϕ o.1) (Rz M μ (S M d)))) = _
    rw [outer_apply]
  have e4 : outer (M.ψ o.2.1) (M.ϕ o.1) (Rz M μ (S M d)) =
      ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • M.ψ o.2.1 := outer_apply _ _ _
  have e5 : Szi M o (Rz M μ (S M d)) = ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • M.ϕ o.1 := by
    show outer (M.ϕ o.1) (M.ϕ o.1) _ = _
    rw [outer_apply]
  have e6 : resid M o = o.2.2 - ⟪M.h0, M.ψ o.2.1⟫_ℝ := rfl
  have e7 : ⟪M.ψ o.2.1, d⟫_ℝ = ⟪M.h0, M.ψ o.2.1⟫_ℝ - ⟪hml M μ lam, M.ψ o.2.1⟫_ℝ := by
    rw [hd, inner_sub_right, real_inner_comm (M.ψ o.2.1), real_inner_comm (M.ψ o.2.1)]
  rw [hU, Wv, cshift, ← hd, ← map_add, e1, e2, e3, e4, e5, e6, e7]
  congr 1
  simp only [map_sub, map_add, map_smul, sub_smul, smul_sub, two_smul]
  abel

include hM in
lemma Vpop_sub (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (hμ : 0 < μ) (hlam : 0 < lam) (i j : Fin n) :
    Vpop M n D μ lam i - Vpop M n D μ lam j = U M μ lam (D i) - U M μ lam (D j) := by
  rw [U_eq M hM hμ hlam, U_eq M hM hμ hlam]
  show Wv M μ lam (D i) - Wv M μ lam (D j) = _
  abel

include hM in
lemma ZB_eq (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (hμ : 0 < μ) (hlam : 0 < lam)
    (hm : Fin n → Fin n → ℝ) :
    ZB M n D μ lam hm = (n : ℝ)⁻¹ • ∑ i, ∑ j, (hm i j / Real.sqrt 2) •
      (U M μ lam (D i) - U M μ lam (D j)) := by
  unfold ZB
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Vpop_sub M hM n D hμ hlam]

end Shift

section Eig

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma eig_le_top (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x, ⟪x, A x⟫_ℝ ≤ c * ‖x‖ ^ 2) (s : ℕ) (hs : 1 ≤ s) : eigenvalue A s ≤ c := by
  unfold eigenvalue
  have hV : FiniteDimensional ℝ (⊥ : Submodule ℝ E) ∧ Module.finrank ℝ (⊥ : Submodule ℝ E) + 1 ≤ s :=
    ⟨inferInstance, by simp; omega⟩
  refine (ciInf_le (eig_bdd_below A hA s) ⟨⊥, hV⟩).trans ?_
  refine Real.iSup_le (fun x => ?_) hc0
  have := hc x
  rw [x.2.2] at this
  simpa using this

lemma lwSq_nonneg (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) (m : ℕ) : 0 ≤ localWidthSq A m :=
  tsum_nonneg fun s => by split_ifs; exacts [eig_nonneg A hA s, le_rfl]

lemma lwSq0_le (A : E →L[ℝ] E) (hA : ∀ x, 0 ≤ ⟪x, A x⟫_ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ x, ⟪x, A x⟫_ℝ ≤ c * ‖x‖ ^ 2) (m0 : ℕ) :
    localWidthSq A 0 ≤ m0 * c + localWidthSq A m0 := by
  classical
  set f : ℕ → ℝ := fun s => if 0 < s then eigenvalue A s else 0 with hf
  set g : ℕ → ℝ := fun s => if m0 < s then eigenvalue A s else 0 with hg
  set h : ℕ → ℝ := fun s => if 0 < s ∧ s ≤ m0 then eigenvalue A s else 0 with hh
  have hfgh : f = fun s => g s + h s := by
    funext s; simp only [hf, hg, hh]
    by_cases h1 : m0 < s
    · have : 0 < s := lt_of_le_of_lt (Nat.zero_le _) h1
      simp [h1, this, not_le.2 h1]
    · by_cases h2 : 0 < s
      · simp [h1, h2, not_lt.1 h1]
      · simp [h1, h2]
  have hf0 : ∀ s, 0 ≤ f s := fun s => by simp only [hf]; split_ifs; exacts [eig_nonneg A hA s, le_rfl]
  have hg0 : ∀ s, 0 ≤ g s := fun s => by simp only [hg]; split_ifs; exacts [eig_nonneg A hA s, le_rfl]
  have hhfin : ∀ s ∉ Finset.range (m0 + 1), h s = 0 := by
    intro s hs; simp only [Finset.mem_range, not_lt] at hs
    simp only [hh]; rw [if_neg]; omega
  have hhs : Summable h := summable_of_ne_finset_zero hhfin
  have hhsum : ∑' s, h s ≤ m0 * c := by
    rw [tsum_eq_sum hhfin]
    calc ∑ s ∈ Finset.range (m0 + 1), h s ≤ ∑ s ∈ Finset.range (m0 + 1),
          (if 0 < s then c else 0) := by
          refine Finset.sum_le_sum fun s _ => ?_
          simp only [hh]
          split_ifs with h1 h2 h2
          · exact eig_le_top A hA hc0 hc s h2
          · exact absurd h1.1 h2
          · exact eig_nonneg A hA s |>.trans (le_of_eq rfl) |> fun _ => hc0
          · exact le_rfl
      _ = m0 * c := by
          rw [Finset.sum_range_succ', if_neg (lt_irrefl 0), add_zero]
          simp
  have hL : localWidthSq A 0 = ∑' s, f s := by
    unfold localWidthSq; rfl
  have hR : localWidthSq A m0 = ∑' s, g s := by
    unfold localWidthSq; rfl
  rw [hL, hR]
  by_cases hfs : Summable f
  · have hgs : Summable g := Summable.of_nonneg_of_le hg0 (fun s => by
      rw [hfgh]; have := (show 0 ≤ h s by simp only [hh]; split_ifs; exacts [eig_nonneg A hA s, le_rfl])
      linarith) hfs
    rw [hfgh, hgs.tsum_add hhs]
    linarith
  · rw [tsum_eq_zero_of_not_summable hfs]
    have : 0 ≤ ∑' s, g s := tsum_nonneg hg0
    have : 0 ≤ (m0 : ℝ) * c := by positivity
    linarith

end Eig

section Markov

lemma markov_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] {S : Set (α × β)} (hS : MeasurableSet S) {c t : ℝ}
    (hc : 0 < c) (ht : ((P ⊗ₘ κ) S).toReal ≤ t) :
    (P {x | c < (κ x (Prod.mk x ⁻¹' S)).toReal}).toReal ≤ t / c := by
  have hg : Measurable fun x => κ x (Prod.mk x ⁻¹' S) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS
  have hsub : {x | c < (κ x (Prod.mk x ⁻¹' S)).toReal} ⊆
      {x | ENNReal.ofReal c ≤ κ x (Prod.mk x ⁻¹' S)} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hx.le
  have hm := meas_ge_le_lintegral_div (μ := P) hg.aemeasurable (ENNReal.ofReal_pos.2 hc).ne'
    ENNReal.ofReal_ne_top
  rw [← Measure.compProd_apply hS] at hm
  have hfin : (P ⊗ₘ κ) S ≠ ⊤ := measure_ne_top _ _
  calc (P {x | c < (κ x (Prod.mk x ⁻¹' S)).toReal}).toReal
      ≤ (P {x | ENNReal.ofReal c ≤ κ x (Prod.mk x ⁻¹' S)}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ((P ⊗ₘ κ) S / ENNReal.ofReal c).toReal :=
        ENNReal.toReal_mono (ENNReal.div_ne_top hfin (ENNReal.ofReal_pos.2 hc).ne') hm
    _ = ((P ⊗ₘ κ) S).toReal / c := by
        rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hc.le]
    _ ≤ t / c := div_le_div_of_nonneg_right ht hc.le

end Markov

section LGCcopy

theorem log_le_rpow_ev (c k δ : ℝ) (hc : 0 < c) (hk : 0 ≤ k) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (c * (n : ℝ) ^ k) ≤ (n : ℝ) ^ δ := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (|Real.log c| + 2 * k / δ + 1), eventually_ge_atTop 1]
    with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set t := (n : ℝ) ^ (δ / 2) with ht_def
  have hlog : Real.log (c * (n : ℝ) ^ k) = Real.log c + k * Real.log n := by
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hn0 k).ne', Real.log_rpow hn0]
  have hl : Real.log n ≤ t / (δ / 2) := Real.log_le_rpow_div hn0.le (by positivity)
  have htt : (n : ℝ) ^ δ = t * t := by
    rw [ht_def, ← Real.rpow_add hn0]; ring_nf
  have hA : 0 ≤ 2 * k / δ := by positivity
  have hkl : k * Real.log n ≤ 2 * k / δ * t := by
    have := mul_le_mul_of_nonneg_left hl hk
    calc k * Real.log n ≤ k * (t / (δ / 2)) := this
      _ = 2 * k / δ * t := by field_simp
  rw [hlog, htt]
  have hlc := le_abs_self (Real.log c)
  have ht1 : 1 ≤ t := by linarith [abs_nonneg (Real.log c)]
  nlinarith [abs_nonneg (Real.log c)]


theorem termA (C2 B0 ρx γ lam n m sS sX b : ℝ) (hlam0 : 0 < lam) (hρ1 : 1 < ρx)
    (hγ : γ = 1 / (2 * ρx - 2) - 1 / 2) (hγ0 : 0 < γ) (hn : 1 ≤ n) (hb : 0 ≤ b)
    (hm1 : lam ^ (-(ρx - 1)) * n ^ b ≤ m) (hsX : sX ≤ B0 * m ^ (-γ))
    (hsS : sS ≤ C2 / lam * sX) (hC2 : 0 ≤ C2) (hB0 : 0 ≤ B0) :
    sS ≤ C2 * B0 * lam ^ (-ρx / 2) * n ^ (-(b * γ)) := by
  have hn0 : 0 < n := by linarith
  have hx0 : 0 < lam ^ (-(ρx - 1)) * n ^ b :=
    mul_pos (Real.rpow_pos_of_pos hlam0 _) (Real.rpow_pos_of_pos hn0 _)
  have h1 : m ^ (-γ) ≤ (lam ^ (-(ρx - 1)) * n ^ b) ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos hx0 hm1 (by linarith)
  have h2 : (lam ^ (-(ρx - 1)) * n ^ b) ^ (-γ) = lam ^ (1 - ρx / 2) * n ^ (-(b * γ)) := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hlam0 _).le (Real.rpow_pos_of_pos hn0 _).le,
      ← Real.rpow_mul hlam0.le, ← Real.rpow_mul hn0.le]
    have hne : ρx - 1 ≠ 0 := by linarith
    congr 2
    · rw [hγ, show 2 * ρx - 2 = 2 * (ρx - 1) by ring]; field_simp; ring
    · ring
  have h3 : C2 / lam * lam ^ (1 - ρx / 2) = C2 * lam ^ (-ρx / 2) := by
    rw [show (1 - ρx / 2) = 1 + (-ρx / 2) by ring, Real.rpow_add hlam0, Real.rpow_one]
    field_simp
  calc sS ≤ C2 / lam * sX := hsS
    _ ≤ C2 / lam * (B0 * m ^ (-γ)) := mul_le_mul_of_nonneg_left hsX (div_nonneg hC2 hlam0.le)
    _ ≤ C2 / lam * (B0 * (lam ^ (1 - ρx / 2) * n ^ (-(b * γ)))) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hB0)
          (div_nonneg hC2 hlam0.le)
    _ = C2 * B0 * lam ^ (-ρx / 2) * n ^ (-(b * γ)) := by
        rw [show C2 / lam * (B0 * (lam ^ (1 - ρx / 2) * n ^ (-(b * γ)))) =
          (C2 / lam * lam ^ (1 - ρx / 2)) * B0 * n ^ (-(b * γ)) by ring, h3]; ring

end LGCcopy

end UniformKIV.BGCA

namespace UniformKIV.BGCA

theorem rateX (Mt C4 K ε ρx lam mu n m b σ0 : ℝ) (hMt : 0 ≤ Mt) (hC4 : 0 ≤ C4) (hK : 0 < K)
    (hρ1 : 1 < ρx) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 < mu) (hn : 1 ≤ n)
    (hm0 : 0 ≤ m) (hm2 : m ≤ 2 * (lam ^ (-(ρx - 1)) * n ^ b)) (hσ0 : 0 ≤ σ0)
    (hσ : σ0 ≤ C4 * lam ^ (-ρx)) (ht3 : mu ^ (-1 : ℝ) ≤ K * n ^ (1 - ε)) (hε : 0 < ε) :
    m * ((Mt / Real.sqrt (lam * mu)) ^ 2 * σ0 / n + (Mt / Real.sqrt (lam * mu)) ^ 4 / n ^ 2) ≤
      2 * (Mt ^ 2 * C4 * K + Mt ^ 4 * K ^ 2) * lam ^ (-2 * ρx) * n ^ (b - ε) := by
  have hn0 : 0 < n := by linarith
  set P := lam ^ (-ρx) with hP
  set N := n ^ b with hN
  have hP0 : 0 < P := Real.rpow_pos_of_pos hlam0 _
  have hN0 : 0 < N := Real.rpow_pos_of_pos hn0 _
  have hlm : 0 < lam * mu := mul_pos hlam0 hmu0
  have e2 : (Mt / Real.sqrt (lam * mu)) ^ 2 = Mt ^ 2 / (lam * mu) := by
    rw [div_pow, Real.sq_sqrt hlm.le]
  have e4 : (Mt / Real.sqrt (lam * mu)) ^ 4 = Mt ^ 4 / (lam * mu) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, e2, div_pow]; ring
  have eA : lam ^ (-(ρx - 1)) = P * lam := by
    rw [show -(ρx - 1) = -ρx + 1 by ring, Real.rpow_add hlam0, Real.rpow_one]
  have eP2 : lam ^ (-2 * ρx) = P * P := by
    rw [hP, ← Real.rpow_add hlam0]; ring_nf
  have hmu1 : 1 / mu ≤ K * n ^ (1 - ε) := by rwa [Real.rpow_neg_one, ← one_div] at ht3
  have hn1e : n ^ (1 - ε) = n * n ^ (-ε) := by
    rw [show 1 - ε = 1 + -ε by ring, Real.rpow_add hn0, Real.rpow_one]
  have hnbe : n ^ (b - ε) = N * n ^ (-ε) := by
    rw [show b - ε = b + -ε by ring, Real.rpow_add hn0]
  have hne0 : 0 < n ^ (-ε) := Real.rpow_pos_of_pos hn0 _
  have hne1 : n ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hlamP : 1 / lam ≤ P := by
    rw [hP, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1.le (by linarith)
  have hmu1' : 1 / mu ≤ K * (n * n ^ (-ε)) := by rw [← hn1e]; exact hmu1
  -- first term
  have t1 : m * (Mt ^ 2 / (lam * mu) * σ0 / n) ≤ 2 * Mt ^ 2 * C4 * K * (P * P) * (N * n ^ (-ε)) := by
    calc m * (Mt ^ 2 / (lam * mu) * σ0 / n) ≤ (2 * (P * lam * N)) *
          (Mt ^ 2 / (lam * mu) * (C4 * P) / n) := by
          rw [← eA]
          apply mul_le_mul hm2 _ (by positivity) (by positivity)
          gcongr
      _ = 2 * Mt ^ 2 * C4 * (P * P) * N * (1 / mu) / n := by field_simp
      _ ≤ 2 * Mt ^ 2 * C4 * (P * P) * N * (K * (n * n ^ (-ε))) / n := by gcongr
      _ = 2 * Mt ^ 2 * C4 * K * (P * P) * (N * n ^ (-ε)) := by field_simp
  -- second term
  have t2 : m * (Mt ^ 4 / (lam * mu) ^ 2 / n ^ 2) ≤ 2 * Mt ^ 4 * K ^ 2 * (P * P) * (N * n ^ (-ε)) := by
    have hmu2 : (1 / mu) ^ 2 ≤ (K * (n * n ^ (-ε))) ^ 2 := pow_le_pow_left₀ (by positivity) hmu1' 2
    have hsq : n ^ (-ε) * n ^ (-ε) ≤ n ^ (-ε) := by nlinarith
    calc m * (Mt ^ 4 / (lam * mu) ^ 2 / n ^ 2) ≤ (2 * (P * lam * N)) *
          (Mt ^ 4 / (lam * mu) ^ 2 / n ^ 2) := by
          rw [← eA]; exact mul_le_mul_of_nonneg_right hm2 (by positivity)
      _ = 2 * Mt ^ 4 * P * N * (1 / lam) * (1 / mu) ^ 2 / n ^ 2 := by field_simp
      _ ≤ 2 * Mt ^ 4 * P * N * P * (K * (n * n ^ (-ε))) ^ 2 / n ^ 2 := by gcongr
      _ = 2 * Mt ^ 4 * K ^ 2 * (P * P) * N * (n ^ (-ε) * n ^ (-ε)) := by field_simp
      _ ≤ 2 * Mt ^ 4 * K ^ 2 * (P * P) * N * n ^ (-ε) := by gcongr
      _ = 2 * Mt ^ 4 * K ^ 2 * (P * P) * (N * n ^ (-ε)) := by ring
  rw [e2, e4, eP2, hnbe, mul_add]
  have : m * (Mt ^ 2 / (lam * mu) * σ0 / n) = m * (Mt ^ 2 / (lam * mu) * σ0 / n) := rfl
  calc m * (Mt ^ 2 / (lam * mu) * σ0 / n) + m * (Mt ^ 4 / (lam * mu) ^ 2 / n ^ 2)
      ≤ 2 * Mt ^ 2 * C4 * K * (P * P) * (N * n ^ (-ε)) +
        2 * Mt ^ 4 * K ^ 2 * (P * P) * (N * n ^ (-ε)) := add_le_add t1 t2
    _ = _ := by ring

end UniformKIV.BGCA

set_option maxHeartbeats 1600000 in
open UniformKIV UniformKIV.D1 UniformKIV.BGCA in
theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4) :
    ∃ (a K : ℝ), 0 < a ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ ν : Measure Hx, IsGaussianWithCov ν (SigmaU M (μ n) (lam n)) →
      ∃ κ : Kernel (Fin n → 𝒵 × 𝒳 × ℝ) ((Fin n → Fin n → ℝ) × Hx),
        IsMarkovKernel κ ∧ (∀ D, (κ D).map Prod.fst = multLaw n) ∧
        (∀ D, (κ D).map Prod.snd = ν) ∧
        (sampleLaw M n {D | 1 / (2 * (n : ℝ)) < (κ D {p | K * (n : ℝ) ^ (-a) *
          Real.sqrt (mtilde M (μ n) (lam n)) <
          ‖p.2 - ZB M n D (μ n) (lam n) p.1‖}).toReal}).toReal ≤ 1 / (2 * (n : ℝ)) := by
  haveI := hM.1
  obtain ⟨C1, hC1, hcoup⟩ := UniformKIV.bootstrap_hilbert_coupling
  obtain ⟨C2, hC2, hlw⟩ := UniformKIV.localWidth_Sigma_asymptotic M κx κz σbar σlow hM hNF
    α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias
    hTable2 hTable3
  obtain ⟨Mt, hMt, hU⟩ := UniformKIV.U_norm_asymptotic M κx κz σbar σlow hM hNF
    α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias
    hTable2 hTable3
  obtain ⟨C3, hC3, hcovop⟩ := UniformKIV.cov_op_upper_asymptotic M κx κz σbar σlow hM hNF
    α w0 hA1 β r hA2 hWS ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias
    hTable2 hTable3
  obtain ⟨cm, hcm⟩ := hA3
  obtain ⟨c1, c2, hD1'⟩ := hD1
  obtain ⟨ε, hε, K, hK, hT2⟩ := hTable2
  have hcm0 : 0 < cm := (hcm 0).1
  have hρ1 : 1 < ρx := hGx.1
  have hωx : 0 < ωx := hGx.2.2.1
  have hcux : 0 < cux := lt_of_lt_of_le hGx.2.2.2.1 hGx.2.2.2.2.1
  have hα1 : α ≤ 1 := hA1.2.1
  have hρ2 : ρx < 2 := by
    have h := hTable3.1
    have : 1 ≤ 1 / ι := by rw [le_div_iff₀ hι0]; linarith
    linarith
  set γ := 1 / (2 * ρx - 2) - 1 / 2 with hγ
  have hγ0 : 0 < γ := by
    rw [hγ]
    have h2 : 0 < 2 * ρx - 2 := by linarith
    have : 1 / 2 < 1 / (2 * ρx - 2) := by
      rw [div_lt_div_iff₀ (by norm_num) h2]; linarith
    linarith
  set b := ε / 8 with hb
  have hb0 : 0 < b := by positivity
  set e := min (b * γ) (7 * ε / 32) with he
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  set a0 := e / 2 with ha0
  have ha00 : 0 < a0 := by positivity
  set B0 := Real.sqrt (cux * ωx * ((ρx - 1) / (2 - ρx))) with hB0
  set C4 := 2 * C3 + C2 ^ 2 * B0 ^ 2 with hC4
  have hC40 : 0 ≤ C4 := by positivity
  set Q := 2 * (Mt ^ 2 * C4 * K + Mt ^ 4 * K ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set K0 := C1 * (Q ^ ((1 : ℝ) / 4) + C2 * B0 + 1) / Real.sqrt cm with hK0
  have hK00 : 0 < K0 := by
    have : 0 < Q ^ ((1 : ℝ) / 4) + C2 * B0 + 1 := by positivity
    exact div_pos (mul_pos hC1 this) (Real.sqrt_pos.2 hcm0)
  refine ⟨a0, K0, ha00, hK00, ?_⟩
  filter_upwards [hlw, hU, hcovop, eventually_ge_atTop 2,
    log_le_rpow_ev 48 2 (e / 3) (by norm_num) (by norm_num) (by positivity)]
    with n hlwn hUn hcovn hn hlogn
  intro ν hν
  obtain ⟨hUmeas, hU0, hUbd⟩ := hUn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hμ0, hμ1, hl0, hl1, -⟩ := hD1' n
  have hμl : μ n ≤ lam n := by
    rw [hregime n]
    have := Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1.le hι1
    rwa [Real.rpow_one] at this
  obtain ⟨-, -, ht3, -⟩ := hT2 n (by omega)
  have hmt := (hcm n).2
  -- the projection dimension
  set x := lam n ^ (-(ρx - 1)) * (n : ℝ) ^ b with hx
  have hL1 : 1 ≤ lam n ^ (-(ρx - 1)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl0 hl1.le (by linarith)
  have hx1 : 1 ≤ x := by
    have e2 : 1 ≤ (n : ℝ) ^ b := Real.one_le_rpow hn1 hb0.le
    nlinarith
  set m := ⌈x⌉₊ with hm
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.2 (by linarith)
  have hmx : x ≤ (m : ℝ) := Nat.le_ceil x
  have hmx2 : (m : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x); linarith
  have hsx : localWidth (Sx M) m ≤ B0 * (m : ℝ) ^ (-γ) := by
    have := (UniformKIV.localWidth_polyDecay (Sx M) ρx ωx clx cux hGx hρ2 m hm1).2
    rw [hγ]; convert this using 3; ring
  have hA := termA C2 B0 ρx γ (lam n) n m _ _ b hl0 hρ1 hγ hγ0 hn1 hb0.le hmx hsx (hlwn m hm1)
    hC2.le (Real.sqrt_nonneg _)
  -- the trace of Σ
  set Sg := SigmaU M (μ n) (lam n) with hSg
  have hSgpos : ∀ h, 0 ≤ ⟪h, Sg h⟫_ℝ := Sigma_pos M hM hμ0 hl0
  have hSgtop : ∀ h, ⟪h, Sg h⟫_ℝ ≤ C3 / lam n * ‖h‖ ^ 2 := hcovn
  set m0 := ⌈lam n ^ (-(ρx - 1))⌉₊ with hm0
  have hm01 : 1 ≤ m0 := Nat.one_le_ceil_iff.2 (by linarith)
  have hm0x : lam n ^ (-(ρx - 1)) ≤ (m0 : ℝ) := Nat.le_ceil _
  have hm0x2 : (m0 : ℝ) ≤ 2 * lam n ^ (-(ρx - 1)) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ lam n ^ (-(ρx - 1))); linarith
  have hsx0 : localWidth (Sx M) m0 ≤ B0 * (m0 : ℝ) ^ (-γ) := by
    have := (UniformKIV.localWidth_polyDecay (Sx M) ρx ωx clx cux hGx hρ2 m0 hm01).2
    rw [hγ]; convert this using 3; ring
  have hA0 := termA C2 B0 ρx γ (lam n) 1 m0 _ _ 0 hl0 hρ1 hγ hγ0 le_rfl le_rfl
    (by rw [Real.rpow_zero, mul_one]; exact hm0x) hsx0 (hlwn m0 hm01) hC2.le (Real.sqrt_nonneg _)
  rw [Real.one_rpow, mul_one] at hA0
  have hlw0 : localWidthSq Sg m0 ≤ C2 ^ 2 * B0 ^ 2 * lam n ^ (-ρx) := by
    have h0 := lwSq_nonneg Sg hSgpos m0
    have hsq : localWidthSq Sg m0 = (localWidth Sg m0) ^ 2 := by
      unfold localWidth; rw [Real.sq_sqrt h0]
    have hlwn0 : 0 ≤ localWidth Sg m0 := Real.sqrt_nonneg _
    rw [hsq]
    calc localWidth Sg m0 ^ 2 ≤ (C2 * B0 * lam n ^ (-ρx / 2)) ^ 2 :=
          pow_le_pow_left₀ hlwn0 hA0 2
      _ = C2 ^ 2 * B0 ^ 2 * lam n ^ (-ρx) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (lam n ^ (-ρx / 2)) 2, ← Real.rpow_mul hl0.le]
          norm_num
  have htr : localWidthSq Sg 0 ≤ C4 * lam n ^ (-ρx) := by
    have h1 := lwSq0_le Sg hSgpos (by positivity) hSgtop m0
    have h2 : (m0 : ℝ) * (C3 / lam n) ≤ 2 * C3 * lam n ^ (-ρx) := by
      have e : lam n ^ (-(ρx - 1)) / lam n = lam n ^ (-ρx) := by
        rw [show -(ρx - 1) = -ρx + 1 by ring, Real.rpow_add hl0, Real.rpow_one]; field_simp
      calc (m0 : ℝ) * (C3 / lam n) ≤ 2 * lam n ^ (-(ρx - 1)) * (C3 / lam n) :=
            mul_le_mul_of_nonneg_right hm0x2 (by positivity)
        _ = 2 * C3 * (lam n ^ (-(ρx - 1)) / lam n) := by ring
        _ = 2 * C3 * lam n ^ (-ρx) := by rw [e]
    calc localWidthSq Sg 0 ≤ (m0 : ℝ) * (C3 / lam n) + localWidthSq Sg m0 := h1
      _ ≤ 2 * C3 * lam n ^ (-ρx) + C2 ^ 2 * B0 ^ 2 * lam n ^ (-ρx) := add_le_add h2 hlw0
      _ = C4 * lam n ^ (-ρx) := by rw [hC4]; ring
  have htr0 : 0 ≤ localWidthSq Sg 0 := lwSq_nonneg Sg hSgpos 0
  -- the law of U
  set U' := U M (μ n) (lam n) with hU'
  set ρ := M.P.map U' with hρ
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hUmeas.aemeasurable
  set a := Mt / Real.sqrt (lam n * μ n) with ha
  have hbd : ∀ᵐ y ∂ρ, ‖y‖ ≤ a :=
    (ae_map_iff hUmeas.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 hUbd
  have hmean : ∫ y, y ∂ρ = 0 := by
    rw [hρ, integral_map (f := fun y : Hx => y) hUmeas.aemeasurable aestronglyMeasurable_id]
    exact hU0
  have hcov : ∫ y, outer y y ∂ρ = Sg := by
    have hc : Continuous (fun y : Hx => outer y y) := by unfold outer; fun_prop
    rw [hρ, integral_map hUmeas.aemeasurable hc.aestronglyMeasurable]; rfl
  set η := 1 / (24 * (n : ℝ) ^ 2) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hν' : IsGaussianWithCov ν (∫ y, outer y y ∂ρ) := by rw [hcov]; exact hν
  obtain ⟨κ', hκ', hκf, hκs, hκb⟩ := hcoup ρ a hbd hmean n m hn hm1 η hη0 hη1 ν hν'
  -- transfer to samples
  obtain ⟨f, hf⟩ : ∃ f : (Fin n → 𝒵 × 𝒳 × ℝ) → (Fin n → Hx), f = fun D i => U' (D i) := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]; exact measurable_pi_lambda _ (fun i => hUmeas.comp (measurable_pi_apply i))
  refine ⟨κ'.comap f hfm, inferInstance, fun D => hκf (f D), fun D => hκs (f D), ?_⟩
  -- the numerical threshold
  have hX := rateX Mt C4 K ε ρx (lam n) (μ n) n m b (localWidthSq Sg 0) hMt.le hC40 hK hρ1 hl0 hl1
    hμ0 hn1 (Nat.cast_nonneg m) hmx2 htr0 htr ht3 hε
  rw [← ha] at hX
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = a ^ 2 * localWidthSq Sg 0 / n + a ^ 4 / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hXdef] at hX
  have hX0 : 0 ≤ X := by
    rw [hXdef]
    exact add_nonneg (div_nonneg (mul_nonneg (sq_nonneg a) htr0) (Nat.cast_nonneg n))
      (div_nonneg (Even.pow_nonneg ⟨2, rfl⟩ a) (pow_nonneg (Nat.cast_nonneg n) 2))
  have hmX : (m : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) ≤
      Q ^ ((1 : ℝ) / 4) * lam n ^ (-ρx / 2) * (n : ℝ) ^ ((b - ε) / 4) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg m) hX0]
    calc ((m : ℝ) * X) ^ ((1 : ℝ) / 4) ≤ (Q * lam n ^ (-2 * ρx) * (n : ℝ) ^ (b - ε)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg m) hX0) hX (by norm_num)
      _ = Q ^ ((1 : ℝ) / 4) * lam n ^ (-ρx / 2) * (n : ℝ) ^ ((b - ε) / 4) := by
          rw [Real.mul_rpow (mul_nonneg hQ0 (Real.rpow_pos_of_pos hl0 _).le)
              (Real.rpow_pos_of_pos hn0 _).le,
            Real.mul_rpow hQ0 (Real.rpow_pos_of_pos hl0 _).le, ← Real.rpow_mul hl0.le,
            ← Real.rpow_mul hn0.le]
          congr 2 <;> ring_nf
  have hlog2 : Real.log (2 / η) = Real.log (48 * (n : ℝ) ^ (2 : ℝ)) := by
    congr 1; rw [hη, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp
    ring
  have hlogpos : 0 ≤ Real.log (2 / η) := by
    rw [hlog2]; apply Real.log_nonneg
    have : (1 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    linarith
  have hL32 : Real.log (2 / η) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ (e / 2) := by
    calc Real.log (2 / η) ^ ((3 : ℝ) / 2) ≤ ((n : ℝ) ^ (e / 3)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow hlogpos (by rw [hlog2]; exact hlogn) (by norm_num)
      _ = (n : ℝ) ^ (e / 2) := by
          rw [← Real.rpow_mul hn0.le, show e / 3 * (3 / 2) = e / 2 by ring]
  have hlamm : lam n ^ (-ρx / 2) ≤ Real.sqrt (mtilde M (μ n) (lam n)) / Real.sqrt cm := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hcm0), show lam n ^ (-ρx / 2) = Real.sqrt (lam n ^ (-ρx)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl0.le]; ring_nf, ← Real.sqrt_mul (Real.rpow_pos_of_pos hl0 _).le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlamp : 0 ≤ lam n ^ (-ρx / 2) := (Real.rpow_pos_of_pos hl0 _).le
  have hp1 : (n : ℝ) ^ (e / 2) * (n : ℝ) ^ ((b - ε) / 4) ≤ (n : ℝ) ^ (-a0) := by
    rw [← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have : e ≤ 7 * ε / 32 := min_le_right _ _
    rw [ha0, hb]; linarith
  have hp2 : (n : ℝ) ^ (e / 2) * (n : ℝ) ^ (-(b * γ)) ≤ (n : ℝ) ^ (-a0) := by
    rw [← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have : e ≤ b * γ := min_le_left _ _
    rw [ha0]; linarith
  obtain ⟨thr, hthr_def⟩ : ∃ t : ℝ, t = C1 * Real.log (2 / η) ^ ((3 : ℝ) / 2) *
      ((m : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) + localWidth Sg m) := ⟨_, rfl⟩
  have hB00 : 0 ≤ C2 * B0 := mul_nonneg hC2.le (Real.sqrt_nonneg _)
  have hsc : Real.sqrt cm ≠ 0 := (Real.sqrt_pos.2 hcm0).ne'
  have hthr : thr ≤ K0 * (n : ℝ) ^ (-a0) * Real.sqrt (mtilde M (μ n) (lam n)) := by
    have hlw0 : 0 ≤ localWidth Sg m := Real.sqrt_nonneg _
    have hin : (m : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) + localWidth Sg m ≤
        (Q ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((b - ε) / 4) + C2 * B0 * (n : ℝ) ^ (-(b * γ))) *
          lam n ^ (-ρx / 2) := by
      have := add_le_add hmX hA; linarith
    have hpos1 : 0 ≤ (m : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) + localWidth Sg m :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.rpow_nonneg hX0 _)) hlw0
    have hP : 0 ≤ (n : ℝ) ^ (-a0) := (Real.rpow_pos_of_pos hn0 _).le
    calc thr = C1 * (Real.log (2 / η) ^ ((3 : ℝ) / 2) *
          ((m : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) + localWidth Sg m)) := by rw [hthr_def]; ring
      _ ≤ C1 * ((n : ℝ) ^ (e / 2) *
          ((Q ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((b - ε) / 4) + C2 * B0 * (n : ℝ) ^ (-(b * γ))) *
            lam n ^ (-ρx / 2))) := by
          apply mul_le_mul_of_nonneg_left _ hC1.le
          exact mul_le_mul hL32 hin hpos1 (Real.rpow_pos_of_pos hn0 _).le
      _ = C1 * ((Q ^ ((1 : ℝ) / 4) * ((n : ℝ) ^ (e / 2) * (n : ℝ) ^ ((b - ε) / 4)) +
            C2 * B0 * ((n : ℝ) ^ (e / 2) * (n : ℝ) ^ (-(b * γ)))) * lam n ^ (-ρx / 2)) := by ring
      _ ≤ C1 * ((Q ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-a0) + C2 * B0 * (n : ℝ) ^ (-a0)) *
            lam n ^ (-ρx / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hC1.le
          apply mul_le_mul_of_nonneg_right _ hlamp
          exact add_le_add (mul_le_mul_of_nonneg_left hp1 (Real.rpow_nonneg hQ0 _))
            (mul_le_mul_of_nonneg_left hp2 hB00)
      _ ≤ C1 * ((Q ^ ((1 : ℝ) / 4) + C2 * B0 + 1) * (n : ℝ) ^ (-a0) *
            (Real.sqrt (mtilde M (μ n) (lam n)) / Real.sqrt cm)) := by
          apply mul_le_mul_of_nonneg_left _ hC1.le
          have ht0 : 0 ≤ (n : ℝ) ^ (-a0) := (Real.rpow_pos_of_pos hn0 _).le
          have hq0 : 0 ≤ Q ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hQ0 _
          have e : (Q ^ ((1 : ℝ) / 4) + C2 * B0 + 1) * (n : ℝ) ^ (-a0) =
              Q ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-a0) + C2 * B0 * (n : ℝ) ^ (-a0) + (n : ℝ) ^ (-a0) := by
            ring
          have : (Q ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-a0) + C2 * B0 * (n : ℝ) ^ (-a0)) ≤
              (Q ^ ((1 : ℝ) / 4) + C2 * B0 + 1) * (n : ℝ) ^ (-a0) := by rw [e]; linarith
          have hpos2 : 0 ≤ (Q ^ ((1 : ℝ) / 4) + C2 * B0 + 1) * (n : ℝ) ^ (-a0) :=
            mul_nonneg (by linarith) ht0
          exact mul_le_mul this hlamm hlamp hpos2
      _ = K0 * (n : ℝ) ^ (-a0) * Real.sqrt (mtilde M (μ n) (lam n)) := by
          rw [hK0]; field_simp [hsc]
  -- the bad set in the data space
  obtain ⟨G, hG⟩ : ∃ G : (Fin n → Hx) → (Fin n → Fin n → ℝ) → Hx, G = fun v h =>
      (n : ℝ)⁻¹ • ∑ i, ∑ j, (h i j / Real.sqrt 2) • (v i - v j) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Set ((Fin n → Hx) × ((Fin n → Fin n → ℝ) × Hx)),
      S = {q | (K0 * (n : ℝ) ^ (-a0) * Real.sqrt (mtilde M (μ n) (lam n))) <
        ‖G q.1 q.2.1 - q.2.2‖} := ⟨_, rfl⟩
  have hGc : Continuous fun q : (Fin n → Hx) × ((Fin n → Fin n → ℝ) × Hx) => G q.1 q.2.1 := by
    rw [hG]; fun_prop
  have hSm : MeasurableSet S := hS ▸
    measurableSet_lt measurable_const ((hGc.sub continuous_snd.snd).norm.measurable)
  haveI : IsProbabilityMeasure (Measure.pi fun _ : Fin n => ρ) := inferInstance
  have hSsub : S ⊆ {q | C1 * Real.log (2 / η) ^ ((3 : ℝ) / 2) *
      ((m : ℝ) ^ ((1 : ℝ) / 4) * (a ^ 2 * localWidthSq (∫ y, outer y y ∂ρ) 0 / n +
        a ^ 4 / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) + localWidth (∫ y, outer y y ∂ρ) m) <
        ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.2.1 i j / Real.sqrt 2) • (q.1 i - q.1 j) - q.2.2‖} := by
    intro q hq
    rw [hS] at hq
    simp only [Set.mem_setOf_eq, hG] at hq ⊢
    rw [hcov, ← hXdef, ← hthr_def]
    exact lt_of_le_of_lt hthr hq
  have htot : (((Measure.pi fun _ : Fin n => ρ) ⊗ₘ κ') S).toReal ≤ 6 * η :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSsub)).trans hκb
  have hmk := markov_compProd (Measure.pi fun _ : Fin n => ρ) κ' hSm
    (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ))) htot
  have hfinal : 6 * η / (1 / (2 * (n : ℝ))) = 1 / (2 * (n : ℝ)) := by
    rw [hη]; field_simp; ring
  rw [hfinal] at hmk
  -- identify the sets
  have hsetD : {D | 1 / (2 * (n : ℝ)) < ((κ'.comap f hfm) D {p | (K0 * (n : ℝ) ^ (-a0) * Real.sqrt (mtilde M (μ n) (lam n))) <
      ‖p.2 - ZB M n D (μ n) (lam n) p.1‖}).toReal} =
      f ⁻¹' {v | 1 / (2 * (n : ℝ)) < (κ' v (Prod.mk v ⁻¹' S)).toReal} := by
    ext D
    simp only [Set.mem_setOf_eq, Set.mem_preimage, ProbabilityTheory.Kernel.comap_apply]
    have : {p : (Fin n → Fin n → ℝ) × Hx | (K0 * (n : ℝ) ^ (-a0) * Real.sqrt (mtilde M (μ n) (lam n))) < ‖p.2 - ZB M n D (μ n) (lam n) p.1‖} =
        Prod.mk (f D) ⁻¹' S := by
      ext p
      rw [hS]
      simp only [Set.mem_setOf_eq, Set.mem_preimage, hG]
      rw [ZB_eq M hM n D hμ0 hl0, norm_sub_rev, hf]
    rw [this]
  haveI : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  have hmap : (sampleLaw M n).map f = Measure.pi fun _ : Fin n => ρ := by
    unfold sampleLaw
    rw [hf, Measure.pi_map_pi (fun i => hUmeas.aemeasurable)]
  rw [hsetD]
  calc (sampleLaw M n (f ⁻¹' {v | 1 / (2 * (n : ℝ)) < (κ' v (Prod.mk v ⁻¹' S)).toReal})).toReal
      ≤ (((sampleLaw M n).map f) {v | 1 / (2 * (n : ℝ)) < (κ' v (Prod.mk v ⁻¹' S)).toReal}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hfm.aemeasurable _)
    _ ≤ 1 / (2 * (n : ℝ)) := by rw [hmap]; exact hmk
