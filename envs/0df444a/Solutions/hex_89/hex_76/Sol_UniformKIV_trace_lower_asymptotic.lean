-- Prove2me | solution 1 for UniformKIV.trace_lower_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:52:46.297477+00:00
-- url     : https://prove2.me/submissions/88f0ad06-50d0-4228-bba9-cc4f392f6cb3

import Theorems.hex_35.hex_61.Thm_UniformKIV_proposition_1_v2
import Theorems.hex_72.hex_59.Thm_UniformKIV_U_bounded
import Theorems.hex_f2.hex_57.Thm_UniformKIV_posTrace_cov_le
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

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


lemma sq_split {r w a b c : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : r ≤ w + a + b + c) : r ^ 2 ≤ 2 * w ^ 2 + 6 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h1 : r ^ 2 ≤ (w + (a + b + c)) ^ 2 := by
    have : r ≤ w + (a + b + c) := by linarith
    exact pow_le_pow_left₀ hr this 2
  have h2 : (w + (a + b + c)) ^ 2 ≤ 2 * w ^ 2 + 2 * (a + b + c) ^ 2 := by
    nlinarith [sq_nonneg (w - (a + b + c))]
  have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  linarith

section D2Core

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
    {μ : ℝ} (hμ : 0 < μ) {lam : ℝ} (hlam : 0 < lam)
include hM hμ hlam

lemma p_bounds (d : Hx) :
    ⟪Rz M μ (S M d), Sz M (Rz M μ (S M d))⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2 ∧
    ‖Rz M μ (S M d)‖ ^ 2 ≤ κx ^ 2 * ‖d‖ ^ 2 / μ := by
  have h1 := Rz_quad_le M hM hμ (S M d)
  have h2 := Rz_norm_sq M hM hμ (S M d)
  have h3 := proj_bias_le M hM hμ d
  have e : ⟪Rz M μ (S M d), S M d⟫_ℝ = ⟪S M d, Rz M μ (S M d)⟫_ℝ := real_inner_comm _ _
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ hμ]
  linarith [mul_comm μ (‖Rz M μ (S M d)‖ ^ 2)]

/-- Lemma D.2, non-asymptotic core: for any `W` with the decomposition of `U`. -/
lemma core_gen {σlow : ℝ} (hNF : NoiseFloor M σlow) (d : Hx) (W : 𝒵 × 𝒳 × ℝ → Hx)
    (hWm : AEStronglyMeasurable W M.P) (hWb : ∃ a, ∀ᵐ o ∂M.P, ‖W o‖ ≤ a)
    (hW : ∀ o, W o =
      (⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d)) +
        (⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) -
          TmlInv M μ lam (Sstar M (Rz M μ (S M d)))) +
        (Vop M μ lam (Sz M (Rz M μ (S M d))) -
          ⟪M.ϕ o.1, Rz M μ (S M d)⟫_ℝ • Vop M μ lam (M.ϕ o.1)) +
        resid M o • Vop M μ lam (M.ϕ o.1)) :
    σlow ^ 2 * ∫ o, ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P ≤
      2 * ∫ o, ‖W o‖ ^ 2 ∂M.P +
      6 * (κx ^ 2 * ‖d‖ ^ 2 * ∫ o, ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P +
        (κx / lam) ^ 2 * (κx ^ 2 * ‖d‖ ^ 2) +
        κz ^ 2 * (κx ^ 2 * ‖d‖ ^ 2 / μ) * ∫ o, ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P) := by
  haveI := hM.1
  obtain ⟨aW, haW⟩ := hWb
  set p := Rz M μ (S M d) with hp
  have hψm : Measurable fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1 :=
    hM.2.1.comp (measurable_fst.comp measurable_snd)
  have hϕm : Measurable fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1 := hM.2.2.1.comp measurable_fst
  have hVm := Vphi_meas M hM hμ hlam
  have hVb := Vphi_bdd M hM hμ hlam
  have hκz : 0 ≤ κz := hM.2.2.2.2.1.le
  have hκx : 0 ≤ κx := hM.2.2.2.1.le
  set BV := ‖Vop M μ lam‖ * κz with hBV
  have hBV0 : 0 ≤ BV := by positivity
  have hψb : ∀ o : 𝒵 × 𝒳 × ℝ, ‖⟪M.ψ o.2.1, d⟫_ℝ‖ ≤ κx * ‖d‖ := fun o =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM.2.2.2.2.2.2.1 _) (norm_nonneg _))
  have hϕb : ∀ o : 𝒵 × 𝒳 × ℝ, ‖⟪M.ϕ o.1, p⟫_ℝ‖ ≤ κz * ‖p‖ := fun o =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM.2.2.2.2.2.2.2.1 _) (norm_nonneg _))
  have hTb : ∀ o : 𝒵 × 𝒳 × ℝ, ‖TmlInv M μ lam (M.ψ o.2.1)‖ ≤ κx / lam := fun o =>
    (TmlInv_norm M hM hμ hlam _).trans (div_le_div_of_nonneg_right (hM.2.2.2.2.2.2.1 _) hlam.le)
  -- the three bias pieces and the noise piece
  have mY1 : Measurable fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) :=
    (hψm.inner measurable_const).smul hVm
  have mY2 : Measurable fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) :=
    (hϕm.inner measurable_const).smul ((TmlInv M μ lam).continuous.measurable.comp hψm)
  have mY3 : Measurable fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1) :=
    (hϕm.inner measurable_const).smul hVm
  have mR : Measurable fun o : 𝒵 × 𝒳 × ℝ => resid M o • Vop M μ lam (M.ϕ o.1) :=
    (resid_meas M hM hμ hlam).smul hVm
  have bY1 : ∀ᵐ o ∂M.P, ‖⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1)‖ ≤ κx * ‖d‖ * BV :=
    Filter.Eventually.of_forall fun o => by
      rw [norm_smul]; exact mul_le_mul (hψb o) (hVb o) (norm_nonneg _) (by positivity)
  have bY2 : ∀ᵐ o ∂M.P, ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1)‖ ≤
      κz * ‖p‖ * (κx / lam) :=
    Filter.Eventually.of_forall fun o => by
      rw [norm_smul]; exact mul_le_mul (hϕb o) (hTb o) (norm_nonneg _) (by positivity)
  have bY3 : ∀ᵐ o ∂M.P, ‖⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1)‖ ≤ κz * ‖p‖ * BV :=
    Filter.Eventually.of_forall fun o => by
      rw [norm_smul]; exact mul_le_mul (hϕb o) (hVb o) (norm_nonneg _) (by positivity)
  have bR : ∀ᵐ o ∂M.P, ‖resid M o • Vop M μ lam (M.ϕ o.1)‖ ≤ σbar * BV := by
    filter_upwards [hM.2.2.2.2.2.2.2.2.2.2.1] with o ho
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ho (hVb o) (norm_nonneg _) hM.2.2.2.2.2.1.le
  -- centering
  have k1 := center_le M.P mY1.aestronglyMeasurable bY1 (Vop M μ lam (S M d))
    (w1 M hM hμ hlam d)
  have k2 := center_le M.P mY2.aestronglyMeasurable bY2 (TmlInv M μ lam (Sstar M p))
    (w2 M hM hμ hlam p)
  have k3 := center_le M.P mY3.aestronglyMeasurable bY3 (Vop M μ lam (Sz M p))
    (w3 M hM hμ hlam p)
  -- integrability
  have i1 := int_sq_sub mY1.aestronglyMeasurable bY1 (Vop M μ lam (S M d))
  have i2 := int_sq_sub mY2.aestronglyMeasurable bY2 (TmlInv M μ lam (Sstar M p))
  have i3 := int_sq_sub mY3.aestronglyMeasurable bY3 (Vop M μ lam (Sz M p))
  have iR := int_sq mR.aestronglyMeasurable bR
  have iW := int_sq hWm haW
  have iV := int_sq hVm.aestronglyMeasurable (Filter.Eventually.of_forall (f := ae M.P) hVb)
  -- pointwise inequality
  have hpt : ∀ o, ‖resid M o • Vop M μ lam (M.ϕ o.1)‖ ^ 2 ≤
      2 * ‖W o‖ ^ 2 + 6 * (‖⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d)‖ ^ 2 +
        ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - TmlInv M μ lam (Sstar M p)‖ ^ 2 +
        ‖⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (Sz M p)‖ ^ 2) := by
    intro o
    have eR : resid M o • Vop M μ lam (M.ϕ o.1) = W o -
        ((⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d)) +
          (⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - TmlInv M μ lam (Sstar M p)) +
          (Vop M μ lam (Sz M p) - ⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1))) := by
      rw [hW o]; abel
    have hle : ‖resid M o • Vop M μ lam (M.ϕ o.1)‖ ≤ ‖W o‖ +
        ‖⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d)‖ +
        ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - TmlInv M μ lam (Sstar M p)‖ +
        ‖⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (Sz M p)‖ := by
      rw [eR]
      refine (norm_sub_le _ _).trans ?_
      have : ‖(⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d)) +
          (⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - TmlInv M μ lam (Sstar M p)) +
          (Vop M μ lam (Sz M p) - ⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1))‖ ≤
          ‖⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d)‖ +
          ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - TmlInv M μ lam (Sstar M p)‖ +
          ‖Vop M μ lam (Sz M p) - ⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1)‖ := norm_add₃_le
      rw [norm_sub_rev (Vop M μ lam (Sz M p))] at this
      linarith
    exact sq_split (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) hle
  have i12 : Integrable (fun o =>
      ‖⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d)‖ ^ 2 +
        ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - TmlInv M μ lam (Sstar M p)‖ ^ 2) M.P :=
    i1.add i2
  have i123 : Integrable (fun o =>
      ‖⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d)‖ ^ 2 +
        ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - TmlInv M μ lam (Sstar M p)‖ ^ 2 +
        ‖⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (Sz M p)‖ ^ 2) M.P :=
    i12.add i3
  have iW2 : Integrable (fun o => 2 * ‖W o‖ ^ 2) M.P := iW.const_mul 2
  have i6 : Integrable (fun o => 6 *
      (‖⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d)‖ ^ 2 +
        ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - TmlInv M μ lam (Sstar M p)‖ ^ 2 +
        ‖⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (Sz M p)‖ ^ 2)) M.P :=
    i123.const_mul 6
  have iS : Integrable (fun o => 2 * ‖W o‖ ^ 2 +
      6 * (‖⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (S M d)‖ ^ 2 +
        ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1) - TmlInv M μ lam (Sstar M p)‖ ^ 2 +
        ‖⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1) - Vop M μ lam (Sz M p)‖ ^ 2)) M.P :=
    iW2.add i6
  have hmono := integral_mono iR iS hpt
  rw [integral_add iW2 i6, integral_const_mul, integral_const_mul, integral_add i12 i3,
    integral_add i1 i2] at hmono
  -- bounds on the uncentred pieces
  set mm := ∫ o, ‖Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P with hmm
  have hmm0 : 0 ≤ mm := integral_nonneg fun o => by positivity
  obtain ⟨hpq, hpn⟩ := p_bounds M hM hμ hlam d
  have b1 : ∫ o, ‖⟪M.ψ o.2.1, d⟫_ℝ • Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P ≤
      κx ^ 2 * ‖d‖ ^ 2 * mm := by
    rw [hmm, ← integral_const_mul]
    refine integral_mono (int_sq mY1.aestronglyMeasurable bY1) (iV.const_mul _) fun o => ?_
    simp only
    rw [norm_smul, mul_pow]
    have : ‖⟪M.ψ o.2.1, d⟫_ℝ‖ ^ 2 ≤ κx ^ 2 * ‖d‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hψb o) 2
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have b3 : ∫ o, ‖⟪M.ϕ o.1, p⟫_ℝ • Vop M μ lam (M.ϕ o.1)‖ ^ 2 ∂M.P ≤
      κz ^ 2 * ‖p‖ ^ 2 * mm := by
    rw [hmm, ← integral_const_mul]
    refine integral_mono (int_sq mY3.aestronglyMeasurable bY3) (iV.const_mul _) fun o => ?_
    simp only
    rw [norm_smul, mul_pow]
    have : ‖⟪M.ϕ o.1, p⟫_ℝ‖ ^ 2 ≤ κz ^ 2 * ‖p‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hϕb o) 2
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have b2 : ∫ o, ‖⟪M.ϕ o.1, p⟫_ℝ • TmlInv M μ lam (M.ψ o.2.1)‖ ^ 2 ∂M.P ≤
      (κx / lam) ^ 2 * ⟪p, Sz M p⟫_ℝ := by
    rw [inner_Sz M hM, ← integral_const_mul]
    have ip : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪p, M.ϕ o.1⟫_ℝ * ⟪M.ϕ o.1, p⟫_ℝ) M.P := by
      refine Integrable.of_bound (((measurable_const.inner hϕm).mul
        (hϕm.inner measurable_const)).aestronglyMeasurable) ((κz * ‖p‖) ^ 2)
        (Filter.Eventually.of_forall fun o => ?_)
      rw [real_inner_comm p, norm_mul, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) ((le_of_eq (by rw [real_inner_comm])).trans (hϕb o)) 2
    refine integral_mono (int_sq mY2.aestronglyMeasurable bY2) (ip.const_mul _) fun o => ?_
    simp only
    rw [norm_smul, mul_pow, real_inner_comm p, ← sq, Real.norm_eq_abs, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hTb o) 2) (sq_nonneg _)
  have nl := noise_lb M hM hμ hlam hNF
  rw [← hmm] at nl
  -- combine
  have hp2 : κz ^ 2 * ‖p‖ ^ 2 * mm ≤ κz ^ 2 * (κx ^ 2 * ‖d‖ ^ 2 / μ) * mm :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpn (sq_nonneg _)) hmm0
  have hq2 : (κx / lam) ^ 2 * ⟪p, Sz M p⟫_ℝ ≤ (κx / lam) ^ 2 * (κx ^ 2 * ‖d‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hpq (sq_nonneg _)
  linarith

end D2Core

end UniformKIV.D1

open UniformKIV UniformKIV.D1 in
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
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * mtilde M (μ n) (lam n) ≤ ∫ o, ‖U M (μ n) (lam n) o‖ ^ 2 ∂M.P := by
  obtain ⟨cm, hcm⟩ := hA3
  obtain ⟨c1, c2, hD⟩ := hD1
  obtain ⟨N0, hN0⟩ := hbias
  obtain ⟨ε, hε, K, hK, hT⟩ := hTable2
  have hα0 := hA1.1
  have hα1 := hA1.2.1
  have hβ1 := hA2.2.1
  have hr0 := hA2.2.2.1
  have hβh : (1 : ℝ) / 2 ≤ β := hA2.1
  have hρx : 1 < ρx := hGx.1
  have hρx2 : ρx ≤ 2 := hGx.2.1
  have hμ0 : ∀ n, 0 < μ n := fun n => (hD n).1
  have hμ1 : ∀ n, μ n < 1 := fun n => (hD n).2.1
  have hl0 : ∀ n, 0 < lam n := fun n => (hD n).2.2.1
  have hl1 : ∀ n, lam n < 1 := fun n => (hD n).2.2.2.1
  have hT3 := hTable3.2.2.1
  have hA4 : 4 < 4 * α + 2 * ρx - 2 := by
    by_contra hc
    push_neg at hc
    rcases le_or_gt (4 * α + 2 * ρx - 2) 0 with h0 | h0
    · have := mul_nonpos_of_nonneg_of_nonpos hι0.le h0
      linarith
    · have : ι * (4 * α + 2 * ρx - 2) ≤ 1 * (4 * α + 2 * ρx - 2) :=
        mul_le_mul_of_nonneg_right hι1 h0.le
      linarith
  have hαh : 1 ≤ 2 * α := by linarith
  have hαι : 1 ≤ 2 * α * ι := by
    have h1 : ι * (2 * ρx - 2) ≤ ι * 2 := mul_le_mul_of_nonneg_left (by linarith) hι0.le
    have h2 : ι * (4 * α + 2 * ρx - 2) = 4 * (α * ι) + ι * (2 * ρx - 2) := by ring
    have h3 : 2 * α * ι = 2 * (α * ι) := by ring
    rw [h3]
    linarith
  have hrow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (1 + ε) * lam n ^ (ρx + 2 * α) ≤ K := by
    intro n hn
    have h := (hT n hn).1
    have hlp : 0 < lam n ^ (ρx + 2 * α) := Real.rpow_pos_of_pos (hl0 n) _
    rw [Real.rpow_neg (hl0 n).le] at h
    calc (n : ℝ) ^ (1 + ε) * lam n ^ (ρx + 2 * α)
        ≤ K * (lam n ^ (ρx + 2 * α))⁻¹ * lam n ^ (ρx + 2 * α) :=
          mul_le_mul_of_nonneg_right h hlp.le
      _ = K := by field_simp
  have hp0 : 0 < ρx + 2 * α := by linarith
  have hlam_tend : Tendsto lam atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => lam n ^ (ρx + 2 * α)) atTop (nhds 0) := by
      have hlim : Tendsto (fun n : ℕ => K * ((n : ℝ) ^ (-(1 + ε)))) atTop (nhds 0) := by
        have := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 + ε)).comp
          tendsto_natCast_atTop_atTop
        simpa using this.const_mul K
      refine squeeze_zero' (Eventually.of_forall fun n => (Real.rpow_pos_of_pos (hl0 n) _).le)
        ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h := hrow n hn
      have hnpos : (0 : ℝ) < (n : ℝ) ^ (1 + ε) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv, le_div_iff₀ hnpos]
      linarith
    have h2 := h1.rpow_const (p := 1 / (ρx + 2 * α)) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at h2
    refine h2.congr' (Eventually.of_forall fun n => ?_)
    rw [← Real.rpow_mul (hl0 n).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
  set s := β / ι - 1 / 2 with hs
  have hs0 : 0 ≤ s := by
    have : β ≤ β / ι := by rw [le_div_iff₀ hι0]; nlinarith
    linarith
  have hratio : ∀ n, μ n ^ β / lam n ^ ((1 : ℝ) / 2) = lam n ^ s := by
    intro n
    have : μ n ^ β = lam n ^ (β / ι) := by
      rw [hregime n, ← Real.rpow_mul (hμ0 n).le]; congr 1; field_simp
    rw [this, ← Real.rpow_sub (hl0 n)]
  have hsc1 := specConst_le_one (by linarith : (0 : ℝ) ≤ β) hβ1
  obtain ⟨c, hc1, hcev⟩ : ∃ c < 1, ∀ᶠ n : ℕ in atTop,
      specConst β * r * μ n ^ β / lam n ^ ((1 : ℝ) / 2) ≤ c := by
    rcases hs0.lt_or_eq with hpos | hzero
    · refine ⟨1 / 2, by norm_num, ?_⟩
      have ht : Tendsto (fun n => specConst β * r * lam n ^ s) atTop (nhds 0) := by
        have := hlam_tend.rpow_const (p := s) (Or.inr hs0)
        rw [Real.zero_rpow hpos.ne'] at this
        simpa using this.const_mul (specConst β * r)
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
      rw [mul_div_assoc, hratio]; exact hn.le
    · refine ⟨r, ?_, Eventually.of_forall fun n => ?_⟩
      · have h := hN0 N0 le_rfl
        have e := hratio N0
        rw [← hzero, Real.rpow_zero,
          div_eq_one_iff_eq (Real.rpow_pos_of_pos (hl0 N0) _).ne'] at e
        rw [e] at h
        have := Real.rpow_pos_of_pos (hl0 N0) ((1 : ℝ) / 2)
        nlinarith
      · rw [mul_div_assoc, hratio, ← hzero, Real.rpow_zero, mul_one]
        nlinarith
  have hden : 0 < 1 - c := by linarith
  set Kb := ‖w0‖ / (1 - c) with hKb
  have hKb0 : 0 ≤ Kb := by positivity
  have hσ := hNF.1
  obtain ⟨hcm0, -⟩ := hcm 0
  have hαι2 : 1 < 2 * α * ι := by
    have h1 : ι * (2 * ρx - 2) ≤ ι * 2 := mul_le_mul_of_nonneg_left (by linarith) hι0.le
    have h2 : ι * (4 * α + 2 * ρx - 2) = 4 * (α * ι) + ι * (2 * ρx - 2) := by ring
    have h3 : 2 * α * ι = 2 * (α * ι) := by ring
    rw [h3]; linarith
  have he1 : 0 < 2 * α := by linarith
  have he2 : 0 < 2 * α - 1 / ι := by
    have : 1 / ι < 2 * α := by rw [div_lt_iff₀ hι0]; linarith
    linarith
  have he3 : 0 < 2 * α + ρx - 2 := by linarith
  have ht : ∀ e : ℝ, 0 < e → Tendsto (fun n => lam n ^ e) atTop (nhds 0) := by
    intro e he
    have := hlam_tend.rpow_const (p := e) (Or.inr he.le)
    rwa [Real.zero_rpow he.ne'] at this
  have hf1 : Tendsto (fun n => 6 * (κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α)) +
      κz ^ 2 * (κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α - 1 / ι))))) atTop (nhds 0) := by
    have := ((((ht _ he1).const_mul (Kb ^ 2)).const_mul (κx ^ 2)).add
      ((((ht _ he2).const_mul (Kb ^ 2)).const_mul (κx ^ 2)).const_mul (κz ^ 2))).const_mul 6
    simp only [mul_zero, add_zero] at this
    exact this
  have hf2 : Tendsto (fun n => 6 * (κx ^ 2 * (κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α + ρx - 2)))))
      atTop (nhds 0) := by
    have := ((((ht _ he3).const_mul (Kb ^ 2)).const_mul (κx ^ 2)).const_mul (κx ^ 2)).const_mul 6
    simp only [mul_zero] at this
    exact this
  have hσ2 : 0 < σlow ^ 2 := by positivity
  refine ⟨σlow ^ 2 / 4, by positivity, ?_⟩
  filter_upwards [hcev, eventually_ge_atTop N0,
    hf1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < σlow ^ 2 / 4)),
    hf2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < σlow ^ 2 * cm / 4))]
    with n hcn hn0 hf1n hf2n
  have hμl : μ n ≤ lam n := by
    rw [hregime n]
    have := Real.rpow_le_rpow_of_exponent_ge (hμ0 n) (hμ1 n).le hι1
    simpa using this
  have hl := hl0 n
  obtain ⟨hUm, aU, haU⟩ := U_bounded M κx κz σbar hM (μ n) (lam n) (hμ0 n) hl
  have hcore := core_gen M hM (hμ0 n) hl hNF (M.h0 - hml M (μ n) (lam n)) (U M (μ n) (lam n))
    hUm ⟨aU, haU⟩ (U_decomp M hM (hμ0 n) hl)
  have hmt := mt_le M hM (hμ0 n) hl
  have hSI := (hcm n).2
  obtain ⟨h1, h2⟩ := proposition_1_v2 M κx κz σbar hM α w0 hA1 β r hA2 hWS (μ n) (lam n)
    (hμ0 n) hμl (hl1 n).le (hN0 n hn0) 1
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at h1 h2
  set x := specConst β * r * μ n ^ β / lam n ^ ((1 : ℝ) / 2)
  have hlα : 0 ≤ lam n ^ α := (Real.rpow_pos_of_pos hl _).le
  have hsα := specConst_le_one hα0 hα1
  have hsα0 := specConst_nonneg hα0 hα1
  have hdb : ‖M.h0 - hml M (μ n) (lam n)‖ ≤ Kb * lam n ^ α := by
    rw [norm_sub_rev]
    refine (h1.trans h2).trans ?_
    rw [hKb, div_mul_eq_mul_div]
    have hnum : specConst α * lam n ^ α * ‖w0‖ ≤ ‖w0‖ * lam n ^ α := by
      have := mul_le_mul_of_nonneg_right hsα (mul_nonneg hlα (norm_nonneg w0))
      linarith [show specConst α * lam n ^ α * ‖w0‖ = specConst α * (lam n ^ α * ‖w0‖) by ring,
        show ‖w0‖ * lam n ^ α = 1 * (lam n ^ α * ‖w0‖) by ring]
    calc specConst α * lam n ^ α * ‖w0‖ / (1 - x) ≤ ‖w0‖ * lam n ^ α / (1 - x) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ ‖w0‖ * lam n ^ α / (1 - c) :=
          div_le_div_of_nonneg_left (by positivity) hden (by linarith)
  have hdd : ‖M.h0 - hml M (μ n) (lam n)‖ ^ 2 ≤ Kb ^ 2 * lam n ^ (2 * α) := by
    have : lam n ^ (2 * α) = (lam n ^ α) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; ring_nf
    rw [this, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hdb 2
  set dd := ‖M.h0 - hml M (μ n) (lam n)‖ ^ 2 with hddef
  set mm := ∫ o, ‖Vop M (μ n) (lam n) (M.ϕ o.1)‖ ^ 2 ∂M.P with hmm
  set E := ∫ o, ‖U M (μ n) (lam n) o‖ ^ 2 ∂M.P with hE
  have hmm0 : 0 ≤ mm := integral_nonneg fun o => by positivity
  have hmu_eq : lam n ^ (1 / ι) = μ n := by
    rw [hregime n, ← Real.rpow_mul (hμ0 n).le, mul_one_div_cancel hι0.ne', Real.rpow_one]
  have hdm : κx ^ 2 * dd / μ n ≤ κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α - 1 / ι)) := by
    rw [Real.rpow_sub hl, hmu_eq, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hdd (hμ0 n).le
  have hdl : (κx / lam n) ^ 2 * (κx ^ 2 * dd) ≤
      κx ^ 2 * (κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α + ρx - 2))) * lam n ^ (-ρx) := by
    have hpow : lam n ^ (2 * α + ρx - 2) * lam n ^ (-ρx) = lam n ^ (2 * α) / lam n ^ 2 := by
      rw [← Real.rpow_add hl, show 2 * α + ρx - 2 + -ρx = 2 * α - 2 by ring, Real.rpow_sub hl,
        Real.rpow_two]
    have e1 : κx ^ 2 * (κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α + ρx - 2))) * lam n ^ (-ρx) =
        κx ^ 2 * κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α)) / lam n ^ 2 := by
      rw [show κx ^ 2 * (κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α + ρx - 2))) * lam n ^ (-ρx) =
        κx ^ 2 * κx ^ 2 * Kb ^ 2 * (lam n ^ (2 * α + ρx - 2) * lam n ^ (-ρx)) by ring, hpow]
      ring
    have e2 : (κx / lam n) ^ 2 * (κx ^ 2 * dd) = κx ^ 2 * κx ^ 2 * dd / lam n ^ 2 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdd (by positivity))
      (by positivity)
  have hA : 6 * (κx ^ 2 * dd + κz ^ 2 * (κx ^ 2 * dd / μ n)) ≤ σlow ^ 2 / 4 := by
    have t1 : κx ^ 2 * dd ≤ κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α)) :=
      mul_le_mul_of_nonneg_left hdd (sq_nonneg _)
    have t2 : κz ^ 2 * (κx ^ 2 * dd / μ n) ≤
        κz ^ 2 * (κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α - 1 / ι))) :=
      mul_le_mul_of_nonneg_left hdm (sq_nonneg _)
    linarith
  have hB : 6 * ((κx / lam n) ^ 2 * (κx ^ 2 * dd)) ≤ σlow ^ 2 / 4 * mm := by
    have hlr : 0 ≤ lam n ^ (-ρx) := (Real.rpow_pos_of_pos hl _).le
    calc 6 * ((κx / lam n) ^ 2 * (κx ^ 2 * dd))
        ≤ 6 * (κx ^ 2 * (κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α + ρx - 2))) * lam n ^ (-ρx)) := by
          linarith
      _ = 6 * (κx ^ 2 * (κx ^ 2 * (Kb ^ 2 * lam n ^ (2 * α + ρx - 2)))) * lam n ^ (-ρx) := by
          ring
      _ ≤ σlow ^ 2 * cm / 4 * lam n ^ (-ρx) := mul_le_mul_of_nonneg_right hf2n.le hlr
      _ = σlow ^ 2 / 4 * (cm * lam n ^ (-ρx)) := by ring
      _ ≤ σlow ^ 2 / 4 * mtilde M (μ n) (lam n) :=
          mul_le_mul_of_nonneg_left hSI (by positivity)
      _ ≤ σlow ^ 2 / 4 * mm := mul_le_mul_of_nonneg_left hmt (by positivity)
  have e : 6 * (κx ^ 2 * dd * mm + (κx / lam n) ^ 2 * (κx ^ 2 * dd) +
      κz ^ 2 * (κx ^ 2 * dd / μ n) * mm) =
      6 * (κx ^ 2 * dd + κz ^ 2 * (κx ^ 2 * dd / μ n)) * mm +
        6 * ((κx / lam n) ^ 2 * (κx ^ 2 * dd)) := by ring
  have hAm := mul_le_mul_of_nonneg_right hA hmm0
  have hfin : σlow ^ 2 / 4 * mm ≤ E := by
    linarith
  calc σlow ^ 2 / 4 * mtilde M (μ n) (lam n) ≤ σlow ^ 2 / 4 * mm :=
        mul_le_mul_of_nonneg_left hmt (by positivity)
    _ ≤ E := hfin
