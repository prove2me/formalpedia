-- Prove2me | solution 1 for UniformKIV.localWidth_Sigma_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:02:41.796165+00:00
-- url     : https://prove2.me/submissions/1a261c36-15d7-4c2a-a955-39f2947d8cd6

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
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m →
      localWidth (SigmaU M (μ n) (lam n)) m ≤ C / lam n * localWidth (Sx M) m := by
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
  set B0 := κx ^ 2 * Kb ^ 2 + κz ^ 2 * (κx ^ 2 * Kb ^ 2) + σbar ^ 2 + κx ^ 2 * (κx ^ 2 * Kb ^ 2)
  have hB0 : 0 ≤ B0 := by positivity
  set C0 := κx ^ 2 * Kb ^ 2 + 2 * κz ^ 2 * (κx * Kb) ^ 2 + σbar ^ 2 with hC0
  have hC00 : 0 ≤ C0 := by positivity
  set C := 2 * Real.sqrt (C0 + 1) with hC
  have hCpos : 0 < C := by have := Real.sqrt_pos.2 (by linarith : (0:ℝ) < C0 + 1); linarith
  have hC2 : C ^ 2 = 4 * (C0 + 1) := by
    rw [hC, mul_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hκx0 := hM.2.2.2.1
  have hκz0 := hM.2.2.2.2.1
  have hσ0 := hM.2.2.2.2.2.1
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hcev, eventually_ge_atTop N0] with n hcn hn0
  have hμl : μ n ≤ lam n := by
    rw [hregime n]
    have := Real.rpow_le_rpow_of_exponent_ge (hμ0 n) (hμ1 n).le hι1
    simpa using this
  obtain ⟨h1, h2⟩ := proposition_1_v2 M κx κz σbar hM α w0 hA1 β r hA2 hWS (μ n) (lam n)
    (hμ0 n) hμl (hl1 n).le (hN0 n hn0) 1
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at h1 h2
  set x := specConst β * r * μ n ^ β / lam n ^ ((1 : ℝ) / 2)
  have hl := hl0 n
  have hlα : 0 ≤ lam n ^ α := (Real.rpow_pos_of_pos hl _).le
  have hsα := specConst_le_one hα0 hα1
  have hsα0 := specConst_nonneg hα0 hα1
  -- bias bound ‖d‖ ≤ Kb λ^α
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
  set dd := ‖M.h0 - hml M (μ n) (lam n)‖ ^ 2
  have hdd : dd ≤ Kb ^ 2 * lam n ^ (2 * α) := by
    have : lam n ^ (2 * α) = (lam n ^ α) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; ring_nf
    rw [this, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hdb 2
  have hl2 : lam n ^ (2 * α) ≤ lam n := by
    have := Real.rpow_le_rpow_of_exponent_ge hl (hl1 n).le hαh
    simpa using this
  have hm2 : lam n ^ (2 * α) ≤ μ n := by
    rw [hregime n, ← Real.rpow_mul (hμ0 n).le]
    have := Real.rpow_le_rpow_of_exponent_ge (hμ0 n) (hμ1 n).le
      (show (1 : ℝ) ≤ ι * (2 * α) by linarith)
    simpa using this
  have hddl : dd ≤ Kb ^ 2 * lam n := hdd.trans (mul_le_mul_of_nonneg_left hl2 (sq_nonneg _))
  have hdd_l : dd / lam n ≤ Kb ^ 2 := (div_le_iff₀ hl).2 hddl
  have hdd_m : dd / μ n ≤ Kb ^ 2 :=
    (div_le_iff₀ (hμ0 n)).2 (hdd.trans (mul_le_mul_of_nonneg_left hm2 (sq_nonneg _)))
  have hdd1 : dd ≤ Kb ^ 2 := hddl.trans (mul_le_of_le_one_right (sq_nonneg _) (hl1 n).le)
  set d := M.h0 - hml M (μ n) (lam n) with hd
  have hdμ : ‖d‖ ≤ Kb * Real.sqrt (μ n) := by
    have h1 : ‖d‖ ^ 2 ≤ (Kb * Real.sqrt (μ n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hμ0 n).le]
      have := (div_le_iff₀ (hμ0 n)).1 hdd_m; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  have hsμ1 : Real.sqrt (μ n) ≤ 1 := Real.sqrt_le_one.mpr (hμ1 n).le
  have hd1 : ‖d‖ ≤ Kb := hdμ.trans (mul_le_of_le_one_right hKb0 hsμ1)
  have hsμ : 0 < Real.sqrt (μ n) := Real.sqrt_pos.2 (hμ0 n)
  have hp : ‖Rz M (μ n) (S M d)‖ ≤ κx * Kb := by
    have := RzS_norm_le M hM (hμ0 n) d
    refine this.trans ?_
    rw [div_le_iff₀ hsμ]
    calc κx * ‖d‖ ≤ κx * (Kb * Real.sqrt (μ n)) := mul_le_mul_of_nonneg_left hdμ hκx0.le
      _ = κx * Kb * Real.sqrt (μ n) := by ring
  -- spectral comparison
  have hρ2 : ρx < 2 := by
    have h1 : 1 ≤ 1 / ι := by rw [le_div_iff₀ hι0]; linarith
    linarith [hTable3.1]
  intro m hm
  set T' : Hx →L[ℝ] Hx := C • TmlInv M (μ n) (lam n) with hT'
  have hT'sym : ∀ x y, ⟪T' x, y⟫_ℝ = ⟪x, T' y⟫_ℝ := by
    intro x y
    simp only [hT', ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right,
      conj_trivial]
    rw [TmlInv_sym M hM (hμ0 n) hl]
  have hT'n : ∀ x, ‖T' x‖ ≤ C / lam n * ‖x‖ := by
    intro x
    simp only [hT', ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hCpos]
    calc C * ‖TmlInv M (μ n) (lam n) x‖ ≤ C * (‖x‖ / lam n) :=
          mul_le_mul_of_nonneg_left (TmlInv_norm M hM (hμ0 n) hl x) hCpos.le
      _ = C / lam n * ‖x‖ := by ring
  have hSxpos : ∀ x, 0 ≤ ⟪x, Sx M x⟫_ℝ := by
    intro x
    rw [inner_Sx M hM x x]
    exact integral_nonneg fun o => by rw [real_inner_comm x]; exact mul_self_nonneg _
  have hLoew : ∀ x, ⟪x, SigmaU M (μ n) (lam n) x⟫_ℝ ≤ ⟪x, (T' ∘L Sx M ∘L T') x⟫_ℝ := by
    intro x
    have e : ⟪x, (T' ∘L Sx M ∘L T') x⟫_ℝ = C ^ 2 *
        ⟪TmlInv M (μ n) (lam n) x, Sx M (TmlInv M (μ n) (lam n) x)⟫_ℝ := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [← hT'sym]
      simp only [hT', ContinuousLinearMap.smul_apply, map_smul, inner_smul_left,
        inner_smul_right, conj_trivial]
      ring
    rw [e]
    have hcov := cov_le_Sx M hM (hμ0 n) hl x
    have hG := hSxpos (TmlInv M (μ n) (lam n) x)
    have hcoef : 4 * (κx ^ 2 * ‖d‖ ^ 2 + 2 * κz ^ 2 * ‖Rz M (μ n) (S M d)‖ ^ 2 + σbar ^ 2) ≤
        C ^ 2 := by
      rw [hC2, hC0]
      have h1 : ‖d‖ ^ 2 ≤ Kb ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd1 2
      have h2 : ‖Rz M (μ n) (S M d)‖ ^ 2 ≤ (κx * Kb) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hp 2
      have h3 : κx ^ 2 * ‖d‖ ^ 2 ≤ κx ^ 2 * Kb ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have h4 : 2 * κz ^ 2 * ‖Rz M (μ n) (S M d)‖ ^ 2 ≤ 2 * κz ^ 2 * (κx * Kb) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    exact hcov.trans (mul_le_mul_of_nonneg_right hcoef hG)
  have hTpos : ∀ x, 0 ≤ ⟪x, (T' ∘L Sx M ∘L T') x⟫_ℝ := fun x =>
    (Sigma_pos M hM (hμ0 n) hl x).trans (hLoew x)
  have hpd : 1 < 1 / (ρx - 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hsumm : Summable fun s : ℕ => if m < s then eigenvalue (Sx M) s else 0 := by
    have hs := (Real.summable_nat_rpow (p := -1 / (ρx - 1))).2 (by
      rw [neg_div]; linarith)
    refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) (hs.mul_left (cux * ωx))
    · split_ifs with h
      · exact eig_nonneg _ hSxpos s
      · exact le_rfl
    · split_ifs with h
      · exact (hGx.2.2.2.2.2 s (by omega)).2
      · exact mul_nonneg (mul_nonneg (hGx.2.2.2.1.le.trans hGx.2.2.2.2.1) hGx.2.2.1.le)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsq := lwSq_le _ _ (sq_nonneg (C / lam n)) m
    (fun s _ => eig_nonneg _ (Sigma_pos M hM (hμ0 n) hl) s)
    (fun s hs => (eig_mono _ _ (Sigma_pos M hM (hμ0 n) hl) hLoew s).trans
      (eig_conj_le T' (Sx M) hT'sym (by positivity) hT'n hSxpos s hs)) hsumm
  unfold localWidth
  calc Real.sqrt (localWidthSq (SigmaU M (μ n) (lam n)) m)
      ≤ Real.sqrt ((C / lam n) ^ 2 * localWidthSq (Sx M) m) := Real.sqrt_le_sqrt hsq
    _ = C / lam n * Real.sqrt (localWidthSq (Sx M) m) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
