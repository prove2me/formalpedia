-- Prove2me | solution 1 for UniformKIV.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:45:54.865871+00:00
-- url     : https://prove2.me/submissions/a191a22f-8146-415d-8d83-f882c5f60c81

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace Matrix
open MeasureTheory UniformKIV ContinuousLinearMap

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma ridge_unit {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r) :
    IsUnit (A + r • 1) := by
  let L := A + r • (1 : E →L[ℝ] E)
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp L
  have hc : IsCoercive B := by
    refine ⟨r, hr, fun x => ?_⟩
    change r * ‖x‖ * ‖x‖ ≤ ⟪A x + r • x, x⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [ha.inner_nonneg_left x]
  have eq : (⇑L) = ⇑hc.continuousLinearEquivOfBilin := by
    funext x
    exact ext_inner_right ℝ fun y => (hc.continuousLinearEquivOfBilin_apply x y).symm
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  change Function.Bijective L
  rw [eq]
  exact hc.continuousLinearEquivOfBilin.bijective

private lemma inverse_apply {A : E →L[ℝ] E} (hu : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  change (A * Ring.inverse A) x = x
  rw [Ring.mul_inverse_cancel _ hu, ContinuousLinearMap.one_apply]

private lemma ridge_positive {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r) :
    (Ring.inverse (A + r • 1)).IsPositive := by
  let B := A + r • (1 : E →L[ℝ] E)
  let R := Ring.inverse B
  have hb : B.IsPositive := ha.add (isPositive_one.smul_of_nonneg hr.le)
  have he : ∀ x, B (R x) = x := inverse_apply (ridge_unit ha hr)
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    have e : ⟪B (R x), R y⟫_ℝ = ⟪R x, B (R y)⟫_ℝ := hb.isSymmetric _ _
    rw [he, he] at e
    exact e.symm
  · intro x
    have e := hb.inner_nonneg_right (R x)
    rw [he] at e
    exact e

private lemma unique_min {A : E →L[ℝ] F} {R : F →L[ℝ] F} (hr : R.IsPositive)
    {r : ℝ} (h : 0 < r) (b : F) (x : E) :
    IsMinOn (fun y => ⟪b - A y, R (b - A y)⟫_ℝ + r * ‖y‖ ^ 2) Set.univ x ↔
      x = Ring.inverse ((adjoint A ∘L R ∘L A) + r • (1 : E →L[ℝ] E)) (adjoint A (R b)) := by
  let L := (adjoint A ∘L R ∘L A) + r • (1 : E →L[ℝ] E)
  let a := Ring.inverse L (adjoint A (R b))
  let f := fun y : E => ⟪b - A y, R (b - A y)⟫_ℝ + r * ‖y‖ ^ 2
  have ha : adjoint A (R (A a)) + r • a = adjoint A (R b) :=
    inverse_apply (ridge_unit (hr.adjoint_conj A) h) _
  have cross (y : E) : ⟪A y, R (b - A a)⟫_ℝ = r * ⟪y, a⟫_ℝ := by
    rw [map_sub, inner_sub_right, ← adjoint_inner_right, ← adjoint_inner_right, ← ha,
      inner_add_right, real_inner_smul_right]
    ring
  have expand (y : E) : f (a + y) = f a + ⟪A y, R (A y)⟫_ℝ + r * ‖y‖ ^ 2 := by
    have sym : ⟪b - A a, R (A y)⟫_ℝ = ⟪A y, R (b - A a)⟫_ℝ := by
      rw [real_inner_comm]
      exact hr.isSymmetric _ _
    dsimp only [f]
    rw [map_add, ← sub_sub, map_sub R (b - A a), inner_sub_left, inner_sub_right,
      inner_sub_right, sym, cross, ← real_inner_self_eq_norm_sq (a + y), inner_add_left,
      inner_add_right, inner_add_right, real_inner_comm a y, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  change IsMinOn f Set.univ x ↔ x = a
  rw [isMinOn_univ_iff]
  constructor
  · intro hx
    have he := expand (x - a)
    rw [add_sub_cancel] at he
    by_contra hne
    have hp := mul_pos h (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
    linarith [hr.inner_nonneg_right (A (x - a)), hx a]
  · intro hx y
    have he := expand (y - a)
    rw [add_sub_cancel] at he
    rw [hx]
    linarith [hr.inner_nonneg_right (A (y - a)), mul_nonneg h.le (sq_nonneg ‖y - a‖)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private lemma outer_integrable {f : Ω → E} {g : Ω → F} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) {a b : ℝ} (hfa : ∀ o, ‖f o‖ ≤ a) (hgb : ∀ o, ‖g o‖ ≤ b) :
    Integrable (fun o => outer (g o) (f o)) P := by
  have hc : Continuous (fun p : E × F => outer p.2 p.1) :=
    ((smulRightL ℝ E F).continuous.comp ((innerSL ℝ).continuous.comp continuous_fst)).clm_apply
      continuous_snd
  refine Integrable.of_bound (hc.comp_stronglyMeasurable (hf.prodMk hg)).aestronglyMeasurable
    (a * b) (Filter.Eventually.of_forall fun o => ?_)
  rw [outer, norm_smulRight_apply]
  have hnorm : ‖innerSL ℝ (f o)‖ ≤ a := calc
    _ ≤ ‖innerSL ℝ (E := E)‖ * ‖f o‖ := (innerSL ℝ).le_opNorm _
    _ ≤ 1 * ‖f o‖ := mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg _)
    _ ≤ a := by simpa using hfa o
  exact mul_le_mul hnorm (hgb o) (norm_nonneg _) ((norm_nonneg _).trans (hfa o))

private lemma outer_integral {f : Ω → E} {g : Ω → F}
    (hi : Integrable (fun o => outer (g o) (f o)) P) (x : E) (y : F) :
    ⟪y, (∫ o, outer (g o) (f o) ∂P) x⟫_ℝ = ∫ o, ⟪x, f o⟫_ℝ * ⟪y, g o⟫_ℝ ∂P := by
  rw [ContinuousLinearMap.integral_apply hi, ← integral_inner (hi.apply_continuousLinearMap x)]
  apply integral_congr_ae
  filter_upwards with o
  change ⟪y, ⟪f o, x⟫_ℝ • g o⟫_ℝ = _
  rw [real_inner_smul_right, real_inner_comm (f o)]

private lemma cov_positive {f : Ω → E} (hi : Integrable (fun o => outer (f o) (f o)) P) :
    (∫ o, outer (f o) (f o) ∂P).IsPositive := by
  let L := ∫ o, outer (f o) (f o) ∂P
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    change ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ
    rw [real_inner_comm, outer_integral hi, outer_integral hi]
    simp only [mul_comm]
  · intro x
    rw [real_inner_comm, outer_integral hi]
    exact integral_nonneg fun _ => mul_self_nonneg _

private lemma complete_square {L : E →L[ℝ] E} (hl : L.IsPositive) (hu : IsUnit L) (b : E) :
    (⨆ x : E, 2 * ⟪x, b⟫_ℝ - ⟪x, L x⟫_ℝ) = ⟪b, Ring.inverse L b⟫_ℝ := by
  let a := Ring.inverse L b
  have he : L a = b := inverse_apply hu _
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro x
    have hx := hl.inner_nonneg_right (x - a)
    have sym : ⟪a, L x⟫_ℝ = ⟪x, b⟫_ℝ := by
      rw [real_inner_comm, ← he]
      exact hl.isSymmetric _ _
    rw [map_sub, he, inner_sub_left, inner_sub_right, inner_sub_right, sym] at hx
    change _ ≤ ⟪b, a⟫_ℝ
    rw [real_inner_comm a b]
    linarith
  · intro w hw
    refine ⟨a, ?_⟩
    rw [he, real_inner_comm b a]
    change w < ⟪b, a⟫_ℝ at hw
    linarith

end Operators

theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) :
    ∀ h : Hx, (IsMinOn (advObj M μ lam) Set.univ h ↔ h = hml M μ lam) ∧
      (IsMinOn (regObj M μ lam) Set.univ h ↔ h = hml M μ lam) := by
  obtain ⟨hp, hx, hz, _, _, _, bx, bz, _, _, hres, hcond⟩ := hM
  let _ := hp
  let X := fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1
  let Z := fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1
  have mx : Measurable X := hx.comp measurable_snd.fst
  have mz : Measurable Z := hz.comp measurable_fst
  have hcross := outer_integrable (P := M.P) mx.stronglyMeasurable mz.stronglyMeasurable
    (fun o => bx o.2.1) (fun o => bz o.1)
  have hcov := outer_integrable (P := M.P) mz.stronglyMeasurable mz.stronglyMeasurable
    (fun o => bz o.1) (fun o => bz o.1)
  have hpos : (Sz M).IsPositive := cov_positive hcov
  have hr : Integrable (resid M) M.P := by
    have hm : Measurable (resid M) := measurable_snd.snd.sub (measurable_const.inner mx)
    exact Integrable.of_bound hm.aestronglyMeasurable σbar (by simpa [Real.norm_eq_abs] using hres)
  have hprod (g : Hz) : Integrable ((fun o => ⟪g, Z o⟫_ℝ) * resid M) M.P := by
    refine hr.bdd_mul (measurable_const.inner mz).aestronglyMeasurable (c := ‖g‖ * κz) ?_
    filter_upwards with o
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bz _) (norm_nonneg _))
  have hzero (g : Hz) : (∫ o, ((fun t => ⟪g, Z t⟫_ℝ) * resid M) o ∂M.P) = 0 := by
    have hm : @Measurable _ _ zSigma _ Z := hz.comp (Measurable.of_comap_le le_rfl)
    have hd : zSigma ≤ (inferInstance : MeasurableSpace (𝒵 × 𝒳 × ℝ)) := measurable_fst.comap_le
    have hce := condExp_mul_of_stronglyMeasurable_left
      (m := zSigma) (f := fun o => ⟪g, Z o⟫_ℝ) (measurable_const.inner hm).stronglyMeasurable
      (hprod g) hr
    rw [← integral_condExp (f := (fun o => ⟪g, Z o⟫_ℝ) * resid M) hd]
    have hnull : M.P[(fun o => ⟪g, Z o⟫_ℝ) * resid M | zSigma] =ᵐ[M.P] 0 := by
      filter_upwards [hce, hcond] with o ho he
      simp [ho, he]
    rw [integral_congr_ae hnull]
    simp
  have moment (h : Hx) (g : Hz) :
      (∫ o, (o.2.2 - ⟪h, M.ψ o.2.1⟫_ℝ) * ⟪g, M.ϕ o.1⟫_ℝ ∂M.P) =
        ⟪g, S M (M.h0 - h)⟫_ℝ := by
    have hi := (innerSL ℝ g).integrable_comp (hcross.apply_continuousLinearMap (M.h0 - h))
    have hb : Integrable (fun o => ⟪M.h0 - h, X o⟫_ℝ * ⟪g, Z o⟫_ℝ) M.P := by
      refine hi.congr (Filter.Eventually.of_forall fun o => ?_)
      change ⟪g, ⟪X o, M.h0 - h⟫_ℝ • Z o⟫_ℝ = _
      rw [real_inner_smul_right, real_inner_comm (M.h0 - h) (X o)]
    rw [show ⟪g, S M (M.h0 - h)⟫_ℝ = _ from outer_integral hcross _ _,
      ← zero_add (∫ o, ⟪M.h0 - h, X o⟫_ℝ * ⟪g, Z o⟫_ℝ ∂M.P), ← hzero g,
      ← integral_add (hprod g) hb]
    apply integral_congr_ae
    filter_upwards with o
    simp only [Pi.mul_apply, resid, X, Z, inner_sub_left]
    ring
  have obj : advObj M μ lam = regObj M μ lam := by
    funext h
    let L := Sz M + μ • (1 : Hz →L[ℝ] Hz)
    have hl : L.IsPositive := hpos.add (isPositive_one.smul_of_nonneg hμ.le)
    unfold advObj regObj
    congr 1
    refine Eq.trans ?_ (complete_square hl (ridge_unit hpos hμ) (S M (M.h0 - h)))
    apply iSup_congr
    intro g
    rw [moment]
    have hsq : (∫ o, ⟪g, M.ϕ o.1⟫_ℝ ^ 2 ∂M.P) = ⟪g, Sz M g⟫_ℝ := by
      simpa only [sq, Z, Sz] using (outer_integral hcov g g).symm
    rw [hsq]
    change _ = _ - ⟪g, Sz M g + μ • g⟫_ℝ
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  intro h
  rw [obj, and_self]
  have hreg : regObj M μ lam = fun y => ⟪S M M.h0 - S M y, Rz M μ (S M M.h0 - S M y)⟫_ℝ +
      lam * ‖y‖ ^ 2 := by funext y; simp only [regObj, map_sub]
  rw [hreg]
  exact unique_min (A := S M) (ridge_positive hpos hμ) hlam (S M M.h0) h
