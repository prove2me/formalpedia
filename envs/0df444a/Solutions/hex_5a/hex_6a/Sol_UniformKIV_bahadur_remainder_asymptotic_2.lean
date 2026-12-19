-- Prove2me | solution 2 for UniformKIV.bahadur_remainder_asymptotic
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:38:13.150348+00:00
-- url     : https://prove2.me/submissions/d3259676-c237-4367-ad00-341241ae2214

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

end Operators

open ProbabilityTheory UniformSpace TopologicalSpace
open scoped TensorProduct

section Concentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private noncomputable def rho (x : E) := Real.sqrt (1 + ‖x‖ ^ 2)
private noncomputable def pot (x : E) := Real.exp (rho x)
private noncomputable def grad (x : E) := (pot x / rho x) • x

private lemma rho_sq (x : E) : rho x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)

private lemma rho_ge (x : E) : 1 ≤ rho x ∧ ‖x‖ ≤ rho x := by
  have h := rho_sq x
  have h0 : 0 ≤ rho x := Real.sqrt_nonneg _
  constructor <;> nlinarith [sq_nonneg ‖x‖]

private lemma step_bound (x y : E) {d : ℝ} (hd : d ≤ 1) (hy : ‖y‖ ^ 2 ≤ d) :
    pot (x + y) ≤ Real.exp (2*d) * pot x + ⟪grad x, y⟫_ℝ := by
  have h := (rho_ge x).1
  have h0 : 0 < rho x := by linarith
  have h0' := (rho_ge (x+y)).1
  have he : rho (x+y)^2 = rho x^2 + 2 * ⟪x,y⟫_ℝ + ‖y‖^2 := by
    rw [rho_sq, rho_sq, norm_add_sq_real]
    ring
  have hi := (abs_real_inner_le_norm x y).trans
    (mul_le_mul_of_nonneg_right (rho_ge x).2 (norm_nonneg y))
  let z := rho (x+y) - rho x
  have hz : |z| ≤ ‖y‖ := by
    obtain ⟨h1,h2⟩ := abs_le.mp hi
    unfold z
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg y]
  have hle : z ≤ ⟪x,y⟫_ℝ / rho x + d := by
    rw [← sub_le_iff_le_add, le_div_iff₀ h0]
    have hd' : 0 ≤ d := (sq_nonneg _).trans hy
    unfold z
    nlinarith [sq_nonneg (rho (x+y) - rho x), mul_le_mul_of_nonneg_right h hd']
  have hs : z^2 ≤ d := (sq_le_sq.mpr (by simpa using hz : |z| ≤ |‖y‖|)).trans hy
  have ht := Real.abs_exp_sub_one_sub_id_le (hz.trans (by nlinarith [norm_nonneg y]))
  have hE : Real.exp z ≤ Real.exp (2*d) + ⟪x,y⟫_ℝ / rho x := by
    linarith [le_abs_self (Real.exp z - 1 - z), Real.add_one_le_exp (2*d)]
  have hp : 0 < pot x := Real.exp_pos _
  have heq : pot (x+y) = Real.exp z * pot x := by
    unfold pot z
    rw [← Real.exp_add, sub_add_cancel]
  rw [heq, grad, real_inner_smul_left]
  refine (mul_le_mul_of_nonneg_right hE hp.le).trans_eq ?_
  ring

variable [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma exp_sum {n : ℕ} (Z : Fin n → Ω → E) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hz : ∀ i, ∫ o, Z i o ∂P = 0)
    {d : ℝ} (hd : d ≤ 1) (hb : ∀ i, ∀ᵐ o ∂P, ‖Z i o‖ ^ 2 ≤ d) (s : Finset (Fin n)) :
    (∫ o, pot ((∑ i ∈ s, Z i) o) ∂P) ≤ Real.exp (1 + 2*d*s.card) := by
  classical
  have hpc : Continuous (pot (E := E)) := by unfold pot rho; fun_prop
  have hgc : Continuous (grad (E := E)) := by
    unfold grad
    exact (hpc.div (by unfold rho; fun_prop) (fun x => ne_of_gt (zero_lt_one.trans_le (rho_ge x).1))).smul continuous_id
  have hsum (u : Finset (Fin n)) : Measurable (∑ i ∈ u, Z i) := by
    simpa only [← Finset.sum_apply] using Finset.measurable_sum (f := Z) u (fun i _ => hm i)
  have hbound (u : Finset (Fin n)) : ∀ᵐ o ∂P, pot ((∑ i ∈ u, Z i) o) ≤ Real.exp (1 + u.card) := by
    filter_upwards [ae_all_iff.mpr hb] with o ho
    let v := (∑ i ∈ u, Z i) o
    have hnorm : ‖v‖ ≤ u.card := by
      unfold v
      rw [Finset.sum_apply]
      refine (norm_sum_le _ _).trans ?_
      simpa using (Finset.sum_le_sum (s := u) (g := fun _ => (1:ℝ)) (f := fun i => ‖Z i o‖)
        (fun i _ => by nlinarith [ho i]))
    apply Real.exp_le_exp.mpr
    change rho v ≤ _
    nlinarith [rho_sq v, (rho_ge v).1, norm_nonneg v]
  have hint (u : Finset (Fin n)) : Integrable (fun o => pot ((∑ i ∈ u, Z i) o)) P := by
    refine Integrable.of_bound (hpc.measurable.comp (hsum u)).aestronglyMeasurable
      (Real.exp (1 + u.card)) ?_
    filter_upwards [hbound u] with o ho
    rwa [Real.norm_eq_abs, abs_of_pos (show 0 < pot _ from Real.exp_pos _)]
  induction s using Finset.induction_on with
  | empty => simp [pot, rho]
  | @insert i u hu ih =>
    let X := ∑ j ∈ u, Z j
    let G := fun o => grad (X o)
    have hg : Integrable G P := by
      refine Integrable.of_bound (hgc.measurable.comp (hsum u)).aestronglyMeasurable
        (Real.exp (1 + u.card)) ?_
      filter_upwards [hbound u] with o ho
      change ‖(pot (X o) / rho (X o)) • X o‖ ≤ _
      have h1 := zero_lt_one.trans_le (rho_ge (X o)).1
      have hp : 0 < pot (X o) := Real.exp_pos _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hp h1)]
      refine le_trans ?_ ho
      rw [div_mul_eq_mul_div, div_le_iff₀ h1]
      exact mul_le_mul_of_nonneg_left (rho_ge _).2 hp.le
    have hzi : Integrable (Z i) P := by
      refine Integrable.of_bound (hm i).aestronglyMeasurable 1 ?_
      filter_upwards [hb i] with o h
      nlinarith
    have hind : IndepFun G (Z i) P := (hi.indepFun_finsetSum_of_notMem hm hu).comp
      hgc.measurable measurable_id
    let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
    have hc := hind.integrable_bilin hg hzi B
    have hc0 := hind.integral_bilin hg hzi B
    rw [hz, map_zero] at hc0
    refine le_trans (integral_mono_ae (hint _) (((hint u).const_mul (Real.exp (2*d))).add hc) ?_) ?_
    · filter_upwards [hb i] with o ho
      rw [Finset.sum_insert hu, Pi.add_apply, add_comm (Z i o)]
      exact step_bound (X o) (Z i o) hd ho
    · simp only [Pi.add_apply]
      rw [integral_add ((hint u).const_mul _) hc, hc0, add_zero, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, Finset.card_insert_of_notMem hu, Nat.cast_add_one]
      congr 1
      ring

private noncomputable def tol (K : ℝ) (n : ℕ) (η : ℝ) := 20 * K * lfun η / Real.sqrt n

private lemma mean_concentration {n : ℕ} (hn : 0 < n) {K η : ℝ} (hk : 0 < K)
    (hη : 0 < η) (hη1 : η < 1) {f : Ω → E} (hf : Measurable f)
    (hb : ∀ᵐ o ∂P, ‖f o‖ ≤ K) :
    (Measure.pi (fun _ : Fin n => P)).real {D |
      tol K n η < ‖(n : ℝ)⁻¹ • ∑ i, f (D i) - ∫ o, f o ∂P‖} ≤ η := by
  let a := ∫ o, f o ∂P
  let r := Real.sqrt n
  let c := (2 * K * r)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hc : 0 < c := by unfold c; positivity
  have hr2 : r ^ 2 = n := Real.sq_sqrt (by positivity)
  let Z := fun o => c • (f o - a)
  let Q := Measure.pi (fun _ : Fin n => P)
  let X := fun (i : Fin n) (D : Fin n → Ω) => Z (D i)
  have hm : Measurable Z := measurable_const.smul (hf.sub measurable_const)
  have hi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable K hb
  have ha : ‖a‖ ≤ K := (norm_integral_le_integral_norm _).trans (by
    simpa using integral_mono_ae hi.norm (integrable_const K) hb)
  have hz : ∫ o, Z o ∂P = 0 := by
    unfold Z
    rw [integral_smul, integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    simp [a]
  have hz' (i : Fin n) : ∫ D, X i D ∂Q = 0 := by
    have he := measurePreserving_eval (fun _ : Fin n => P) i
    rw [← hz, ← he.map_eq, integral_map he.measurable.aemeasurable hm.aestronglyMeasurable]
  have hb' (i : Fin n) : ∀ᵐ D ∂Q, ‖X i D‖ ^ 2 ≤ (n:ℝ)⁻¹ := by
    have hv : ∀ᵐ D ∂Q, ‖f (D i)‖ ≤ K := (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hb
    filter_upwards [hv] with D ho
    change ‖c • (f (D i) - a)‖ ^ 2 ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hw : ‖f (D i) - a‖ ≤ 2 * K := (norm_sub_le _ _).trans (by linarith)
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw hc.le) 2).trans_eq ?_
    unfold c
    rw [← hr2]
    field_simp
  have h1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have he := exp_sum (P := Q) X (fun i => hm.comp (measurable_pi_apply i))
    (iIndepFun_pi (X := fun _ => Z) (fun _ => hm.aemeasurable)) hz' h1 hb' Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, mul_assoc, inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0),
    show (1:ℝ) + 2 * 1 = 3 by norm_num] at he
  let F := fun D => pot ((∑ i, X i) D)
  have hint : Integrable F Q := by
    have hmf : Measurable F := (show Continuous (pot (E := E)) by unfold pot rho; fun_prop).measurable.comp
      (by
        simpa only [← Finset.sum_apply] using Finset.measurable_sum (f := X) Finset.univ
          (fun i _ => hm.comp (measurable_pi_apply i)))
    refine Integrable.of_bound hmf.aestronglyMeasurable (Real.exp (1 + n)) ?_
    filter_upwards [ae_all_iff.mpr hb'] with D ho
    let v := (∑ i, X i) D
    have hnorm : ‖v‖ ≤ n := by
      unfold v
      rw [Finset.sum_apply]
      refine (norm_sum_le _ _).trans ?_
      simpa using (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (1:ℝ)) (f := fun i => ‖X i D‖)
        (fun i _ => by nlinarith [ho i]))
    change ‖Real.exp (rho v)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    nlinarith [rho_sq v, (rho_ge v).1, norm_nonneg v]
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (show 0 ≤ᵐ[Q] F from ae_of_all _ fun _ => (Real.exp_pos _).le) hint (Real.exp 3 / η)
  have hprob : Q.real {D | Real.exp 3 / η ≤ F D} ≤ η := by
    apply (mul_le_mul_iff_of_pos_left (div_pos (Real.exp_pos 3) hη)).mp
    rw [div_mul_cancel₀ _ hη.ne']
    exact hmark.trans he
  refine le_trans (measureReal_mono ?_) hprob
  intro D hd
  let v := (∑ i, X i) D
  have eq : (n:ℝ)⁻¹ • ∑ i, f (D i) - a = ((n:ℝ)⁻¹ * c⁻¹) • v := by
    unfold v X Z
    rw [Finset.sum_apply, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, mul_smul,
      inv_smul_smul₀ hc.ne', smul_sub, inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]
  change tol K n η < ‖(n:ℝ)⁻¹ • ∑ i, f (D i) - a‖ at hd
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), tol] at hd
  have hbig : 10 * lfun η < ‖v‖ := by
    change 20 * K * lfun η / r < _ at hd
    unfold c at hd
    rw [← hr2] at hd
    field_simp at hd
    linarith
  change Real.exp 3 / η ≤ Real.exp (rho v)
  rw [← Real.exp_log hη, ← Real.exp_sub, Real.exp_le_exp]
  rw [lfun, Real.log_div (by norm_num) hη.ne'] at hbig
  linarith [Real.log_two_gt_d9, Real.log_nonpos hη.le hη1.le, (rho_ge v).2]

end Concentration

private lemma outer_concentration {E F Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [SeparableSpace F] [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {K η : ℝ} (hk : 0 < K)
    (hη : 0 < η) (hη1 : η < 1) {f : Ω → E} {g : Ω → F} (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (ha : ∀ o, ‖f o‖ ≤ a) (hb : ∀ o, ‖g o‖ ≤ b) (hab : a * b ≤ K) :
    (Measure.pi (fun _ : Fin n => P)).real {D |
      tol K n η < ‖(n : ℝ)⁻¹ • ∑ i, outer (g (D i)) (f (D i)) - ∫ o, outer (g o) (f o) ∂P‖} ≤ η := by
  let t : E × F → E ⊗[ℝ] F := fun p => p.1 ⊗ₜ[ℝ] p.2
  have ht : Continuous t := TensorProduct.continuous_tmul
  let _ : SeparableSpace (E ⊗[ℝ] F) := by
    have hs := (isSeparable_range ht).span (R := ℝ)
    have he : Set.range t = {q | ∃ u v, u ⊗ₜ[ℝ] v = q} := by
      ext q
      exact ⟨fun ⟨⟨u,v⟩,h⟩ => ⟨u,v,h⟩, fun ⟨u,v,h⟩ => ⟨(u,v),h⟩⟩
    rw [he, TensorProduct.span_tmul_eq_top] at hs
    exact isSeparable_univ_iff.mp hs
  let H := Completion (E ⊗[ℝ] F)
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  let T := fun o => (↑(f o ⊗ₜ[ℝ] g o) : H)
  have hm : Measurable T := ((Completion.continuous_coe _).comp ht).measurable.comp (hf.prodMk hg)
  have hT : ∀ᵐ o ∂P, ‖T o‖ ≤ K := by
    filter_upwards with o
    unfold T
    rw [Completion.norm_coe, TensorProduct.norm_tmul]
    exact (mul_le_mul (ha o) (hb o) (norm_nonneg _) ((norm_nonneg _).trans (ha o))).trans hab
  have hi := outer_integrable (P := P) hf.stronglyMeasurable hg.stronglyMeasurable ha hb
  have hit := Integrable.of_bound hm.aestronglyMeasurable K hT
  refine le_trans (measureReal_mono ?_) (mean_concentration hn hk hη hη1 hm hT)
  intro D hD
  let B := (n : ℝ)⁻¹ • ∑ i, outer (g (D i)) (f (D i)) - ∫ o, outer (g o) (f o) ∂P
  let V := (n : ℝ)⁻¹ • ∑ i, T (D i) - ∫ o, T o ∂P
  have he (x : E) (y : F) : ⟪y, B x⟫_ℝ = ⟪(↑(x ⊗ₜ[ℝ] y) : H), V⟫_ℝ := by
    unfold B V
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      inner_sub_right, real_inner_smul_right, inner_sum, outer_integral hi,
      inner_sub_right, real_inner_smul_right, inner_sum, ← integral_inner hit]
    simp only [T, Completion.inner_coe, TensorProduct.inner_tmul, outer, smulRight_apply,
      innerSL_apply_apply, real_inner_smul_right, real_inner_comm x]
  have hle : ‖B‖ ≤ ‖V‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    by_cases h : B x = 0
    · rw [h, norm_zero]; positivity
    have hs := (he x (B x)).trans_le (real_inner_le_norm _ _)
    rw [real_inner_self_eq_norm_sq, Completion.norm_coe, TensorProduct.norm_tmul] at hs
    apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr h)).mp
    nlinarith only [hs]
  exact lt_of_lt_of_le hD hle

private lemma residual_mean {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    {M : KIVModel 𝒵 𝒳 Hx Hz} {a b c : ℝ} (hs : Standing M a b c) :
    (∫ o, resid M o • M.ϕ o.1 ∂M.P) = 0 := by
  obtain ⟨hp,hx,hz,_,_,_,_,bz,_,_,hb,he⟩ := hs
  let X := fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1
  let Z := fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1
  have mx : Measurable X := hx.comp measurable_snd.fst
  have mz : Measurable Z := hz.comp measurable_fst
  have hm : Measurable (resid M) := measurable_snd.snd.sub (measurable_const.inner mx)
  have hr := Integrable.of_bound (μ := M.P) hm.aestronglyMeasurable c (by simpa [Real.norm_eq_abs] using hb)
  have hi : Integrable (fun o => resid M o • Z o) M.P := by
    refine Integrable.of_bound (hm.smul mz).aestronglyMeasurable (c*b) ?_
    filter_upwards [hb] with o ho
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ho (bz _) (norm_nonneg _) ((abs_nonneg _).trans ho)
  apply ext_inner_left ℝ
  intro y
  have hh : Integrable ((fun o => ⟪y, Z o⟫_ℝ) * resid M) M.P := by
    refine hr.bdd_mul (measurable_const.inner mz).aestronglyMeasurable (c := ‖y‖ * b) ?_
    filter_upwards with o
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bz _) (norm_nonneg _))
  have hmz : @Measurable _ _ zSigma _ Z := hz.comp (Measurable.of_comap_le le_rfl)
  have hd : zSigma ≤ (inferInstance : MeasurableSpace (𝒵 × 𝒳 × ℝ)) := measurable_fst.comap_le
  have hce := condExp_mul_of_stronglyMeasurable_left
    (m := zSigma) (f := fun o => ⟪y, Z o⟫_ℝ) (measurable_const.inner hmz).stronglyMeasurable hh hr
  have hnull : M.P[(fun o => ⟪y, Z o⟫_ℝ) * resid M | zSigma] =ᵐ[M.P] 0 := by
    filter_upwards [hce, he] with o ho h
    simp [ho, h]
  rw [inner_zero_right, ← integral_inner hi]
  refine Eq.trans (b := ∫ o, ((fun w => ⟪y, Z w⟫_ℝ) * resid M) o ∂M.P) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with o
    simp [real_inner_smul_right, mul_comm]
  · rw [← integral_condExp (f := (fun o => ⟪y, Z o⟫_ℝ) * resid M) hd, integral_congr_ae hnull]
    simp

section Saddle

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma energy {Z : F →L[ℝ] F} (hz : Z.IsPositive) {μ l : ℝ} (hμ : 0 < μ)
    (hl : μ ≤ l) (hl1 : l ≤ 1) (A : E →L[ℝ] F) (h p : E) (g q : F)
    (he : l • h = adjoint A g + p) (hg : Z g + μ • g = q - A h) :
    μ * max ‖h‖ ‖g‖ ≤ ‖p‖ + ‖q‖ ∧ l * Real.sqrt μ * ‖h‖ ≤ ‖p‖ + ‖q‖ := by
  let a := max ‖h‖ ‖g‖
  let b := ‖p‖ + ‖q‖
  have hh : ‖h‖ ≤ a := le_max_left _ _
  have hh' : ‖g‖ ≤ a := le_max_right _ _
  have ha : 0 ≤ a := (norm_nonneg _).trans hh
  have hb : 0 ≤ b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1 := congrArg (fun y => ⟪h,y⟫_ℝ) he
  have h2 := congrArg (fun y => ⟪y,g⟫_ℝ) hg
  change ⟪h,l • h⟫_ℝ = ⟪h,adjoint A g+p⟫_ℝ at h1
  change ⟪Z g + μ • g,g⟫_ℝ = ⟪q - A h,g⟫_ℝ at h2
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inner_add_right, adjoint_inner_right] at h1
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_sub_left] at h2
  have hbound : l * ‖h‖ ^ 2 + μ * ‖g‖ ^ 2 ≤ b * a := by
    unfold b
    linarith only [h1, h2, hz.inner_nonneg_left g,
      (real_inner_le_norm h p).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)),
      (real_inner_le_norm q g).trans (mul_le_mul_of_nonneg_left hh' (norm_nonneg _))]
  have hmax : μ * a ≤ b := by
    rcases ha.eq_or_lt with e|e
    · rw [← e, mul_zero]; exact hb
    apply (mul_le_mul_iff_of_pos_right e).mp
    refine le_trans ?_ hbound
    unfold a
    rcases le_total ‖h‖ ‖g‖ with hle|hle
    · rw [max_eq_right hle]
      nlinarith only [mul_nonneg (hμ.le.trans hl) (sq_nonneg ‖h‖)]
    · rw [max_eq_left hle]
      nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖h‖), mul_nonneg hμ.le (sq_nonneg ‖g‖)]
  refine ⟨hmax, le_of_sq_le_sq ?_ hb⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hμ.le]
  have h3 : l * ‖h‖^2 ≤ b * a := (le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg _))).trans hbound
  have h4 : l^2 ≤ l := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖h‖)).trans h3) hμ.le,
    mul_le_mul_of_nonneg_left hmax hb]

private lemma solve_system {Z : F →L[ℝ] F} (hz : Z.IsPositive) {μ l : ℝ}
    (hμ : 0 < μ) (hl : 0 < l) (A : E →L[ℝ] F) (p : E) (q : F) :
    let R := Ring.inverse (Z + μ • 1)
    let h := Ring.inverse ((adjoint A ∘L R ∘L A) + l • 1) (p + adjoint A (R q))
    l • h = adjoint A (R (q - A h)) + p := by
  let R := Ring.inverse (Z + μ • 1)
  let h := Ring.inverse ((adjoint A ∘L R ∘L A) + l • 1) (p + adjoint A (R q))
  have hT := (ridge_positive hz hμ).adjoint_conj A
  have he : adjoint A (R (A h)) + l • h = p + adjoint A (R q) :=
    inverse_apply (ridge_unit hT hl) _
  change l • h = adjoint A (R (q - A h)) + p
  rw [map_sub, map_sub]
  exact (eq_sub_of_add_eq' he).trans (by abel)

private lemma op_est {A : E →L[ℝ] F} {δ : ℝ} (hA : ‖A‖ ≤ δ) (x : E) :
    ‖A x‖ ≤ δ * ‖x‖ := (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

private lemma remainder {Z W : F →L[ℝ] F} (hz : Z.IsPositive) (hw : W.IsPositive)
    {μ l δ : ℝ} (hμ : 0 < μ) (hl : μ ≤ l) (hl1 : l ≤ 1)
    (A B : E →L[ℝ] F) (h p u : E) (g q v : F)
    (hd : ‖B - A‖ ≤ δ) (hc : ‖W - Z‖ ≤ δ)
    (h1 : l • h = adjoint B g + p) (h2 : W g + μ • g = q - B h)
    (h3 : l • u = adjoint A v + p) (h4 : Z v + μ • v = q - A u) :
    l * Real.sqrt μ * ‖h - u‖ ≤ 3 * δ * (‖p‖ + ‖q‖) / μ := by
  let m := max ‖h‖ ‖g‖
  have hd0 := (norm_nonneg _).trans hd
  have hE := (energy hw hμ hl hl1 B h p g q h1 h2).1
  have hma : μ * m ≤ ‖p‖ + ‖q‖ := hE
  have h1' : l • (h-u) = adjoint A (g-v) + adjoint (B-A) g := by
    rw [smul_sub, h1, h3, map_sub, map_sub, ContinuousLinearMap.sub_apply]
    abel
  have h2' : Z (g-v) + μ • (g-v) = (-(B-A) h - (W-Z) g) - A (h-u) := by
    rw [map_sub, smul_sub, map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
    rw [show μ • g = q - B h - W g from eq_sub_of_add_eq' h2,
      show μ • v = q - A u - Z v from eq_sub_of_add_eq' h4]
    abel
  refine (energy hz hμ hl hl1 A _ _ _ _ h1' h2').2.trans ?_
  have hleft := op_est (show ‖adjoint (B-A)‖ ≤ δ from (adjoint.norm_map _).trans_le hd) g
  have hright := norm_sub_le (-(B-A) h) ((W-Z) g)
  rw [norm_neg] at hright
  have hhh : ‖h‖ ≤ m := le_max_left _ _
  have hgg : ‖g‖ ≤ m := le_max_right _ _
  refine le_trans (b := 3 * δ * m) ?_ ?_
  · linarith only [hleft, hright, op_est hd h, op_est hc g,
      mul_le_mul_of_nonneg_left hhh hd0, mul_le_mul_of_nonneg_left hgg hd0]
  · rw [le_div_iff₀ hμ]
    linarith only [mul_le_mul_of_nonneg_left hma hd0]

end Saddle

private lemma center_sum {n : ℕ} (hn : 0 < n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin n → E) (y : E) :
    (n : ℝ)⁻¹ • (∑ i, x i) - y = (n : ℝ)⁻¹ • ∑ i, (x i - y) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]

section Empirical

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {n : ℕ} (D : Fin n → 𝒵 × 𝒳 × ℝ)

private lemma sz_pos : (SzHat M n D).IsPositive := by
  apply IsPositive.smul_of_nonneg _ (by positivity)
  apply isPositive_sum
  intro i _
  let z := M.ϕ (D i).1
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    change ⟪⟪z, x⟫_ℝ • z, y⟫_ℝ = ⟪x, ⟪z, y⟫_ℝ • z⟫_ℝ
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm x z, mul_comm]
  · intro x
    change 0 ≤ ⟪⟪z, x⟫_ℝ • z, x⟫_ℝ
    rw [real_inner_smul_left]
    exact mul_self_nonneg _

private noncomputable def noiseAvg : Hz := (n:ℝ)⁻¹ • ∑ i, resid M (D i) • M.ϕ (D i).1

private lemma y_ident : EnYphi M n D = SHat M n D M.h0 + noiseAvg M D := by
  rw [EnYphi, SHat, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    noiseAvg, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ = ⟪M.ψ (D i).2.1, M.h0⟫_ℝ • M.ϕ (D i).1 + _
  rw [resid, ← add_smul, real_inner_comm M.h0, add_sub_cancel]

private lemma avg_influence (hn : 0 < n) (μ l : ℝ) (hr : (Rz M μ).IsPositive) :
    let b := M.h0 - hml M μ l
    let g := Rz M μ (S M b)
    let p := adjoint (SHat M n D - S M) g
    let q := (SHat M n D - S M) b + noiseAvg M D - (SzHat M n D - Sz M) g
    (n:ℝ)⁻¹ • ∑ i, U M μ l (D i) = TmlInv M μ l (p + Sstar M (Rz M μ q)) := by
  let b := M.h0 - hml M μ l
  let g := Rz M μ (S M b)
  let p := adjoint (SHat M n D - S M) g
  let q := (SHat M n D - S M) b + noiseAvg M D - (SzHat M n D - Sz M) g
  let L := Sstar M ∘L Rz M μ
  let X := fun i => Si M (D i) - S M
  let Z := fun i => Szi M (D i) - Sz M
  let a := fun i => resid M (D i) • M.ϕ (D i).1
  have he (i) : U M μ l (D i) = TmlInv M μ l (adjoint (X i) g + L (X i b + a i - Z i g)) := by
    have had : adjoint (Mi M μ (D i)) b = adjoint (X i) g := by
      apply ext_inner_right ℝ
      intro y
      rw [adjoint_inner_left, adjoint_inner_left]
      change ⟪b, adjoint (S M) (Rz M μ (X i y))⟫_ℝ = _
      rw [adjoint_inner_right]
      exact (hr.isSymmetric _ _).symm
    have hni : Ni M μ (D i) b = -L (Z i g) := by
      change L ((Sz M - Szi M (D i)) g) = _
      rw [← neg_sub, ContinuousLinearMap.neg_apply, map_neg]
    change TmlInv M μ l ((L (X i b) + adjoint (Mi M μ (D i)) b) + Ni M μ (D i) b) +
      TmlInv M μ l (L (a i)) = _
    rw [had, hni, ← map_add, map_sub L, map_add L]
    congr 1
    abel
  have hp : p = (n:ℝ)⁻¹ • ∑ i, adjoint (X i) g := by
    apply ext_inner_right ℝ
    intro y
    unfold p SHat
    rw [adjoint_inner_left, center_sum hn, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, real_inner_smul_right, inner_sum,
      real_inner_smul_left, sum_inner]
    simp only [adjoint_inner_left, X]
  have hq : q = (n:ℝ)⁻¹ • ∑ i, (X i b + a i - Z i g) := by
    unfold q SHat SzHat noiseAvg X Z a
    rw [center_sum hn, center_sum hn (fun i => Szi M (D i)),
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_sub, smul_add]
  change _ = TmlInv M μ l (p + L q)
  simp_rw [he]
  rw [← map_sum, ← map_smul, Finset.sum_add_distrib, smul_add, ← map_sum, ← map_smul, hp, hq]

private lemma bias_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (ha : A.IsPositive) {l : ℝ} (hl : 0 < l) (x : E) :
    ‖x - Ring.inverse (A + l • 1) (A x)‖ ≤ ‖x‖ := by
  let y := Ring.inverse (A + l • 1) (A x)
  have he : A y + l • y = A x := inverse_apply (ridge_unit ha hl) _
  have he' : A (x-y) = l • y := by rw [map_sub, ← he, add_sub_cancel_left]
  have hn := ha.inner_nonneg_left (x-y)
  rw [he', real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq] at hn
  have h := nonneg_of_mul_nonneg_right hn hl
  change ‖x-y‖ ≤ ‖x‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, real_inner_comm]
  linarith only [h, sq_nonneg ‖y‖]

private lemma linearization {a b c : ℝ} (hs : Standing M a b c) (hn : 0 < n)
    {R : ℝ} (hR : 0 ≤ R) {μ l δ : ℝ} (hLink : ‖Rz M μ ∘L S M‖ ≤ R) (hμ : 0 < μ) (hl : μ ≤ l) (hl1 : l ≤ 1)
    (hS : ‖SHat M n D - S M‖ ≤ δ) (hZ : ‖SzHat M n D - Sz M‖ ≤ δ)
    (hε : ‖noiseAvg M D‖ ≤ δ) :
    ‖hHat M n D μ l - hml M μ l - (n:ℝ)⁻¹ • ∑ i, U M μ l (D i)‖ ≤
      3 * δ^2 * (1 + (1 + 2*R) * ‖M.h0‖) / (l * μ * Real.sqrt μ) := by
  let _ := hs.1
  have hmz : Measurable (fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1) := hs.2.2.1.comp measurable_fst
  have hz : (Sz M).IsPositive := cov_positive (outer_integrable (P := M.P)
    hmz.stronglyMeasurable hmz.stronglyMeasurable (fun o => hs.2.2.2.2.2.2.2.1 o.1)
    (fun o => hs.2.2.2.2.2.2.2.1 o.1))
  have hl' := hμ.trans_le hl
  have hr : (Rz M μ).IsPositive := ridge_positive hz hμ
  let A := S M
  let B := SHat M n D
  let Z := Sz M
  let W := SzHat M n D
  let y := hml M μ l
  let x := hHat M n D μ l
  let z := M.h0 - y
  let g := Rz M μ (A z)
  let k := RzHat M n D μ (EnYphi M n D - B x)
  let p := adjoint (B-A) g
  let q := (B-A) z + noiseAvg M D - (W-Z) g
  let u := (n:ℝ)⁻¹ • ∑ i, U M μ l (D i)
  let v := Rz M μ (q - A u)
  have hpop : l • y = adjoint A g := by
    have he := solve_system hz hμ hl' A 0 (A M.h0)
    simp only [zero_add, add_zero, ← map_sub A] at he
    exact he
  have hemp : l • x = adjoint B k := by
    have he := solve_system (sz_pos M D) hμ hl' B 0 (EnYphi M n D)
    simp only [zero_add, add_zero] at he
    exact he
  have hu : u = TmlInv M μ l (p + adjoint A (Rz M μ q)) := avg_influence M D hn μ l hr
  have h3 : l • u = adjoint A v + p := by
    unfold v
    rw [hu]
    exact solve_system hz hμ hl' A p q
  have h4 : Z v + μ • v = q - A u := inverse_apply (ridge_unit hz hμ) _
  have h1 : l • (x-y) = adjoint B (k-g) + p := by
    unfold p
    rw [smul_sub, hemp, hpop, map_sub, map_sub, ContinuousLinearMap.sub_apply]
    abel
  have h2 : W (k-g) + μ • (k-g) = q - B (x-y) := by
    have hk : W k + μ • k = EnYphi M n D - B x := inverse_apply (ridge_unit (sz_pos M D) hμ) _
    have hg : Z g + μ • g = A z := inverse_apply (ridge_unit hz hμ) _
    unfold q
    rw [map_sub, smul_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
      map_sub, show μ • k = EnYphi M n D - B x - W k from eq_sub_of_add_eq' hk,
      show μ • g = A z - Z g from eq_sub_of_add_eq' hg, y_ident, map_sub B x y]
    unfold B
    abel
  have he := remainder hz (sz_pos M D) hμ hl hl1 A B _ _ _ _ _ _ hS hZ h1 h2 h3 h4
  let t := Real.sqrt μ
  have ht : 0 < t := Real.sqrt_pos_of_pos hμ
  have hd : 0 ≤ δ := (norm_nonneg _).trans hε
  have hb : ‖z‖ ≤ ‖M.h0‖ := bias_bound (hr.adjoint_conj A) hl' M.h0
  have hg : ‖g‖ ≤ R * ‖z‖ := op_est hLink z
  have hp : ‖p‖ ≤ δ * ‖g‖ := op_est ((adjoint.norm_map _).trans_le hS) _
  have hq : ‖q‖ ≤ δ * ‖z‖ + δ + δ * ‖g‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (op_est hZ _))
    exact (norm_add_le _ _).trans (add_le_add (op_est hS _) hε)
  have hsum : ‖p‖ + ‖q‖ ≤ δ * (1 + (1 + 2*R) * ‖M.h0‖) := by
    have hu : ‖z‖ + 1 + 2 * ‖g‖ ≤ 1 + (1 + 2 * R) * ‖M.h0‖ := by
      linarith only [hb, hg, mul_le_mul_of_nonneg_left hb hR]
    linarith only [hp,hq,mul_le_mul_of_nonneg_left hu hd]
  change ‖x-y-u‖ ≤ 3 * δ^2 * (1 + (1 + 2*R)*‖M.h0‖) / (l*μ*t)
  rw [le_div_iff₀ (by positivity)]
  have hh := (le_div_iff₀ hμ).mp he
  change l * t * ‖x-y-u‖ * μ ≤ 3 * δ * (‖p‖ + ‖q‖) at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hsum hd]

end Empirical

private noncomputable def boundK (a b c : ℝ) := 1 + |a*b| + b^2 + |c*b|

private lemma cross_prob {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    {M : KIVModel 𝒵 𝒳 Hx Hz} {a b c : ℝ} (hs : Standing M a b c) {n : ℕ} (hn : 0 < n)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    (sampleLaw M n).real {D | tol (boundK a b c) n η < ‖SHat M n D - S M‖} ≤ η := by
  obtain ⟨hp,hx,hz,_,_,_,bx,bz,_⟩ := hs
  unfold sampleLaw SHat Si S
  exact outer_concentration (P := M.P) hn (by unfold boundK; positivity : 0 < boundK a b c)
    hη hη1 (f := fun o => M.ψ o.2.1) (g := fun o => M.ϕ o.1)
    (hx.comp measurable_snd.fst) (hz.comp measurable_fst) (fun o => bx o.2.1) (fun o => bz o.1)
    (by unfold boundK; linarith only [le_abs_self (a*b), sq_nonneg b, abs_nonneg (c*b)])

private lemma instrument_prob {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    {M : KIVModel 𝒵 𝒳 Hx Hz} {a b c : ℝ} (hs : Standing M a b c) {n : ℕ} (hn : 0 < n)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    (sampleLaw M n).real {D | tol (boundK a b c) n η < ‖SzHat M n D - Sz M‖} ≤ η := by
  obtain ⟨hp,_,hz,_,_,_,_,bz,_⟩ := hs
  unfold sampleLaw SzHat Szi Sz
  exact outer_concentration (P := M.P) hn (by unfold boundK; positivity : 0 < boundK a b c)
    hη hη1 (f := fun o => M.ϕ o.1) (g := fun o => M.ϕ o.1)
    (hz.comp measurable_fst) (hz.comp measurable_fst) (fun o => bz o.1) (fun o => bz o.1)
    (by unfold boundK; linarith only [abs_nonneg (a*b), abs_nonneg (c*b)])

private lemma noise_prob {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    {M : KIVModel 𝒵 𝒳 Hx Hz} {a b c : ℝ} (hs : Standing M a b c) {n : ℕ} (hn : 0 < n)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    (sampleLaw M n).real {D | tol (boundK a b c) n η < ‖noiseAvg M D‖} ≤ η := by
  have he := residual_mean hs
  obtain ⟨hp,hx,hz,_,_,hc,_,bz,_,_,hr,_⟩ := hs
  have mx : Measurable (fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1) := hx.comp measurable_snd.fst
  have mz : Measurable (fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1) := hz.comp measurable_fst
  have hm : Measurable (resid M) := measurable_snd.snd.sub (measurable_const.inner mx)
  have hb : ∀ᵐ o ∂M.P, ‖resid M o • M.ϕ o.1‖ ≤ boundK a b c := by
    filter_upwards [hr] with o ho
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul ho (bz o.1) (norm_nonneg _) hc.le).trans ?_
    unfold boundK
    linarith only [le_abs_self (c*b), abs_nonneg (a*b), sq_nonneg b]
  have h := mean_concentration (P := M.P) hn (by unfold boundK; positivity : 0 < boundK a b c)
    hη hη1 (f := fun o => resid M o • M.ϕ o.1) (hm.smul mz) hb
  simp only [he, sub_zero] at h
  exact h

private lemma high_prob {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    {M : KIVModel 𝒵 𝒳 Hx Hz} {a b c : ℝ} (hs : Standing M a b c) {n : ℕ} (hn : 0 < n)
    {R : ℝ} (hR : 0 ≤ R) {μ l η : ℝ} (hLink : ‖Rz M μ ∘L S M‖ ≤ R) (hμ : 0 < μ) (hl : μ ≤ l) (hl1 : l ≤ 1) (hη : 0 < η) (hη1 : η < 1) :
    (sampleLaw M n).real {D |
      3 * (tol (boundK a b c) n η)^2 * (1 + (1 + 2*R)*‖M.h0‖) / (l*μ*Real.sqrt μ) <
      ‖hHat M n D μ l - hml M μ l - (n:ℝ)⁻¹ • ∑ i, U M μ l (D i)‖} ≤ 3 * η := by
  let _ := hs.1
  let _ : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  let δ := tol (boundK a b c) n η
  let A := {D | δ < ‖SHat M n D - S M‖}
  let B := {D | δ < ‖SzHat M n D - Sz M‖}
  let C := {D : Fin n → 𝒵 × 𝒳 × ℝ | δ < ‖noiseAvg M D‖}
  have hA : (sampleLaw M n).real A ≤ η := cross_prob hs hn hη hη1
  have hB : (sampleLaw M n).real B ≤ η := instrument_prob hs hn hη hη1
  have hC : (sampleLaw M n).real C ≤ η := noise_prob hs hn hη hη1
  refine le_trans (measureReal_mono (s₂ := A ∪ B ∪ C) ?_) ?_
  · intro D hD
    by_contra hbad
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at hbad
    exact (not_lt_of_ge (linearization M D hs hn hR hLink hμ hl hl1 (δ := δ) (le_of_not_gt hbad.1.1)
      (le_of_not_gt hbad.1.2) (le_of_not_gt hbad.2))) hD
  · have hab := (measureReal_union_le (μ := sampleLaw M n) A B).trans (add_le_add hA hB)
    exact (measureReal_union_le (μ := sampleLaw M n) (A ∪ B) C).trans
      ((add_le_add hab hC).trans_eq (by ring))

private lemma bounded_link {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {a b c : ℝ} (hs : Standing M a b c)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ) (μ : ℕ → ℝ) (hμ : ∀ n, 0 < μ n) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ‖Rz M (μ n) ∘L S M‖ ≤ R := by
  obtain ⟨hp,hx,hz,_,_,_,bx,bz,_⟩ := hs
  let X := fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1
  let Z := fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1
  have mx : Measurable X := hx.comp measurable_snd.fst
  have mz : Measurable Z := hz.comp measurable_fst
  have hiZ := outer_integrable (P := M.P) mz.stronglyMeasurable mz.stronglyMeasurable
    (fun o => bz o.1) (fun o => bz o.1)
  have hiS := outer_integrable (P := M.P) mx.stronglyMeasurable mz.stronglyMeasurable
    (fun o => bx o.2.1) (fun o => bz o.1)
  have hzpos : (Sz M).IsPositive := cov_positive hiZ
  suffices ∃ R, ∀ n, ‖Rz M (μ n) ∘L S M‖ ≤ R by
    obtain ⟨R,hR⟩ := this
    exact ⟨R, (norm_nonneg _).trans (hR 0), hR⟩
  apply banach_steinhaus
  intro y
  obtain ⟨u, hu⟩ := hWS y
  have hid : S M y = Sz M u := by
    apply ext_inner_left ℝ
    intro g
    let Y := fun o => ⟪y, X o⟫_ℝ
    let F := fun o => ⟪g, Z o⟫_ℝ
    have hm : Measurable Y := measurable_const.inner mx
    have hi : Integrable Y M.P := by
      refine Integrable.of_bound hm.aestronglyMeasurable (‖y‖*a) ?_
      filter_upwards with o
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bx _) (norm_nonneg _))
    have hh : Integrable (F * Y) M.P := by
      refine hi.bdd_mul (measurable_const.inner mz).aestronglyMeasurable (c := ‖g‖ * b) ?_
      filter_upwards with o
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bz _) (norm_nonneg _))
    have hmz : @Measurable _ _ zSigma _ Z := hz.comp (Measurable.of_comap_le le_rfl)
    have hd : zSigma ≤ (inferInstance : MeasurableSpace (𝒵 × 𝒳 × ℝ)) := measurable_fst.comap_le
    have hce := condExp_mul_of_stronglyMeasurable_left
      (m := zSigma) (f := F) (measurable_const.inner hmz).stronglyMeasurable hh hi
    rw [S, Sz, outer_integral hiS, outer_integral hiZ]
    refine Eq.trans (b := ∫ o, (F * Y) o ∂M.P) ?_ ?_
    · apply integral_congr_ae
      filter_upwards with o
      exact mul_comm _ _
    · rw [← integral_condExp (f := F * Y) hd]
      apply integral_congr_ae
      filter_upwards [hce, hu] with o he he'
      rw [he, Pi.mul_apply]
      change F o * condExp zSigma M.P (fun w => ⟪y, M.ψ w.2.1⟫_ℝ) o = ⟪u, Z o⟫_ℝ * F o
      rw [he']
      exact mul_comm _ _
  refine ⟨‖u‖, fun n => ?_⟩
  let v := Rz M (μ n) (S M y)
  change ‖v‖ ≤ ‖u‖
  have he : Sz M v + μ n • v = S M y := inverse_apply (ridge_unit hzpos (hμ n)) _
  have hh : Sz M (u-v) = μ n • v := by rw [map_sub, ← hid, ← he, add_sub_cancel_left]
  have h := hzpos.inner_nonneg_left (u-v)
  rw [hh, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  have hle := nonneg_of_mul_nonneg_right h (hμ n)
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact norm_nonneg _
  apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr hv)).mp
  linarith only [hle, real_inner_le_norm v u]

private lemma rate_scale {μ l ρ cm m N K ε : ℝ} (hμ : 0 < μ) (hl : 0 < l) (hn : 0 < N)
    (hc : 0 < cm) (hk : 0 < K) (hm : cm * l^(-ρ) ≤ m)
    (hr : μ^(-3 : ℝ) * l^(-2 + ρ) ≤ K * N ^ (1 - ε)) :
    1 / (Real.sqrt N * l * μ * Real.sqrt μ) ≤
      Real.sqrt (K / cm) * N ^ (-ε / 2) * Real.sqrt m := by
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hm
  rw [Real.rpow_neg hμ.le, show (3 : ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast,
    Real.rpow_add hl, Real.rpow_neg hl.le, Real.rpow_two, sub_eq_add_neg, Real.rpow_add hn,
    Real.rpow_one] at hr
  have hle : l ^ ρ ≤ K * (N * N ^ (-ε)) * (μ^3 * l^2) := by
    field_simp at hr
    linarith only [hr]
  have hcm := hm.trans (mul_le_mul_of_nonneg_left hle hm'.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, one_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hn.le,
    Real.sq_sqrt hμ.le, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hm'.le]
  have he : (N ^ (-ε/2))^2 = N ^ (-ε) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn.le, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he]
  field_simp
  linarith only [hcm]

private lemma log_bound {N ε : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) :
    lfun (1 / (6*N)) ^ 2 * N ^ (-ε / 2) ≤
      ((12:ℝ) ^ (ε/8) / (ε/8))^2 * N ^ (-(ε/4)) := by
  have hn : 0 < N := by linarith
  have hlog : lfun (1 / (6*N)) = Real.log (12*N) := by
    unfold lfun
    congr 1
    field_simp
    <;> ring
  have hle := Real.log_le_rpow_div (by positivity : 0 ≤ 12*N) (by positivity : 0 < ε/8)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 12) hn.le] at hle
  rw [hlog]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hle 2)
    (by positivity : 0 ≤ N ^ (-ε / 2))).trans_eq ?_
  have he : (N ^ (ε/8))^2 * N ^ (-ε/2) = N ^ (-(ε/4)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    congr 1
    ring
  rw [← he]
  ring

private lemma bound_scaled {n : ℕ} (hn : 1 ≤ (n:ℝ)) {K R H μ l ρ cm m A ε : ℝ}
    (hK : 0 < K) (hR : 0 ≤ R) (hH : 0 ≤ H) (hμ : 0 < μ) (hl : 0 < l)
    (hc : 0 < cm) (hA : 0 < A) (hε : 0 < ε) (hm : cm * l^(-ρ) ≤ m)
    (hr : μ^(-3 : ℝ) * l^(-2 + ρ) ≤ A * (n:ℝ) ^ (1 - ε)) :
    Real.sqrt n * (3 * (tol K n (1/(6*(n:ℝ))))^2 * (1 + (1 + 2*R)*H) / (l*μ*Real.sqrt μ)) ≤
      (1200*K^2*(1 + (1 + 2*R)*H) * Real.sqrt (A/cm) * ((12:ℝ) ^ (ε/8) / (ε/8))^2) *
        (n:ℝ)^(-(ε/4)) * Real.sqrt m := by
  have hn' : 0 < (n:ℝ) := by linarith
  let F := 1200*K^2*(1 + (1 + 2*R)*H)
  let L := lfun (1/(6*(n:ℝ)))
  have hf : 0 < F := by unfold F; positivity
  calc
    _ = F * L^2 * (1 / (Real.sqrt n * l * μ * Real.sqrt μ)) := by
      change Real.sqrt n * (3 * (20*K*L / Real.sqrt n)^2 * (1 + (1 + 2*R)*H) /
        (l*μ*Real.sqrt μ)) = _
      unfold F
      field_simp
      <;> ring
    _ ≤ F * L^2 * (Real.sqrt (A/cm) * (n:ℝ)^(-ε/2) * Real.sqrt m) :=
      mul_le_mul_of_nonneg_left (rate_scale hμ hl hn' hc hA hm hr) (by positivity)
    _ = (L^2 * (n:ℝ)^(-ε/2)) * (F * Real.sqrt (A/cm) * Real.sqrt m) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (log_bound hn hε)
        (by positivity : 0 ≤ F * Real.sqrt (A/cm) * Real.sqrt m)).trans_eq ?_
      unfold F
      ring

open Filter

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
      (sampleLaw M n {D | K * (n : ℝ) ^ (-a) * Real.sqrt (mtilde M (μ n) (lam n)) <
          ‖Real.sqrt n • (hHat M n D (μ n) (lam n) - hml M (μ n) (lam n)) -
            (Real.sqrt n)⁻¹ • ∑ i, U M (μ n) (lam n) (D i)‖}).toReal ≤ 1 / (2 * (n : ℝ)) := by
  let _ := hM.1
  obtain ⟨cm, hm⟩ := hA3
  obtain ⟨c1,c2,hd⟩ := hD1
  obtain ⟨ε,hε,A,hA,ht⟩ := hTable2
  obtain ⟨R,hR,hr⟩ := bounded_link M hM hWS μ (fun n => (hd n).1)
  let K := boundK κx κz σbar
  have hk : 0 < K := by unfold K boundK; positivity
  have hc := (hm 0).1
  refine ⟨ε/4, 1200*K^2*(1 + (1 + 2*R)*‖M.h0‖) * Real.sqrt (A/cm) *
    ((12:ℝ) ^ (ε/8) / (ε/8))^2, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let _ : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hμ := (hd n).1
  have hl := (hd n).2.2.1
  have hl1 := (hd n).2.2.2.1.le
  have hμl : μ n ≤ lam n := by
    rw [hregime]
    simpa using Real.rpow_le_rpow_of_exponent_ge hμ (hd n).2.1.le hι1
  have hη : 1 / (6*(n:ℝ)) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hp := high_prob hM hn hR (hr n) hμ hμl hl1 (by positivity) hη
  have hrate := bound_scaled hn' hk hR (norm_nonneg M.h0) hμ hl hc hA hε (hm n).2
    (ht n hn).2.2.2.2.2.2.1
  refine le_trans (measureReal_mono (μ := sampleLaw M n) ?_) (hp.trans_eq (by ring))
  intro D hD
  apply (mul_lt_mul_iff_of_pos_left (Real.sqrt_pos_of_pos hn0)).mp
  refine lt_of_le_of_lt hrate (lt_of_lt_of_eq hD ?_)
  conv_rhs =>
    rw [← Real.norm_of_nonneg (Real.sqrt_nonneg (n:ℝ)), ← norm_smul, smul_sub, smul_smul]
  have hsq : Real.sqrt n * (n:ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
    have hpos := Real.sqrt_pos_of_pos hn0
    field_simp
    exact Real.sq_sqrt hn0.le
  rw [hsq]
