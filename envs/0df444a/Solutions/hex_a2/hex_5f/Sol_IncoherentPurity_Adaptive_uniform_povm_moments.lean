-- Prove2me | solution 1 for IncoherentPurity.Adaptive.uniform_povm_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:40:43.48515+00:00
-- url     : https://prove2.me/submissions/af6cfbe6-3bfc-4017-988b-e7f1380b705a

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

variable {d : ℕ}

def aux_upm_col (hd : 0 < d) (U : Unitary d) : Fin d → ℂ := fun i => U.val i ⟨0, hd⟩

lemma aux_upm_col_cont (hd : 0 < d) : Continuous (aux_upm_col hd) :=
  continuous_pi fun i => continuous_subtype_val.matrix_elem i _

lemma aux_upm_pureHaar (hd : 0 < d) (H : HaarBasis d) :
    pureHaar H = H.law.map (aux_upm_col hd) := by
  simp [pureHaar, hd]; rfl

lemma aux_upm_prob (hd : 0 < d) (H : HaarBasis d) : IsProbabilityMeasure (pureHaar H) := by
  have := H.probability
  rw [aux_upm_pureHaar hd H]
  exact Measure.isProbabilityMeasure_map (aux_upm_col_cont hd).measurable.aemeasurable

lemma aux_upm_integrable (hd : 0 < d) (H : HaarBasis d) {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (F : (Fin d → ℂ) → E) (hF : Continuous F) : Integrable F (pureHaar H) := by
  have := H.probability
  rw [aux_upm_pureHaar hd H,
    integrable_map_measure hF.aestronglyMeasurable (aux_upm_col_cont hd).measurable.aemeasurable]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℂ) 1).exists_bound_of_continuousOn
    hF.continuousOn
  refine Integrable.of_bound ((hF.comp (aux_upm_col_cont hd)).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun U => ?_)
  apply hC
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => entry_norm_bound_of_unitary U.2 _ _

/-- Haar moments in matching form (from the platform theorem `haar_moments`). -/
lemma aux_upm_mom (hd : 0 < d) (H : HaarBasis d) {r : ℕ} (X Y : Fin r → Fin d) :
    ∫ v, ∏ k, (v (X k) * star (v (Y k))) ∂pureHaar H =
      (∑ π : Equiv.Perm (Fin r), if X ∘ π = Y then (1 : ℂ) else 0) /
        ∏ j : Fin r, ((d : ℂ) + j) := by
  classical
  have h := congrFun (congrFun (haar_moments hd H r).2 X) Y
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul] at h
  have e : ∫ v, ∏ k, (v (X k) * star (v (Y k))) ∂pureHaar H =
      ∫ v, tensorPower (outer v) r X Y ∂pureHaar H := rfl
  rw [e, h]
  have hs : ∀ π : Equiv.Perm (Fin r), permutationOp d r π X Y = if X ∘ π = Y then 1 else 0 := by
    intro π
    unfold permutationOp
    have hiff : X = Y ∘ π.symm ↔ X ∘ π = Y := by
      constructor
      · rintro rfl; funext k; simp
      · rintro rfl; funext k; simp
    by_cases h1 : X ∘ π = Y
    · rw [if_pos (hiff.mpr h1), if_pos h1]
    · rw [if_neg (fun h' => h1 (hiff.mp h')), if_neg h1]
  simp only [hs]
  push_cast
  ring

lemma aux_upm_mom1 (hd : 0 < d) (H : HaarBasis d) (x y : Fin d) :
    ∫ v, v x * star (v y) ∂pureHaar H = (if x = y then (1 : ℂ) else 0) / d := by
  have := aux_upm_mom hd H (r := 1) ![x] ![y]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at this
  rw [this, Fintype.sum_unique]
  congr 1
  · simp [funext_iff]
  · simp

lemma aux_upm_mom2 (hd : 0 < d) (H : HaarBasis d) (x0 x1 y0 y1 : Fin d) :
    ∫ v, v x0 * star (v y0) * (v x1 * star (v y1)) ∂pureHaar H =
      ((if x0 = y0 ∧ x1 = y1 then (1 : ℂ) else 0) + (if x1 = y0 ∧ x0 = y1 then (1 : ℂ) else 0)) /
        ((d : ℂ) * (d + 1)) := by
  have := aux_upm_mom hd H (r := 2) ![x0, x1] ![y0, y1]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]
  congr 1
  · simp [funext_iff, Fin.forall_fin_succ]
  · simp

lemma aux_upm_mom3 (hd : 0 < d) (H : HaarBasis d) (x0 x1 x2 y0 y1 y2 : Fin d) :
    ∫ v, v x0 * star (v y0) * (v x1 * star (v y1)) * (v x2 * star (v y2)) ∂pureHaar H =
      ((if x0 = y0 ∧ x1 = y1 ∧ x2 = y2 then (1 : ℂ) else 0) +
       (if x1 = y0 ∧ x0 = y1 ∧ x2 = y2 then (1 : ℂ) else 0) +
       (if x2 = y0 ∧ x1 = y1 ∧ x0 = y2 then (1 : ℂ) else 0) +
       (if x0 = y0 ∧ x2 = y1 ∧ x1 = y2 then (1 : ℂ) else 0) +
       (if x1 = y0 ∧ x2 = y1 ∧ x0 = y2 then (1 : ℂ) else 0) +
       (if x2 = y0 ∧ x0 = y1 ∧ x1 = y2 then (1 : ℂ) else 0)) /
        ((d : ℂ) * (d + 1) * (d + 2)) := by
  have := aux_upm_mom hd H (r := 3) ![x0, x1, x2] ![y0, y1, y2]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
  rw [this]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  congr 1
  · simp [funext_iff, Fin.forall_fin_succ, Equiv.swap_apply_of_ne_of_ne]; ring
  · simp

lemma aux_upm_t (ρ : Op d) (v : Fin d → ℂ) :
    (ρ * outer v).trace = ∑ a, ∑ b, ρ a b * (v b * star (v a)) := by
  simp [Matrix.trace, Matrix.mul_apply, outer]

lemma aux_upm_t_cont (ρ : Op d) : Continuous (fun v : Fin d → ℂ => (ρ * outer v).trace) := by
  have : (fun v : Fin d → ℂ => (ρ * outer v).trace) =
      fun v => ∑ a, ∑ b, ρ a b * (v b * star (v a)) := funext (aux_upm_t ρ)
  rw [this]; fun_prop

lemma aux_upm_t_nonneg (ρ : State d) (v : Fin d → ℂ) : 0 ≤ (ρ.val * outer v).trace := by
  have h := ρ.2.1.dotProduct_mulVec_nonneg v
  have e : star v ⬝ᵥ (ρ.val *ᵥ v) = (ρ.val * outer v).trace := by
    rw [aux_upm_t]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [← e]; exact h

lemma aux_upm_t_real (ρ : State d) (v : Fin d → ℂ) :
    (((ρ.val * outer v).trace.re : ℝ) : ℂ) = (ρ.val * outer v).trace := by
  have h := Complex.nonneg_iff.mp (aux_upm_t_nonneg ρ v)
  apply Complex.ext <;> simp [h.2]

lemma aux_upm_t_re_nonneg (ρ : State d) (v : Fin d → ℂ) : 0 ≤ (ρ.val * outer v).trace.re :=
  (Complex.nonneg_iff.mp (aux_upm_t_nonneg ρ v)).1

lemma aux_upm_g_meas (ρ : Op d) :
    Measurable (fun v : Fin d → ℂ => ENNReal.ofReal ((d : ℝ) * (ρ * outer v).trace.re)) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_const.mul (Complex.continuous_re.comp (aux_upm_t_cont ρ))).measurable)

lemma aux_upm_g_toReal (ρ : State d) (v : Fin d → ℂ) :
    (ENNReal.ofReal ((d : ℝ) * (ρ.val * outer v).trace.re)).toReal =
      (d : ℝ) * (ρ.val * outer v).trace.re :=
  ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (aux_upm_t_re_nonneg ρ v))

lemma aux_upm_int_unif (H : HaarBasis d) (ρ : State d) (f : (Fin d → ℂ) → ℂ) :
    ∫ v, f v ∂uniformLaw H ρ.val =
      ∫ v, ((d : ℂ) * (ρ.val * outer v).trace) * f v ∂pureHaar H := by
  unfold uniformLaw
  rw [integral_withDensity_eq_integral_toReal_smul (aux_upm_g_meas ρ.val)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext v
  rw [aux_upm_g_toReal, Complex.real_smul]
  push_cast
  rw [aux_upm_t_real]

lemma aux_upm_integ_unif (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (f : (Fin d → ℂ) → ℂ)
    (hf : Continuous f) : Integrable f (uniformLaw H ρ.val) := by
  unfold uniformLaw
  rw [integrable_withDensity_iff_integrable_smul' (aux_upm_g_meas ρ.val)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [aux_upm_g_toReal]
  exact aux_upm_integrable hd H _
    ((continuous_const.mul (Complex.continuous_re.comp (aux_upm_t_cont ρ.val))).smul hf)

lemma aux_upm_int_sum2 (hd : 0 < d) (H : HaarBasis d) (F : Fin d → Fin d → (Fin d → ℂ) → ℂ)
    (hF : ∀ a b, Continuous (F a b)) :
    ∫ v, ∑ a, ∑ b, F a b v ∂pureHaar H = ∑ a, ∑ b, ∫ v, F a b v ∂pureHaar H := by
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
    aux_upm_integrable hd H _ (hF a b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => aux_upm_integrable hd H _ (hF a b))]

lemma aux_upm_C1 (ρ : State d) (P : Prop) [Decidable P] :
    ∑ a, ∑ b, ρ.val a b * (if b = a ∧ P then (1 : ℂ) else 0) = if P then 1 else 0 := by
  have htr : ∑ a, ρ.val a a = 1 := ρ.2.2
  by_cases hP : P
  · simp only [hP, and_true, if_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ]; exact htr
  · simp [hP]

lemma aux_upm_C2 (ρ : State d) (x y : Fin d) (P : Prop) [Decidable P] :
    ∑ a, ∑ b, ρ.val a b * (if x = a ∧ b = y ∧ P then (1 : ℂ) else 0) =
      ρ.val x y * if P then 1 else 0 := by
  by_cases hP : P
  · simp [hP, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [hP]

lemma aux_upm_C3 (ρ : State d) (x y : Fin d) (P : Prop) [Decidable P] :
    ∑ a, ∑ b, ρ.val a b * (if x = a ∧ P ∧ b = y then (1 : ℂ) else 0) =
      ρ.val x y * if P then 1 else 0 := by
  by_cases hP : P
  · simp [hP, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [hP]

lemma aux_upm_C0 (ρ : State d) :
    ∑ a, ∑ b, ρ.val a b * (if b = a then (1 : ℂ) else 0) = 1 := by
  have htr : ∑ a, ρ.val a a = 1 := ρ.2.2
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]; exact htr

lemma aux_upm_C4 (ρ : State d) (x y : Fin d) :
    ∑ a, ∑ b, ρ.val a b * (if x = a ∧ b = y then (1 : ℂ) else 0) = ρ.val x y := by
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma aux_upm_ite_and (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : ℂ) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma aux_upm_lin2 (hd : 0 < d) (H : HaarBasis d) (α β : ℂ) (f g : (Fin d → ℂ) → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    ∫ v, (α * f v - β * g v) ∂pureHaar H = α * ∫ v, f v ∂pureHaar H - β * ∫ v, g v ∂pureHaar H := by
  rw [integral_sub ((aux_upm_integrable hd H _ hf).const_mul α)
    ((aux_upm_integrable hd H _ hg).const_mul β), integral_const_mul, integral_const_mul]

lemma aux_upm_lin4 (hd : 0 < d) (H : HaarBasis d) (α β γ δ : ℂ) (f g h k : (Fin d → ℂ) → ℂ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) :
    ∫ v, (α * f v - β * g v - γ * h v + δ * k v) ∂pureHaar H =
      α * ∫ v, f v ∂pureHaar H - β * ∫ v, g v ∂pureHaar H - γ * ∫ v, h v ∂pureHaar H +
        δ * ∫ v, k v ∂pureHaar H := by
  have i1 := (aux_upm_integrable hd H _ hf).const_mul α
  have i2 := (aux_upm_integrable hd H _ hg).const_mul β
  have i3 := (aux_upm_integrable hd H _ hh).const_mul γ
  have i4 := (aux_upm_integrable hd H _ hk).const_mul δ
  rw [integral_add (f := fun v => α * f v - β * g v - γ * h v) (g := fun v => δ * k v)
      (by exact (i1.sub i2).sub i3) i4,
    integral_sub (f := fun v => α * f v - β * g v) (g := fun v => γ * h v) (by exact i1.sub i2) i3,
    integral_sub i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

lemma aux_upm_unif_prob (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
    IsProbabilityMeasure (uniformLaw H ρ.val) := by
  constructor
  unfold uniformLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hc : Continuous (fun v : Fin d → ℂ => (d : ℝ) * (ρ.val * outer v).trace.re) :=
    continuous_const.mul (Complex.continuous_re.comp (aux_upm_t_cont ρ.val))
  rw [← ofReal_integral_eq_lintegral_ofReal (aux_upm_integrable hd H _ hc)
    (Filter.Eventually.of_forall fun v => mul_nonneg (Nat.cast_nonneg d) (aux_upm_t_re_nonneg ρ v))]
  have : ∫ v, (d : ℝ) * (ρ.val * outer v).trace.re ∂pureHaar H = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    simp_rw [aux_upm_t_real, aux_upm_t, Finset.mul_sum]
    rw [aux_upm_int_sum2 hd H _ (fun a b => by fun_prop)]
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hterm : ∀ a b, ∫ v, (d : ℂ) * (ρ.val a b * (v b * star (v a))) ∂pureHaar H =
        ρ.val a b * (if b = a then 1 else 0) := by
      intro a b
      rw [integral_const_mul, integral_const_mul, aux_upm_mom1 hd H]
      field_simp
    simp_rw [hterm]
    rw [aux_upm_C0]
  rw [this, ENNReal.ofReal_one]

lemma aux_upm_first (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (i j : Fin d) :
    ∫ v, shadow v i j ∂uniformLaw H ρ.val = ρ.val i j := by
  rw [aux_upm_int_unif]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hpt : ∀ v : Fin d → ℂ, ((d : ℂ) * (ρ.val * outer v).trace) * shadow v i j =
      ∑ a, ∑ b, (((d : ℂ) * ((d : ℂ) + 1) * ρ.val a b) * (v b * star (v a) * (v i * star (v j))) -
        ((d : ℂ) * ρ.val a b * (if i = j then 1 else 0)) * (v b * star (v a))) := by
    intro v
    rw [aux_upm_t]
    simp only [shadow, Matrix.sub_apply, Matrix.smul_apply, outer, Matrix.one_apply,
      Complex.real_smul]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hpt]
  rw [aux_upm_int_sum2 hd H _ (fun a b => by fun_prop)]
  have hl : ∀ a b, ∫ v, (((d : ℂ) * ((d : ℂ) + 1) * ρ.val a b) * (v b * star (v a) * (v i * star (v j))) -
        ((d : ℂ) * ρ.val a b * (if i = j then 1 else 0)) * (v b * star (v a))) ∂pureHaar H =
      (d : ℂ) * ((d : ℂ) + 1) * ρ.val a b *
      (((if b = a ∧ i = j then (1 : ℂ) else 0) + (if i = a ∧ b = j then (1 : ℂ) else 0)) /
        ((d : ℂ) * ((d : ℂ) + 1))) -
      (d : ℂ) * ρ.val a b * (if i = j then 1 else 0) * ((if b = a then (1 : ℂ) else 0) / d) := by
    intro a b
    rw [aux_upm_lin2 hd H _ _ (fun v : Fin d → ℂ => v b * star (v a) * (v i * star (v j)))
      (fun v : Fin d → ℂ => v b * star (v a)) (by fun_prop) (by fun_prop),
      aux_upm_mom2 hd H, aux_upm_mom1 hd H]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hl a b]
  have hterm : ∀ a b, (d : ℂ) * ((d : ℂ) + 1) * ρ.val a b *
      (((if b = a ∧ i = j then (1 : ℂ) else 0) + (if i = a ∧ b = j then (1 : ℂ) else 0)) /
        ((d : ℂ) * ((d : ℂ) + 1))) -
      (d : ℂ) * ρ.val a b * (if i = j then 1 else 0) * ((if b = a then (1 : ℂ) else 0) / d) =
      ρ.val a b * (if i = a ∧ b = j then 1 else 0) := by
    intro a b
    rw [aux_upm_ite_and (b = a) (i = j)]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b]
  exact aux_upm_C4 ρ i j

lemma aux_upm_second (hd : 0 < d) (H : HaarBasis d) (ρ : State d) (i0 i1 j0 j1 : Fin d) :
    ∫ v, shadow v i0 j0 * shadow v i1 j1 ∂uniformLaw H ρ.val =
      (1 / ((d : ℂ) + 2)) * (((d : ℂ) + 1) *
        ((if i0 = j1 then 1 else 0) * (if i1 = j0 then 1 else 0) +
          ρ.val i0 j1 * (if i1 = j0 then 1 else 0) + (if i0 = j1 then 1 else 0) * ρ.val i1 j0) -
        ((if i0 = j0 then 1 else 0) * (if i1 = j1 then 1 else 0) +
          ρ.val i0 j0 * (if i1 = j1 then 1 else 0) + (if i0 = j0 then 1 else 0) * ρ.val i1 j1)) := by
  rw [aux_upm_int_unif]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (show d + 2 ≠ 0 by omega)
  set e0 : ℂ := if i0 = j0 then 1 else 0 with he0
  set e1 : ℂ := if i1 = j1 then 1 else 0 with he1
  have hpt : ∀ v : Fin d → ℂ, ((d : ℂ) * (ρ.val * outer v).trace) * (shadow v i0 j0 * shadow v i1 j1) =
      ∑ a, ∑ b, (((d : ℂ) * ((d : ℂ) + 1) ^ 2 * ρ.val a b) *
          (v b * star (v a) * (v i0 * star (v j0)) * (v i1 * star (v j1))) -
        ((d : ℂ) * ((d : ℂ) + 1) * ρ.val a b * e1) * (v b * star (v a) * (v i0 * star (v j0))) -
        ((d : ℂ) * ((d : ℂ) + 1) * ρ.val a b * e0) * (v b * star (v a) * (v i1 * star (v j1))) +
        ((d : ℂ) * ρ.val a b * e0 * e1) * (v b * star (v a))) := by
    intro v
    rw [aux_upm_t]
    simp only [shadow, Matrix.sub_apply, Matrix.smul_apply, outer, Matrix.one_apply,
      Complex.real_smul]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [he0, he1]
    ring
  simp_rw [hpt]
  rw [aux_upm_int_sum2 hd H _ (fun a b => by fun_prop)]
  have hl : ∀ a b, ∫ v, (((d : ℂ) * ((d : ℂ) + 1) ^ 2 * ρ.val a b) *
          (v b * star (v a) * (v i0 * star (v j0)) * (v i1 * star (v j1))) -
        ((d : ℂ) * ((d : ℂ) + 1) * ρ.val a b * e1) * (v b * star (v a) * (v i0 * star (v j0))) -
        ((d : ℂ) * ((d : ℂ) + 1) * ρ.val a b * e0) * (v b * star (v a) * (v i1 * star (v j1))) +
        ((d : ℂ) * ρ.val a b * e0 * e1) * (v b * star (v a))) ∂pureHaar H =
      ((d : ℂ) + 1) / ((d : ℂ) + 2) * (ρ.val a b * (if b = a ∧ i0 = j0 ∧ i1 = j1 then 1 else 0)) +
      ((d : ℂ) + 1) / ((d : ℂ) + 2) * (ρ.val a b * (if i0 = a ∧ b = j0 ∧ i1 = j1 then 1 else 0)) +
      ((d : ℂ) + 1) / ((d : ℂ) + 2) * (ρ.val a b * (if i1 = a ∧ i0 = j0 ∧ b = j1 then 1 else 0)) +
      ((d : ℂ) + 1) / ((d : ℂ) + 2) * (ρ.val a b * (if b = a ∧ i1 = j0 ∧ i0 = j1 then 1 else 0)) +
      ((d : ℂ) + 1) / ((d : ℂ) + 2) * (ρ.val a b * (if i0 = a ∧ i1 = j0 ∧ b = j1 then 1 else 0)) +
      ((d : ℂ) + 1) / ((d : ℂ) + 2) * (ρ.val a b * (if i1 = a ∧ b = j0 ∧ i0 = j1 then 1 else 0)) -
      e1 * (ρ.val a b * (if b = a ∧ i0 = j0 then 1 else 0)) -
      e1 * (ρ.val a b * (if i0 = a ∧ b = j0 then 1 else 0)) -
      e0 * (ρ.val a b * (if b = a ∧ i1 = j1 then 1 else 0)) -
      e0 * (ρ.val a b * (if i1 = a ∧ b = j1 then 1 else 0)) +
      e0 * e1 * (ρ.val a b * (if b = a then 1 else 0)) := by
    intro a b
    rw [aux_upm_lin4 hd H _ _ _ _
      (fun v : Fin d → ℂ => v b * star (v a) * (v i0 * star (v j0)) * (v i1 * star (v j1)))
      (fun v : Fin d → ℂ => v b * star (v a) * (v i0 * star (v j0)))
      (fun v : Fin d → ℂ => v b * star (v a) * (v i1 * star (v j1)))
      (fun v : Fin d → ℂ => v b * star (v a)) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop),
      aux_upm_mom3 hd H, aux_upm_mom2 hd H, aux_upm_mom2 hd H, aux_upm_mom1 hd H]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hl a b]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [aux_upm_C1 ρ (i0 = j0 ∧ i1 = j1), aux_upm_C2 ρ i0 j0 (i1 = j1), aux_upm_C3 ρ i1 j1 (i0 = j0),
    aux_upm_C1 ρ (i1 = j0 ∧ i0 = j1), aux_upm_C3 ρ i0 j1 (i1 = j0), aux_upm_C2 ρ i1 j0 (i0 = j1),
    aux_upm_C1 ρ (i0 = j0), aux_upm_C4 ρ i0 j0, aux_upm_C1 ρ (i1 = j1), aux_upm_C4 ρ i1 j1,
    aux_upm_C0, aux_upm_ite_and (i0 = j0) (i1 = j1), aux_upm_ite_and (i1 = j0) (i0 = j1)]
  rw [← he0, ← he1]
  field_simp
  ring

lemma aux_upm_pOp {r : ℕ} (π : Equiv.Perm (Fin r)) (I J : Fin r → Fin d)
    [Decidable (I = J ∘ π.symm)] :
    permutationOp d r π I J = if I = J ∘ π.symm then 1 else 0 := by
  unfold permutationOp; congr

lemma aux_upm_rhs (ρ : Op d) (I J : Fin 2 → Fin d) :
    ((1 / ((d : ℝ)+2)) • ((tensorPower (1 : Op d) 2 + tensorPair ρ 1 + tensorPair 1 ρ) *
       (((d : ℝ)+1) • permutationOp d 2 (Equiv.swap 0 1) - 1))) I J =
      (1 / ((d : ℂ) + 2)) * (((d : ℂ) + 1) *
        ((if I 0 = J 1 then 1 else 0) * (if I 1 = J 0 then 1 else 0) +
          ρ (I 0) (J 1) * (if I 1 = J 0 then 1 else 0) +
          (if I 0 = J 1 then 1 else 0) * ρ (I 1) (J 0)) -
        ((if I 0 = J 0 then 1 else 0) * (if I 1 = J 1 then 1 else 0) +
          ρ (I 0) (J 0) * (if I 1 = J 1 then 1 else 0) +
          (if I 0 = J 0 then 1 else 0) * ρ (I 1) (J 1))) := by
  classical
  rw [Matrix.smul_apply, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.mul_apply]
  simp only [aux_upm_pOp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [tensorPower, tensorPair, Fin.prod_univ_two, Matrix.add_apply, Matrix.of_apply,
    Matrix.one_apply, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Complex.real_smul]
  push_cast
  split_ifs <;> ring

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (ρ : State d) :
  IsProbabilityMeasure (uniformLaw H ρ.val) ∧
  (∀ i j, Integrable (fun v => shadow v i j) (uniformLaw H ρ.val)) ∧
  (∀ i j, Integrable (fun v => tensorPower (shadow v) 2 i j) (uniformLaw H ρ.val)) ∧
  (Matrix.of fun i j => ∫ v, shadow v i j ∂uniformLaw H ρ.val) = ρ.val ∧
  (Matrix.of fun i j => ∫ v, tensorPower (shadow v) 2 i j ∂uniformLaw H ρ.val) =
    (1 / ((d : ℝ)+2)) •
      ((tensorPower (1 : Op d) 2 + tensorPair ρ.val 1 + tensorPair 1 ρ.val) *
       (((d : ℝ)+1) • permutationOp d 2 (Equiv.swap 0 1) - 1)) := by
  have hsh : ∀ (v : Fin d → ℂ) (i j : Fin d),
      shadow v i j = ((d : ℂ) + 1) * (v i * star (v j)) - (1 : Op d) i j := by
    intro v i j
    simp [shadow, outer, Complex.real_smul]
  have hshc : ∀ i j : Fin d, Continuous (fun v : Fin d → ℂ => shadow v i j) := by
    intro i j
    simp_rw [hsh]; fun_prop
  have htp : ∀ (v : Fin d → ℂ) (I J : Fin 2 → Fin d),
      tensorPower (shadow v) 2 I J = shadow v (I 0) (J 0) * shadow v (I 1) (J 1) := by
    intro v I J; simp [tensorPower, Fin.prod_univ_two]
  refine ⟨aux_upm_unif_prob hd H ρ, fun i j => aux_upm_integ_unif hd H ρ _ (hshc i j),
    fun I J => ?_, ?_, ?_⟩
  · simp_rw [htp]
    exact aux_upm_integ_unif hd H ρ _ ((hshc _ _).mul (hshc _ _))
  · ext i j; rw [Matrix.of_apply, aux_upm_first hd H ρ]
  · ext I J
    rw [Matrix.of_apply, aux_upm_rhs]
    simp_rw [htp]
    rw [aux_upm_second hd H ρ]
