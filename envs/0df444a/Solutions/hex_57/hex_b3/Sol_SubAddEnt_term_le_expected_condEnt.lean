-- Prove2me | solution 1 for SubAddEnt.term_le_expected_condEnt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:48.710435+00:00
-- url     : https://prove2.me/submissions/537452a6-260b-406f-b3e9-c14e274def3e

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_15.hex_c6.Thm_SubAddEnt_condExpFirstK_nonneg_ae
import Theorems.hex_37.hex_a4.Thm_SubAddEnt_condExpFirstK_integrable
import Theorems.hex_47.hex_65.Thm_SubAddEnt_f_mul_log_condExpFirstK_integrable
import Theorems.hex_f8.hex_e1.Thm_SubAddEnt_condExpFirstK_tower
import Theorems.hex_d3.hex_6b.Thm_SubAddEnt_f_mul_log_condExpExceptCoord_condExpFirstK_integrable
import Theorems.hex_7e.hex_16.Thm_SubAddEnt_condExpExceptCoord_mul_log_condExpFirstK_integrable
import Theorems.hex_ca.hex_80.Thm_SubAddEnt_condExpFirstK_pos_on_slice_ae
import Theorems.hex_c5.hex_89.Thm_LogSobolev_entropy_ge_integral_log
import Theorems.hex_28.hex_b5.Thm_LogSobolev_integralYLogT_of_pos_on_Y
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_84.hex_e6.Thm_P2M_SubAddEnt_condEntExceptCoord_integrable__59cb489b0a52
import Theorems.hex_a9.hex_81.Thm_SubAddEnt_ae_nonneg_slice_of_ae_nonneg
import Theorems.hex_8b.hex_25.Thm_SubAddEnt_condEntExceptCoord_nonneg_at
import Theorems.hex_62.hex_65.Thm_SubAddEnt_condExpExceptCoord_integrable
import Theorems.hex_a7.hex_81.Thm_SubAddEnt_condExpExceptCoord_mul_log_integrable
import Theorems.hex_c8.hex_42.Thm_SubAddEnt_integrable_update_slice
import Theorems.hex_04.hex_aa.Thm_SubAddEnt_integral_condEntExceptCoord_nonneg
import Theorems.hex_ac.hex_7f.Thm_condExpExceptCoord_expectation
import Theorems.hex_f3.hex_20.Thm_condExpExceptCoord_update
attribute [local simp] LogSobolev.logExtendedReal_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[μˢ] f)
    (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    ∫ x, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                log (condExpFirstK (μs := μs) i.castSucc f x)) ∂μˢ ≤
    ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ := by
  -- Derive integrability hypotheses from lemmas
  have hflogT_int : Integrable (fun x => f x * log (condExpFirstK (μs := μs) i.succ f x)) μˢ :=
    f_mul_log_condExpFirstK_integrable i.succ f hf_meas hf_nn hf_int hf_log_int
  have hflogET_int : Integrable (fun x => f x *
      log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) μˢ :=
    f_mul_log_condExpExceptCoord_condExpFirstK_integrable i f hf_meas hf_nn hf_int hf_log_int
  have hEflogET_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
      log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) μˢ :=
    condExpExceptCoord_mul_log_condExpFirstK_integrable i f hf_meas hf_nn hf_int hf_log_int
  have hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
      log (condExpExceptCoord (μs := μs) i f x)) μˢ :=
    condExpExceptCoord_mul_log_integrable i f hf_meas hf_nn hf_int hf_log_int
  have h_tower : (fun x => condExpFirstK (μs := μs) i.castSucc f x) =ᵐ[μˢ]
      (fun x => condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x) :=
    condExpFirstK_tower i f hf_meas hf_nn hf_int

  have h_rw : (fun x => f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                          log (condExpFirstK (μs := μs) i.castSucc f x))) =ᵐ[μˢ]
              (fun x => f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                     log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x))) := by
    filter_upwards [h_tower] with x hx
    rw [hx]

  rw [integral_congr_ae h_rw]

  have h_indep : ∀ x y : Fin n → Ω,
      condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x =
      condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) (Function.update x i (y i)) := by
    intro x y
    rw [condExpExceptCoord_update]

  -- Slice-by-slice application of entropy duality via Fubini
  have hnn_ae := ae_nonneg_slice_of_ae_nonneg i f hf_nn
  have hint_ae := integrable_update_slice i f hf_int
  have hlogint_ae := integrable_update_slice i (fun z => f z * log (f z)) hf_log_int

  set T := condExpFirstK (μs := μs) i.succ f with hT_def
  have hT_int : Integrable T μˢ := condExpFirstK_integrable i.succ f hf_int

  have hT_slice_int_ae := integrable_update_slice i T hT_int
  have h_condEnt_nonneg := integral_condEntExceptCoord_nonneg i f hf_nn hf_int hf_log_int

  have h_log_factor : ∀ᵐ x ∂μˢ, f x * log (condExpExceptCoord (μs := μs) i T x) =
      f x * log (condExpFirstK (μs := μs) i.castSucc f x) := by
    filter_upwards [h_tower] with x hx
    rw [← hx]

  have h_nonneg_ae : ∀ᵐ x ∂μˢ, 0 ≤ condEntExceptCoord (μs := μs) i f x := by
    filter_upwards [hnn_ae, hint_ae, hlogint_ae] with x hnn hint hlogint
    exact condEntExceptCoord_nonneg_at i f x hnn hint hlogint
  have h_log_const_factor : ∀ x, ∫ y, f (Function.update x i y) * log (condExpExceptCoord (μs := μs) i T x) ∂(μs i) =
      log (condExpExceptCoord (μs := μs) i T x) * condExpExceptCoord (μs := μs) i f x := by
    intro x
    have h_comm : ∀ y, f (Function.update x i y) * log (condExpExceptCoord (μs := μs) i T x) =
        log (condExpExceptCoord (μs := μs) i T x) * f (Function.update x i y) := by
      intro y; ring
    simp_rw [h_comm, integral_const_mul]
    rfl

  let Ef := condExpExceptCoord (μs := μs) i f
  let ET := condExpExceptCoord (μs := μs) i T
  let EflogT := condExpExceptCoord (μs := μs) i (fun x => f x * log (T x))
  let Eflogf := condExpExceptCoord (μs := μs) i (fun x => f x * log (f x))

  have hT_nn_ae : 0 ≤ᵐ[μˢ] T := condExpFirstK_nonneg_ae i.succ f hf_nn
  have hT_slice_nn_ae := ae_nonneg_slice_of_ae_nonneg i T hT_nn_ae
  have hflogT_slice_int_ae := integrable_update_slice i (fun z => f z * log (T z)) hflogT_int

  have h_slice_bound : ∀ᵐ x ∂μˢ,
      EflogT x - Ef x * log (ET x) ≤ Eflogf x - Ef x * log (Ef x) := by
    filter_upwards [hnn_ae, hint_ae, hlogint_ae, hT_slice_nn_ae, hT_slice_int_ae, hflogT_slice_int_ae, condExpFirstK_pos_on_slice_ae i f hf_meas hf_nn hf_int] with x hnn hint hlogint hT'_nn_ae hT'_int hYlogT'_int_x hT'_pos_on_Y_raw
    set Y := fun y => f (Function.update x i y) with hY_def
    set T' := fun y => T (Function.update x i y) with hT'_def
    have hEf_eq : Ef x = ∫ y, Y y ∂(μs i) := rfl
    have hET_eq : ET x = ∫ y, T' y ∂(μs i) := rfl
    have hEflogT_eq : EflogT x = ∫ y, Y y * log (T' y) ∂(μs i) := rfl
    have hEflogf_eq : Eflogf x = ∫ y, Y y * log (Y y) ∂(μs i) := rfl
    have hT'_nn : ∀ᵐ y ∂(μs i), 0 ≤ T' y := hT'_nn_ae
    by_cases hET_pos : 0 < ET x
    · -- Case: E[T'] > 0, apply entropy_ge_integral_log (Gibbs inequality)
      have hRHS_eq : Eflogf x - Ef x * log (Ef x) = condEntExceptCoord (μs := μs) i f x := rfl
      have hY_meas : Measurable Y := by
        apply hf_meas.comp
        apply measurable_pi_lambda
        intro j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne hj]; exact measurable_const
      have hT'_meas : Measurable T' := by
        have hT_meas : Measurable T := by
          simp only [T]
          let g : (Fin n → Ω) → (Fin n → Ω) → ℝ := fun w z =>
              f (fun j => if j.val < (Fin.succ i).val then w j else z j)
          have hg_sm : StronglyMeasurable (Function.uncurry g) := by
            apply StronglyMeasurable.comp_measurable hf_meas.stronglyMeasurable
            apply measurable_pi_lambda
            intro j
            by_cases hj : j.val < (Fin.succ i).val
            · simp only [hj, ↓reduceIte]; exact measurable_fst.eval
            · simp only [hj, ↓reduceIte]; exact measurable_snd.eval
          exact (hg_sm.integral_prod_right).measurable
        apply hT_meas.comp
        apply measurable_pi_lambda
        intro j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne hj]; exact measurable_const

      have h_ereal_bound := LogSobolev.entropy_ge_integral_log (μ := μs i)
        Y hY_meas hnn hint hlogint T' hT'_meas hT'_nn hT'_int hET_pos
      have hT'_pos_on_Y : ∀ᵐ y ∂(μs i), 0 < Y y → 0 < T' y := hT'_pos_on_Y_raw
      rw [LogSobolev.integralYLogT_of_pos_on_Y Y T' hT'_pos_on_Y] at h_ereal_bound
      have h_real_bound : ∫ y, Y y * (log (T' y) - log (∫ y', T' y' ∂μs i)) ∂μs i ≤
          LogSobolev.entropy (μs i) Y := EReal.coe_le_coe_iff.mp h_ereal_bound
      have hYlogT'_int : Integrable (fun y => Y y * log (T' y)) (μs i) := hYlogT'_int_x
      set c := log (∫ y', T' y' ∂μs i)
      calc EflogT x - Ef x * log (ET x)
          = ∫ y, Y y * log (T' y) ∂μs i - Ef x * log (ET x) := by rw [hEflogT_eq]
        _ = ∫ y, Y y * log (T' y) ∂μs i - (∫ y, Y y ∂μs i) * log (∫ y, T' y ∂μs i) := by
            rw [hEf_eq, hET_eq]
        _ = ∫ y, Y y * (log (T' y) - c) ∂μs i := by
            have h_const : (∫ y, Y y ∂μs i) * c = ∫ y, Y y * c ∂μs i :=
              (integral_mul_const_of_integrable hint).symm
            rw [h_const]
            symm
            rw [← integral_sub hYlogT'_int (hint.mul_const c)]
            apply integral_congr_ae; filter_upwards with y; ring
        _ ≤ LogSobolev.entropy (μs i) Y := h_real_bound
        _ = Eflogf x - Ef x * log (Ef x) := by
            unfold LogSobolev.entropy
            rw [hEflogf_eq, hEf_eq]

    · -- Case: E[T'] = 0 (since T' ≥ 0), so LHS = 0 ≤ RHS
      have hET_nonneg : 0 ≤ ET x := integral_nonneg_of_ae hT'_nn
      have hET_zero : ET x = 0 := le_antisymm (le_of_not_gt hET_pos) hET_nonneg
      have hT'_zero_ae : ∀ᵐ y ∂(μs i), T' y = 0 := by
        have hint_T' : Integrable T' (μs i) := hT'_int
        exact (integral_eq_zero_iff_of_nonneg_ae hT'_nn hint_T').mp hET_zero
      have hLHS_zero : EflogT x - Ef x * log (ET x) = 0 := by
        have hEflogT_zero : EflogT x = 0 := by
          rw [hEflogT_eq]
          have h_integrand_zero : ∀ᵐ y ∂(μs i), Y y * log (T' y) = 0 := by
            filter_upwards [hT'_zero_ae] with y hy
            simp only [hy, log_zero, mul_zero]
          rw [integral_congr_ae h_integrand_zero, integral_zero]
        simp only [hEflogT_zero, hET_zero, log_zero, mul_zero, sub_zero]
      rw [hLHS_zero]
      exact condEntExceptCoord_nonneg_at i f x hnn hint hlogint
  have hRHS_eq : ∫ x, condEntExceptCoord (μs := μs) i f x ∂μˢ =
      ∫ x, (Eflogf x - Ef x * log (Ef x)) ∂μˢ := by
    apply integral_congr_ae
    filter_upwards with x
    rfl

  have hLHS_eq : ∫ x, f x * (log (T x) - log (condExpExceptCoord (μs := μs) i T x)) ∂μˢ =
      ∫ x, (EflogT x - Ef x * log (ET x)) ∂μˢ := by
    have h1 : ∫ x, f x * (log (T x) - log (condExpExceptCoord (μs := μs) i T x)) ∂μˢ =
              ∫ x, f x * log (T x) ∂μˢ - ∫ x, f x * log (condExpExceptCoord (μs := μs) i T x) ∂μˢ := by
      have h_eq : ∀ x, f x * (log (T x) - log (condExpExceptCoord (μs := μs) i T x)) =
                  f x * log (T x) - f x * log (condExpExceptCoord (μs := μs) i T x) := by
        intro x; ring
      rw [integral_congr_ae (Eventually.of_forall h_eq)]
      exact integral_sub hflogT_int hflogET_int
    have h2 : ∫ x, f x * log (T x) ∂μˢ = ∫ x, EflogT x ∂μˢ := by
      symm
      exact condExpExceptCoord_expectation i (fun x => f x * log (T x)) hflogT_int
    have h3 : ∫ x, f x * log (condExpExceptCoord (μs := μs) i T x) ∂μˢ =
              ∫ x, Ef x * log (ET x) ∂μˢ := by
      have h_commute_l : ∀ x, f x * log (condExpExceptCoord (μs := μs) i T x) =
                              log (condExpExceptCoord (μs := μs) i T x) * f x := by intro x; ring
      have h_commute_r : ∀ x, Ef x * log (ET x) = log (ET x) * Ef x := by intro x; ring
      simp_rw [h_commute_l, h_commute_r]
      have h_cond_exp_factor : ∀ x, condExpExceptCoord (μs := μs) i (fun z => log (ET z) * f z) x =
          log (ET x) * Ef x := by
        intro x
        simp only [condExpExceptCoord, Ef, ET]
        have h_ET_const : ∀ y, condExpExceptCoord (μs := μs) i T (Function.update x i y) =
                               condExpExceptCoord (μs := μs) i T x := by
          intro y
          have := h_indep x (Function.update x i y)
          simp only [Function.update_self] at this
          exact this.symm
        have h_integrand_eq : ∀ y, log (condExpExceptCoord (μs := μs) i T (Function.update x i y)) *
                                   f (Function.update x i y) =
                                   log (condExpExceptCoord (μs := μs) i T x) * f (Function.update x i y) := by
          intro y
          rw [h_ET_const y]
        calc ∫ y, log (condExpExceptCoord i T (Function.update x i y)) * f (Function.update x i y) ∂μs i
            = ∫ y, log (condExpExceptCoord i T x) * f (Function.update x i y) ∂μs i := by
                apply integral_congr_ae; filter_upwards with y; exact h_integrand_eq y
          _ = log (condExpExceptCoord i T x) * ∫ y, f (Function.update x i y) ∂μs i :=
                integral_const_mul _ _
          _ = log (condExpExceptCoord i T x) * condExpExceptCoord i f x := rfl
      calc ∫ x, log (condExpExceptCoord (μs := μs) i T x) * f x ∂μˢ
          = ∫ x, condExpExceptCoord (μs := μs) i (fun z => log (ET z) * f z) x ∂μˢ := by
              symm
              apply condExpExceptCoord_expectation
              have h_comm : (fun x => log (ET x) * f x) = (fun x => f x * log (ET x)) := by
                ext x; ring
              rw [h_comm]
              exact hflogET_int
        _ = ∫ x, log (ET x) * Ef x ∂μˢ := by
              apply integral_congr_ae
              filter_upwards with x
              exact h_cond_exp_factor x
    rw [h1, h2, h3]
    symm
    apply integral_sub
    · exact condExpExceptCoord_integrable i (fun x => f x * log (T x)) hflogT_int
    · exact hEflogET_int

  rw [hRHS_eq, hLHS_eq]
  apply integral_mono_ae
  · apply Integrable.sub
    · exact condExpExceptCoord_integrable i (fun x => f x * log (T x)) hflogT_int
    · exact hEflogET_int
  · exact condEntExceptCoord_integrable' i f hf_log_int hEf_log_int
  · exact h_slice_bound
end SubAddEnt
