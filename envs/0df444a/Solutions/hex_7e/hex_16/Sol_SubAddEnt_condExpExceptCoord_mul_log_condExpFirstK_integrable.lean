-- Prove2me | solution 1 for SubAddEnt.condExpExceptCoord_mul_log_condExpFirstK_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:11.449342+00:00
-- url     : https://prove2.me/submissions/b402f75b-439c-498f-9d67-296c2ab193dd

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Theorems.hex_15.hex_d1.Thm_SubAddEnt_condExpFirstK_measurable
import Theorems.hex_47.hex_65.Thm_SubAddEnt_f_mul_log_condExpFirstK_integrable
import Theorems.hex_f8.hex_e1.Thm_SubAddEnt_condExpFirstK_tower
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_62.hex_65.Thm_SubAddEnt_condExpExceptCoord_integrable
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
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
    (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[μˢ] f) (hf_int : Integrable f μˢ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) μˢ) :
    Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
        log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) μˢ := by
  -- By tower property: E^{(i)}[T_{i+1}] = T_i a.e.
  have h_tower := condExpFirstK_tower i f hf_meas hf_nn hf_int

  -- So the target is a.e. equal to E^{(i)}[f] * log(T_i)
  set T_i := condExpFirstK (μs := μs) i.castSucc f
  set E_i_f := condExpExceptCoord (μs := μs) i f

  have h_target_ae : (fun x => E_i_f x *
      log (condExpExceptCoord (μs := μs) i (condExpFirstK (μs := μs) i.succ f) x)) =ᵐ[μˢ]
      (fun x => E_i_f x * log (T_i x)) := by
    filter_upwards [h_tower] with x hx
    rw [hx]

  -- T_i is measurable
  have hT_meas : Measurable T_i := condExpFirstK_measurable i.castSucc f hf_meas
  -- E^{(i)}[f] is integrable (hence AEStronglyMeasurable)
  have hE_int := condExpExceptCoord_integrable i f hf_int

  have hE_aesm : AEStronglyMeasurable E_i_f μˢ := hE_int.aestronglyMeasurable
  have hlogT_aesm : AEStronglyMeasurable (fun x => log (T_i x)) μˢ :=
    (measurable_log.comp hT_meas).aestronglyMeasurable
  have hprod_aesm : AEStronglyMeasurable (fun x => E_i_f x * log (T_i x)) μˢ :=
    hE_aesm.mul hlogT_aesm

  apply Integrable.congr _ h_target_ae.symm
  refine ⟨hprod_aesm, ?_⟩

  -- f * log(T_i) is integrable
  have hflogT_int : Integrable (fun x => f x * log (T_i x)) μˢ :=
    f_mul_log_condExpFirstK_integrable i.castSucc f hf_meas hf_nn hf_int hf_log_int

  -- T_i doesn't depend on coordinate i: T_i(update x i y) = T_i(x)
  have hT_indep_coord_i : ∀ x y, T_i (Function.update x i y) = T_i x := by
    intro x y
    simp only [T_i, condExpFirstK]
    congr 1 with w
    congr 1 with j
    by_cases hj : j.val < i.val
    · simp only [Fin.val_castSucc, hj, ↓reduceIte]
      have hj_ne_i : j ≠ i := Fin.ne_of_val_ne (Nat.ne_of_lt hj)
      rw [Function.update_of_ne hj_ne_i]
    · simp only [Fin.val_castSucc, hj, ↓reduceIte]

  -- The measure-preserving map for update
  have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
             (μˢ.prod (μs i)) μˢ := by
    constructor
    · exact measurable_update' (a := i)
    · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
        (measurable_update' (a := i)).comp measurable_swap
      calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
        _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
            (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
        _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
            rw [Measure.prod_swap]
        _ = μˢ := map_update_prod_pi i

  -- f ∘ update is integrable
  have hf_comp_int : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2))
      (μˢ.prod (μs i)) :=
    hmp.integrable_comp hf_int.aestronglyMeasurable |>.mpr hf_int

  -- Slice integrability: for a.e. x, fun y => f(update x i y) is integrable over μs(i)
  have hslice_int : ∀ᵐ x ∂μˢ, Integrable (fun y => f (Function.update x i y)) (μs i) :=
    hf_comp_int.prod_right_ae

  -- log(T_i(update x i y)) = log(T_i(x)) for all y
  have hlogT_const : ∀ x y, log (T_i (Function.update x i y)) = log (T_i x) := by
    intro x y; rw [hT_indep_coord_i]

  -- The key calculation: ∫ ‖E^{(i)}[f] * log(T_i)‖₊ dμˢ = ∫ ‖f * log(T_i)‖₊ dμˢ
  calc ∫⁻ x, ‖E_i_f x * log (T_i x)‖₊ ∂μˢ
    -- Expand E^{(i)}[f] and use that log(T_i) is constant in coordinate i
    _ = ∫⁻ x, ‖(∫ y, f (Function.update x i y) ∂(μs i)) * log (T_i x)‖₊ ∂μˢ := by
        apply lintegral_congr_ae
        filter_upwards with x
        rfl
    -- Pull log(T_i) inside the integral (it doesn't depend on y)
    _ = ∫⁻ x, ‖∫ y, f (Function.update x i y) * log (T_i x) ∂(μs i)‖₊ ∂μˢ := by
        apply lintegral_congr_ae
        filter_upwards [hslice_int] with x hslice
        congr 1
        rw [← integral_mul_const_of_integrable hslice]
    -- Bound by ∫∫ |f * log(T_i)| via triangle inequality
    _ ≤ ∫⁻ x, ∫⁻ y, ‖f (Function.update x i y) * log (T_i x)‖₊ ∂(μs i) ∂μˢ := by
        apply lintegral_mono_ae
        filter_upwards with x
        calc (‖∫ y, f (Function.update x i y) * log (T_i x) ∂(μs i)‖₊ : ℝ≥0∞)
          _ ≤ ∫⁻ y, ‖f (Function.update x i y) * log (T_i x)‖₊ ∂(μs i) := by
              simp only [← enorm_eq_nnnorm]
              exact enorm_integral_le_lintegral_enorm _
    -- Use Fubini to convert to product integral
    _ = ∫⁻ p, ‖f (Function.update p.1 i p.2) * log (T_i p.1)‖₊ ∂(μˢ.prod (μs i)) := by
        symm
        exact lintegral_prod _ ((hf_meas.comp (measurable_update' (a := i))).mul
            (measurable_log.comp (hT_meas.comp measurable_fst))).nnnorm.coe_nnreal_ennreal.aemeasurable
    -- Use T_i(update x i y) = T_i(x)
    _ = ∫⁻ p, ‖f (Function.update p.1 i p.2) * log (T_i (Function.update p.1 i p.2))‖₊ ∂(μˢ.prod (μs i)) := by
        apply lintegral_congr
        intro p
        rw [hlogT_const p.1 p.2]
    -- Apply measure-preserving property
    _ = ∫⁻ z, ‖f z * log (T_i z)‖₊ ∂μˢ := by
        have h := hmp.lintegral_comp (hf_meas.mul (measurable_log.comp hT_meas)).nnnorm.coe_nnreal_ennreal
        exact h
    _ < ⊤ := hflogT_int.2
end SubAddEnt
