-- Prove2me | solution 1 for Auto.aux_integralFct_triple_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:59:03.736977+00:00
-- url     : https://prove2.me/submissions/c3876383-0662-411b-ab99-996542676734

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution
    (psi : SchwartzMap ℝ ℝ) (s : ℝ) (hs : 0 < s)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (f q.2.1 * aux_bf_realRescaled (s * q.1) (fun x => psi x) q.2.1) *
        (f q.2.2 * aux_bf_realRescaled (s * q.1) (fun x => psi x) q.2.2) * q.1⁻¹)
      ((volume.restrict (Set.Icc 1 2)).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 1 2)
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  let A : ℝ × ℝ → ℝ := fun tx =>
    f tx.2 * aux_bf_realRescaled (s * tx.1) (fun x => psi x) tx.2
  let H : ℝ × (ℝ × ℝ) → ℝ := fun q => A (q.1, q.2.1) * A (q.1, q.2.2) * q.1⁻¹
  have hAmeas : Measurable A := by
    dsimp [A, aux_bf_realRescaled]
    fun_prop
  have hHmeas : Measurable H := by
    dsimp [H, A, aux_bf_realRescaled]
    fun_prop
  have hscaleNorm (a : ℝ) (ha : 0 < a) :
      ∫ x : ℝ, ‖aux_bf_realRescaled a (fun x => psi x) x‖ = ∫ x : ℝ, ‖psi x‖ := by
    rw [show (fun x : ℝ => ‖aux_bf_realRescaled a (fun x => psi x) x‖) =
        fun x => |a⁻¹| * ‖psi (a⁻¹ * x)‖ by
          funext x
          simp [aux_bf_realRescaled, norm_mul]]
    rw [integral_const_mul]
    rw [Measure.integral_comp_inv_mul_left (fun x : ℝ => ‖psi x‖) a]
    rw [smul_eq_mul]
    have hne : a ≠ 0 := ne_of_gt ha
    rw [abs_inv, abs_of_pos ha]
    field_simp
  have hAt (t : ℝ) (ht : 0 < t) : Integrable (fun x : ℝ => A (t, x)) := by
    have hst : 0 < s * t := mul_pos hs ht
    have hraw : Integrable (aux_bf_realRescaled (s * t) (fun x => psi x)) := by
      unfold aux_bf_realRescaled
      convert (psi.integrable.comp_mul_left' (inv_ne_zero hst.ne')).const_mul (s * t)⁻¹ using 1
    dsimp [A]
    refine hraw.bdd_mul hf.aestronglyMeasurable (c := C) ?_
    filter_upwards [] with x
    simpa [Real.norm_eq_abs] using hC x
  have hLbound (t : ℝ) (ht : 0 < t) :
      ∫ x : ℝ, ‖A (t, x)‖ ≤ C * ∫ x : ℝ, ‖psi x‖ := by
    have hst : 0 < s * t := mul_pos hs ht
    have hraw : Integrable (aux_bf_realRescaled (s * t) (fun x => psi x)) := by
      unfold aux_bf_realRescaled
      convert (psi.integrable.comp_mul_left' (inv_ne_zero hst.ne')).const_mul (s * t)⁻¹ using 1
    have hAt' := hAt t ht
    calc
      ∫ x : ℝ, ‖A (t, x)‖ ≤
          ∫ x : ℝ, C * ‖aux_bf_realRescaled (s * t) (fun x => psi x) x‖ := by
        apply integral_mono hAt'.norm (hraw.norm.const_mul C)
        intro x
        change ‖f x * aux_bf_realRescaled (s * t) (fun x => psi x) x‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC x)
          (norm_nonneg _)
      _ = C * ∫ x : ℝ, ‖aux_bf_realRescaled (s * t) (fun x => psi x) x‖ := by
        rw [integral_const_mul]
      _ = C * ∫ x : ℝ, ‖psi x‖ := by rw [hscaleNorm _ hst]
  have hfixed : ∀ᵐ t : ℝ ∂μ, Integrable (fun xy : ℝ × ℝ => H (t, xy)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hprod : Integrable (fun xy : ℝ × ℝ => A (t, xy.1) * A (t, xy.2)) :=
      (hAt t htpos).mul_prod (hAt t htpos)
    dsimp [H]
    simpa [mul_assoc] using hprod.mul_const t⁻¹
  have houterMeas : AEStronglyMeasurable
      (fun t : ℝ => ∫ xy : ℝ × ℝ, ‖H (t, xy)‖) μ := by
    exact hHmeas.norm.aestronglyMeasurable.integral_prod_right'
  have hCnonneg : 0 ≤ C := by
    have := hC 0
    linarith [abs_nonneg (f 0)]
  have hDnonneg : 0 ≤ C * ∫ x : ℝ, ‖psi x‖ :=
    mul_nonneg hCnonneg (integral_nonneg fun _ => norm_nonneg _)
  have houterBound : ∀ᵐ t : ℝ ∂μ,
      ‖∫ xy : ℝ × ℝ, ‖H (t, xy)‖‖ ≤ (C * ∫ x : ℝ, ‖psi x‖) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have htinvle : t⁻¹ ≤ 1 := (inv_le_one₀ htpos).2 ht.1
    have hAt' := hAt t htpos
    have hprodNorm : Integrable (fun xy : ℝ × ℝ => ‖A (t, xy.1)‖ * ‖A (t, xy.2)‖) :=
      hAt'.norm.mul_prod hAt'.norm
    have hHnorm : Integrable (fun xy : ℝ × ℝ => ‖H (t, xy)‖) := by
      dsimp [H]
      have := hprodNorm.mul_const t⁻¹
      convert this using 1; simp [abs_of_pos htpos, mul_assoc]
    have hcalc : ∫ xy : ℝ × ℝ, ‖H (t, xy)‖ =
        (∫ x : ℝ, ‖A (t, x)‖) * (∫ x : ℝ, ‖A (t, x)‖) * t⁻¹ := by
      rw [show (fun xy : ℝ × ℝ => ‖H (t, xy)‖) =
          fun xy => (‖A (t, xy.1)‖ * ‖A (t, xy.2)‖) * t⁻¹ by
            funext xy
            simp [H, norm_mul, abs_of_pos htpos, mul_assoc]]
      rw [integral_mul_const]
      rw [show (∫ xy : ℝ × ℝ, ‖A (t, xy.1)‖ * ‖A (t, xy.2)‖) =
          (∫ x : ℝ, ‖A (t, x)‖) * ∫ x : ℝ, ‖A (t, x)‖ by
            simpa only [Measure.volume_eq_prod] using
              integral_prod_mul (fun x : ℝ => ‖A (t, x)‖) (fun x : ℝ => ‖A (t, x)‖)]
    have hLnonneg : 0 ≤ ∫ x : ℝ, ‖A (t, x)‖ := integral_nonneg fun _ => norm_nonneg _
    have hLle : ∫ x : ℝ, ‖A (t, x)‖ ≤ C * ∫ x : ℝ, ‖psi x‖ := hLbound t htpos
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    rw [hcalc]
    nlinarith
  have houter : Integrable (fun t : ℝ => ∫ xy : ℝ × ℝ, ‖H (t, xy)‖) μ :=
    Integrable.of_bound houterMeas ((C * ∫ x : ℝ, ‖psi x‖) ^ 2) houterBound
  have hH : Integrable H (μ.prod volume) :=
    (integrable_prod_iff hHmeas.aestronglyMeasurable).2 ⟨hfixed, houter⟩
  simpa [μ, H, A] using hH
end Auto
