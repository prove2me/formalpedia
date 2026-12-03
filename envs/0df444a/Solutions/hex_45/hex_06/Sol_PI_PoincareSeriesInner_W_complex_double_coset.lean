-- Prove2me | solution 1 for PI.PoincareSeriesInner.W.complex_double_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:03:07.605219+00:00
-- url     : https://prove2.me/submissions/fe174f17-ffd5-4f39-b739-c6097a866750

import Mathlib
import Definitions.hex_31.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ComplexDoubleCosets_CplxDC
import Definitions.hex_3b.hex_a0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldDCUnfold
import Definitions.hex_fa.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ComplexDoubleCosets_ComplexDoubleCoset
import Theorems.hex_af.hex_c7.Thm_PI_PoincareSeriesInner_W_part_ne_top
import Theorems.hex_96.hex_ed.Thm_PI_PoincareSeriesInner_W_part_le
import Theorems.hex_dc.hex_6d.Thm_PI_PoincareSeriesInner_W_measurable_part
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_b1.hex_af.Thm_PI_PoincareSeriesInner_W_toReal_int
import Theorems.hex_d6.hex_a8.Thm_PI_PoincareSeriesInner_W_poinc_split
import Theorems.hex_9b.hex_b1.Thm_fold_dc_unfold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory
open scoped ENNReal NNReal
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable
namespace PI.PoincareSeriesInner.W
universe u
private theorem sum_cf_mul_sum_cf_mul_eq_sum_sum_toReal_mul (a b : Fin 4 → ℝ≥0∞) :
    (∑ k, cf k * ((a k).toReal : ℂ)) * (∑ j, cf j * ((b j).toReal : ℂ)) =
      ∑ k, ∑ j, cf k * cf j * (((a k * b j).toReal : ℝ) : ℂ) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul]; push_cast; ring
end PI.PoincareSeriesInner.W
end

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable
open PI PI.PoincareSeriesInner PI.PoincareSeriesInner.W
universe u
namespace PI.PoincareSeriesInner.W
theorem _root_.solution : CplxDC.{u} := by
  unfold CplxDC
  intro G _ _ _ μ _ Γ S S' _ hSΓ hS'Γ D D' hD hD' R hR Fs hFs FΓ hFΓ φ ψ hφ hψ hφS hψS hφf hψf hfin
  have hΓc : (Γ : Set G).Countable := Set.countable_coe_iff.1 (by assumption)
  haveI : Countable D := (hΓc.mono hD.1).to_subtype
  haveI : Countable D' := (hΓc.mono hD'.1).to_subtype
  set g : Fin 4 → G → ℝ≥0∞ := fun k y => part k (φ y) with hg_def
  set h : Fin 4 → G → ℝ≥0∞ := fun j y => part j (ψ y) with hh_def
  have hgm : ∀ k, Measurable (g k) := fun k => (measurable_part k).comp hφ
  have hhm : ∀ j, Measurable (h j) := fun j => (measurable_part j).comp hψ
  have hgS : ∀ k, ∀ s ∈ S, ∀ y, g k (s * y) = g k y := fun k s hs y => by simp only [g, hφS s hs y]
  have hhS : ∀ j, ∀ s ∈ S', ∀ y, h j (s * y) = h j y := fun j s hs y => by simp only [h, hψS s hs y]
  have hA : ∀ k x, ∑' δ : D, g k ((δ : G) * x) ≤ ∑' δ : D, ‖φ ((δ : G) * x)‖ₑ :=
    fun k x => ENNReal.tsum_le_tsum fun δ => part_le k _
  have hB : ∀ j x, ∑' δ : D', h j ((δ : G) * x) ≤ ∑' δ : D', ‖ψ ((δ : G) * x)‖ₑ :=
    fun j x => ENNReal.tsum_le_tsum fun δ => part_le j _
  have hAfin : ∀ k x, ∑' δ : D, g k ((δ : G) * x) ≠ ⊤ := fun k x => ne_top_of_le_ne_top (hφf x) (hA k x)
  have hBfin : ∀ j x, ∑' δ : D', h j ((δ : G) * x) ≠ ⊤ := fun j x => ne_top_of_le_ne_top (hψf x) (hB j x)
  have hprod : ∀ x, poinc D φ x * poinc D' ψ x = ∑ k, ∑ j, cf k * cf j *
      ((((∑' δ : D, g k ((δ : G) * x)) * ∑' δ : D', h j ((δ : G) * x)).toReal : ℝ) : ℂ) := fun x => by
    rw [poinc_split D g φ (fun y => split (φ y)) hAfin x, poinc_split D' h ψ (fun y => split (ψ y)) hBfin x,
      sum_cf_mul_sum_cf_mul_eq_sum_sum_toReal_mul]
  have hABm : ∀ k j, Measurable (fun x => (∑' δ : D, g k ((δ : G) * x)) * ∑' δ : D', h j ((δ : G) * x)) :=
    fun k j => (Measurable.ennreal_tsum fun δ => (hgm k).comp (measurable_const_mul _)).mul
      (Measurable.ennreal_tsum fun δ => (hhm j).comp (measurable_const_mul _))
  have hABfin : ∀ k j, ∫⁻ x in FΓ, (∑' δ : D, g k ((δ : G) * x)) * ∑' δ : D', h j ((δ : G) * x) ∂μ ≠ ⊤ :=
    fun k j => ne_top_of_le_ne_top hfin (lintegral_mono fun x => mul_le_mul' (hA k x) (hB j x))
  have hint := fun k j => toReal_int (ν := μ.restrict FΓ) (hABm k j).aemeasurable (hABfin k j)
    (fun x => ENNReal.mul_ne_top (hAfin k x) (hBfin j x))
  have hunf : ∀ k j, ∫⁻ x in FΓ, (∑' δ : D, g k ((δ : G) * x)) * ∑' δ : D', h j ((δ : G) * x) ∂μ =
      ∑' r : R, ∫⁻ x in Fs r, g k x * h j ((r : G)⁻¹ * x) ∂μ := fun k j =>
    fold_dc_unfold G μ Γ S S' hSΓ hS'Γ D D' hD hD' R hR Fs hFs FΓ hFΓ (g k) (h j) (hgm k) (hhm j)
      (hgS k) (hhS j)
  have hIfin : ∀ k j (r : R), ∫⁻ x in Fs r, g k x * h j ((r : G)⁻¹ * x) ∂μ ≠ ⊤ := fun k j r =>
    ENNReal.ne_top_of_tsum_ne_top (by rw [← hunf k j]; exact hABfin k j) r
  have hrint := fun k j (r : R) => toReal_int (ν := μ.restrict (Fs r)) (f := fun x => g k x * h j ((r : G)⁻¹ * x))
    ((hgm k).mul ((hhm j).comp (measurable_const_mul _))).aemeasurable (hIfin k j r)
    (fun x => ENNReal.mul_ne_top (part_ne_top _ _) (part_ne_top _ _))
  have hprod2 : ∀ (r : G) x, φ x * ψ (r⁻¹ * x) =
      ∑ k, ∑ j, cf k * cf j * (((g k x * h j (r⁻¹ * x)).toReal : ℝ) : ℂ) := fun r x => by
    rw [split (φ x), split (ψ (r⁻¹ * x))]
    exact sum_cf_mul_sum_cf_mul_eq_sum_sum_toReal_mul _ _
  have hsI : ∀ k j, Summable (fun r : R => (((∫⁻ x in Fs r, g k x * h j ((r : G)⁻¹ * x) ∂μ).toReal : ℝ) : ℂ)) :=
    fun k j => Complex.summable_ofReal.2 (ENNReal.summable_toReal (by rw [← hunf k j]; exact hABfin k j))
  rw [show (fun x => poinc D φ x * poinc D' ψ x) = _ from funext hprod]
  have hI1 : Integrable (fun x => ∑ k, ∑ j, cf k * cf j *
      ((((∑' δ : D, g k ((δ : G) * x)) * ∑' δ : D', h j ((δ : G) * x)).toReal : ℝ) : ℂ)) (μ.restrict FΓ) :=
    integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun j _ => ((hint k j).1).const_mul _
  refine ⟨hI1, ?_⟩
  have hr : ∀ r : R, ∫ x in Fs r, φ x * ψ ((r : G)⁻¹ * x) ∂μ =
      ∑ k, ∑ j, cf k * cf j * (((∫⁻ x in Fs r, g k x * h j ((r : G)⁻¹ * x) ∂μ).toReal : ℝ) : ℂ) := by
    intro r
    simp_rw [hprod2 (r : G)]
    rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ fun j _ => ((hrint k j r).1).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum _ (fun j _ => ((hrint k j r).1).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (hrint k j r).2]
  rw [tsum_congr hr, integral_finset_sum _ (fun k _ => integrable_finset_sum _ fun j _ => ((hint k j).1).const_mul _),
    Summable.tsum_finsetSum (fun k _ => summable_sum fun j _ => (hsI k j).mul_left _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finset_sum _ (fun j _ => ((hint k j).1).const_mul _),
    Summable.tsum_finsetSum (fun j _ => (hsI k j).mul_left _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, (hint k j).2, hunf k j, tsum_mul_left, ← Complex.ofReal_tsum,
    ENNReal.tsum_toReal_eq (hIfin k j)]
end PI.PoincareSeriesInner.W
