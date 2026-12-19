-- Prove2me | solution 1 for CVQKD.Operator.truncatedMeasure_univ
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:09.694916+00:00
-- url     : https://prove2.me/submissions/c0252ce3-0b91-4ef9-b0dd-e30c9851b0f8

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_fa.hex_63.Def_CVQKD_Operator_ColumnRadial
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_87.hex_73.Def_CVQKD_Operator_RadialMass
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Theorems.hex_06.hex_32.Thm_CVQKD_Operator_lintegral_manuscriptMeasure_singularSquares
import Theorems.hex_05.hex_35.Thm_CVQKD_Operator_lintegral_radialDensity_square
import Theorems.hex_b2.hex_db.Thm_CVQKD_Operator_measurableSet_truncatedDomain
import Theorems.hex_95.hex_af.Thm_CVQKD_Operator_truncatedDomain_iff_singularSquares

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem lintegral_truncated_singularSquares (n : ℕ) (η : ℝ)
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    (∫⁻ A, F (singularSquareX A) (singularSquareY A) ∂truncatedMeasure n η) =
      ∫⁻ p in (Iic η ×ˢ Iic η) ∩ Gaussian.unitSquare,
        ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) * F p.1 p.2
          ∂(volume.prod volume) := by
  let G := fun x y => (Iic η ×ˢ Iic η).indicator (Function.uncurry F) (x,y)
  have hm : Measurable (Function.uncurry G) := hF.indicator
    (measurableSet_Iic.prod measurableSet_Iic)
  have hs : ∀ x y, G x y = G y x := by
    intro x y
    dsimp [G]
    by_cases h : x ≤ η ∧ y ≤ η
    · simp [indicator, h.1, h.2, hsym x y]
    · have h' : ¬(y ≤ η ∧ x ≤ η) := by tauto
      simp [indicator, h, h']
  rw [truncatedMeasure, ← lintegral_indicator (measurableSet_truncatedDomain η)]
  calc
    _ = ∫⁻ A, G (singularSquareX A) (singularSquareY A) ∂manuscriptMeasure n := by
      apply lintegral_congr
      intro A
      simp only [G, indicator, truncatedDomain_iff_singularSquares, mem_prod, mem_Iic,
        Function.uncurry_apply_pair]
    _ = _ := by
      rw [lintegral_manuscriptMeasure_singularSquares n G hm hs]
      calc
        _ = ∫⁻ p in Gaussian.unitSquare, (Iic η ×ˢ Iic η).indicator
            (fun p => ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2)*F p.1 p.2) p
              ∂(volume.prod volume) := by
          apply lintegral_congr
          intro p
          simp [G, indicator, Prod.le_def]
        _ = _ := by
          rw [lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic),
            Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Iic)]
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution {n : ℕ} (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    truncatedMeasure n η univ = ENNReal.ofReal (normalizingMass n η) := by
  have h := lintegral_truncated_singularSquares n η (fun _ _ => 1) measurable_const
    (fun _ _ => rfl)
  simp only [lintegral_const, one_mul, mul_one] at h
  rw [h]
  have hs : (Iic η ×ˢ Iic η) ∩ Gaussian.unitSquare = Ioc (0:ℝ) η ×ˢ Ioc 0 η := by
    ext p
    simp only [Gaussian.unitSquare, mem_inter_iff, mem_prod, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨hx,hy⟩,⟨⟨hx0,_⟩,⟨hy0,_⟩⟩⟩; exact ⟨⟨hx0,hx⟩,⟨hy0,hy⟩⟩
    · rintro ⟨⟨hx0,hx⟩,⟨hy0,hy⟩⟩
      exact ⟨⟨hx,hy⟩,⟨⟨hx0,hx.trans_lt hη1⟩,⟨hy0,hy.trans_lt hη1⟩⟩⟩
  rw [hs, setLIntegral_congr (Measure.set_prod_ae_eq Ioo_ae_eq_Ioc.symm Ioo_ae_eq_Ioc.symm)]
  exact lintegral_radialDensity_square hn hη0 hη1
