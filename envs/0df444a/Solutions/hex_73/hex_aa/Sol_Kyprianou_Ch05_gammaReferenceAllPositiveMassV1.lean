-- Prove2me | solution 1 for Kyprianou.Ch05.gammaReferenceAllPositiveMassV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:37:28.130317+00:00
-- url     : https://prove2.me/submissions/a1b03037-3c43-4c12-9f7c-a393d5547590

import Theorems.hex_dc.hex_0c.Thm_Kyprianou_Ch05_finiteLaplaceCompactMass
import Theorems.hex_78.hex_90.Thm_Kyprianou_Ch05_karamataGammaLaplacePositive
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Gamma reference cumulative mass at every positive level. -/
theorem solution (rho b : Real) (hrho : 0 < rho) (hb : 0 < b) :
    let R := (volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(rho-1)/Real.Gamma rho))
    R (Icc 0 b) < ⊤ ∧ (R (Icc 0 b)).toReal = b^rho/Real.Gamma (1+rho) := by
  dsimp only
  let R := (volume.restrict (Ioi (0 : Real))).withDensity
    (fun z : Real => ENNReal.ofReal (z^(rho-1)/Real.Gamma rho))
  have hg := Real.Gamma_pos_of_pos hrho
  have hf : positiveLaplace R 1 < ⊤ := by
    rw [show positiveLaplace R 1 = _ from karamataGammaLaplacePositive rho 1 hrho zero_lt_one]
    exact ENNReal.ofReal_lt_top
  refine ⟨finiteLaplaceCompactMass R 1 zero_lt_one hf b,?_⟩
  change (R (Icc 0 b)).toReal = _
  unfold R
  rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hset : Icc (0 : Real) b ∩ Ioi 0 = Ioc 0 b := by
    ext z
    constructor
    · exact fun hz => ⟨hz.2,hz.1.2⟩
    · exact fun hz => ⟨⟨hz.1.le,hz.2⟩,hz.1⟩
  rw [hset]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : Real) b)]
      (fun z : Real => z^(rho-1)/Real.Gamma rho) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact div_nonneg (Real.rpow_nonneg hz.1.le _) hg.le
  rw [← integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop)]
  rw [integral_div,← intervalIntegral.integral_of_le hb.le,
    integral_rpow (Or.inl (by linarith : -1 < rho-1))]
  rw [show rho-1+1=rho by ring,Real.zero_rpow hrho.ne',sub_zero,
    show 1+rho=rho+1 by ring,Real.Gamma_add_one hrho.ne']
  field_simp [hrho.ne',hg.ne']
