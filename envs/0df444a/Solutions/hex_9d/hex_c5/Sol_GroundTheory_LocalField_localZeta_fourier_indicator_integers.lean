-- Prove2me | solution 1 for GroundTheory.LocalField.localZeta_fourier_indicator_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:05.624848+00:00
-- url     : https://prove2.me/submissions/2665a0a5-5655-4280-ae91-2b6fa08d9f3c

import Mathlib
import Definitions.hex_da.hex_a3.Def_GroundTheory_LocalFields_LocalZetaTate
import Definitions.hex_39.hex_1d.Def_GroundTheory_LocalFields_PadicLogHom
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Theorems.hex_df.hex_d3.Thm_GroundTheory_LocalField_qcpow_zpow
import Theorems.hex_c2.hex_a0.Thm_GroundTheory_LocalField_qcpow_mul_qcpow
import Theorems.hex_f2.hex_dc.Thm_GroundTheory_LocalField_ofReal_qrpow
import Theorems.hex_81.hex_dc.Thm_GroundTheory_LocalField_isUnramifiedChar_inv_iff
import Theorems.hex_fa.hex_39.Thm_GroundTheory_LocalField_localEpsilon_of_isUnramified
import Theorems.hex_21.hex_68.Thm_GroundTheory_LocalField_localZeta_const_mul
import Theorems.hex_00.hex_c3.Thm_GroundTheory_LocalField_localZeta_indicator_valBall_of_isUnramified
import Theorems.hex_28.hex_88.Thm_GroundTheory_LocalField_localFourier_indicator_valBall
import Theorems.hex_66.hex_21.Thm_GroundTheory_LocalField_continuous_quasiChar_inv
import Theorems.hex_02.hex_4b.Thm_GroundTheory_LocalField_quasiCharExponent_inv
import Theorems.hex_d1.hex_7c.Thm_GroundTheory_LocalField_selfDualMeasure_real_valBall_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
variable {χ : Kˣ →* ℂˣ} {ψ : AddChar K Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
  (hχ : Continuous χ)
include hψ hψ1 hχ
namespace GroundTheory.LocalField
theorem _root_.solution (hu : IsUnramifiedChar χ) {s : ℂ}
    (hs2 : s.re < 1 - quasiCharExponent χ) :
    localZeta (localFourier (selfDualMeasure ψ) ψ ((valBall K 0 : Set K).indicator fun _ => 1))
        χ⁻¹ (1 - s) =
      localEpsilon χ ψ s * localLFactor χ⁻¹ (1 - s) := by
  have hs' : -quasiCharExponent χ⁻¹ < (1 - s).re := by
    rw [quasiCharExponent_inv, Complex.sub_re, Complex.one_re]
    linarith
  have e : localFourier (selfDualMeasure ψ) ψ ((valBall K 0 : Set K).indicator fun _ => 1) =
      fun y => ((selfDualMeasure ψ).real (valBall K 0) : ℂ) *
        (valBall K (addCharConductor ψ) : Set K).indicator (fun _ => 1) y := by
    funext y
    rw [localFourier_indicator_valBall _ hψ hψ1 0 y, sub_zero]
  rw [e, localZeta_const_mul, localZeta_indicator_valBall_of_isUnramified
    (continuous_quasiChar_inv hχ) (isUnramifiedChar_inv_iff.mpr hu) _ hs',
    localEpsilon_of_isUnramified hu, selfDualMeasure_real_valBall_zero, ofReal_qrpow,
    MonoidHom.inv_apply, Units.val_inv_eq_inv_val, mul_zpow, inv_zpow', qcpow_zpow]
  calc _ = ((χ (unifUnit K) : ℂˣ) : ℂ) ^ (-addCharConductor ψ) *
        ((residueCard K : ℂ) ^ ((((addCharConductor ψ : ℝ) / 2 : ℝ)) : ℂ) *
          (residueCard K : ℂ) ^ ((addCharConductor ψ : ℂ) * -(1 - s))) *
        localLFactor χ⁻¹ (1 - s) := by ring
    _ = _ := by
      rw [qcpow_mul_qcpow, show ((((addCharConductor ψ : ℝ) / 2 : ℝ) : ℂ) +
          (addCharConductor ψ : ℂ) * -(1 - s)) = (addCharConductor ψ : ℂ) * (s - 1 / 2) by
        push_cast; ring]
end GroundTheory.LocalField
