-- Prove2me | solution 1 for GroundTheory.LocalField.exists_localZeta_test
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:38.351673+00:00
-- url     : https://prove2.me/submissions/e3b7f4cb-5fa5-418d-b96a-7f9f37241cbd

import Mathlib
import Definitions.hex_da.hex_a3.Def_GroundTheory_LocalFields_LocalZetaTate
import Definitions.hex_39.hex_1d.Def_GroundTheory_LocalFields_PadicLogHom
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Theorems.hex_81.hex_dc.Thm_GroundTheory_LocalField_isUnramifiedChar_inv_iff
import Theorems.hex_6b.hex_37.Thm_GroundTheory_LocalField_indicator_valBall_mem_schwartzBruhat
import Theorems.hex_00.hex_c3.Thm_GroundTheory_LocalField_localZeta_indicator_valBall_of_isUnramified
import Theorems.hex_9d.hex_c5.Thm_GroundTheory_LocalField_localZeta_fourier_indicator_integers
import Theorems.hex_51.hex_86.Thm_GroundTheory_LocalField_oneAddValBallIndicator_mem_schwartzBruhat
import Theorems.hex_fe.hex_79.Thm_GroundTheory_LocalField_localZeta_oneAddValBallIndicator_ne_zero
import Theorems.hex_fa.hex_e4.Thm_GroundTheory_LocalField_localZeta_fourier_oneAddValBallIndicator
import Theorems.hex_c5.hex_f9.Thm_GroundTheory_LocalField_localLFactor_ne_zero
import Theorems.hex_ba.hex_9f.Thm_GroundTheory_LocalField_localLFactor_of_not_isUnramified
import Theorems.hex_ec.hex_53.Thm_GroundTheory_LocalField_quasiCharConductor_pos
import Theorems.hex_ee.hex_42.Thm_GroundTheory_LocalField_unitFiltrationUnits_quasiCharConductor_le_ker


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
theorem _root_.solution {s : ℂ} (hs1 : -quasiCharExponent χ < s.re)
    (hs2 : s.re < 1 - quasiCharExponent χ) :
    ∃ g : K → ℂ, g ∈ schwartzBruhat K ∧ localZeta g χ s ≠ 0 ∧
      localZeta (localFourier (selfDualMeasure ψ) ψ g) χ⁻¹ (1 - s) * localLFactor χ s =
        localEpsilon χ ψ s * localZeta g χ s * localLFactor χ⁻¹ (1 - s) := by
  by_cases hu : IsUnramifiedChar χ
  · refine ⟨_, indicator_valBall_mem_schwartzBruhat 0, ?_, ?_⟩
    · rw [localZeta_indicator_valBall_of_isUnramified hχ hu 0 hs1, zpow_zero, one_mul]
      exact localLFactor_ne_zero hχ hs1
    · rw [localZeta_fourier_indicator_integers hψ hψ1 hχ hu hs2,
        localZeta_indicator_valBall_of_isUnramified hχ hu 0 hs1, zpow_zero, one_mul]
      ring
  · refine ⟨_, oneAddValBallIndicator_mem_schwartzBruhat (Nat.cast_nonneg _),
      localZeta_oneAddValBallIndicator_ne_zero (quasiCharConductor_pos hχ hu)
        (unitFiltrationUnits_quasiCharConductor_le_ker hχ) s, ?_⟩
    rw [localZeta_fourier_oneAddValBallIndicator hψ hψ1 hχ hu hs2,
      localLFactor_of_not_isUnramified hu,
      localLFactor_of_not_isUnramified (mt isUnramifiedChar_inv_iff.mp hu)]
end GroundTheory.LocalField
