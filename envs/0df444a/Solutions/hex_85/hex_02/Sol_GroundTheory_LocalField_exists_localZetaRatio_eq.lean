-- Prove2me | solution 1 for GroundTheory.LocalField.exists_localZetaRatio_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:10:47.069062+00:00
-- url     : https://prove2.me/submissions/16aa8c07-804c-4c93-84a2-2e337481c5a6

import Mathlib
import Definitions.hex_f5.hex_28.Def_GroundTheory_LocalFields_LocalZetaChar
import Definitions.hex_f8.hex_e2.Def_GroundTheory_LocalFields_LocalZetaIntegral
import Theorems.hex_07.hex_33.Thm_GroundTheory_LocalField_exists_localZeta_eq_mul_evalQpow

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
variable {f : K → ℂ} {χ : Kˣ →* ℂˣ}
namespace GroundTheory.LocalField
theorem _root_.solution (hf : f ∈ schwartzBruhat K) (hχ : Continuous χ) :
    ∃ P : LaurentPolynomial ℂ, (∀ s : ℂ, localZetaRatio f χ s = evalQpow K P s) ∧
      ∀ s : ℂ, -quasiCharExponent χ < s.re →
        localZeta f χ s = localLFactor χ s * evalQpow K P s := by
  have h := exists_localZeta_eq_mul_evalQpow hf hχ
  exact ⟨h.choose, fun s => by rw [localZetaRatio, dif_pos h], h.choose_spec⟩
end GroundTheory.LocalField
