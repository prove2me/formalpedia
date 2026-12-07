-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinKernel.ePow_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:04:08.421135+00:00
-- url     : https://prove2.me/submissions/57687838-1a5d-475d-9f50-ce3faa131706

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_0b.hex_95.Thm_GlobalTheory_CompanionTheory_RankinKernel_ePow_of_ne
import Theorems.hex_86.hex_00.Thm_GlobalTheory_CompanionTheory_RankinKernel_modulus_pos_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinKernel
theorem _root_.solution {a : ℝ} (ha : a ≤ 0) {x y : F} (hy : y ≠ 0) (hx : x ≠ 0)
    (h : modulus y ≤ modulus x) : ePow a x ≤ ePow a y := by
  rw [ePow_of_ne a hx, ePow_of_ne a hy]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos (modulus_pos_real hy) (by exact_mod_cast h) ha)
end GlobalTheory.CompanionTheory.RankinKernel
