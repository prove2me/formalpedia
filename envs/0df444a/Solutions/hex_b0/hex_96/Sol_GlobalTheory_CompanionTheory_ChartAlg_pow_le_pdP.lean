-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.pow_le_pdP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:22.12765+00:00
-- url     : https://prove2.me/submissions/e94c7fef-69d3-46d3-8010-8e2a885efe70

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_51.hex_36.Thm_GlobalTheory_CompanionTheory_ChartAlg_dividedPowerFiltration_mul
import Theorems.hex_64.hex_10.Thm_GlobalTheory_CompanionTheory_ChartAlg_one_mem_pdP_zero
import Theorems.hex_c7.hex_e8.Thm_GlobalTheory_CompanionTheory_ChartAlg_dpow_mem_pdP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J)
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution (r : ℕ) : J ^ r ≤ pdP δ r := by
  induction r with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact (Ideal.eq_top_of_unit_mem _ 1 1 (one_mem_pdP_zero δ) (mul_one 1)).ge
  | succ r ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono ih fun x hx => ?_).trans (dividedPowerFiltration_mul δ r 1)
    have := dpow_mem_pdP δ 1 hx
    rwa [δ.dpow_one hx] at this
end GlobalTheory.CompanionTheory.ChartAlg
