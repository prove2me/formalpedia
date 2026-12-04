-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatticeSum.latSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:05:28.169977+00:00
-- url     : https://prove2.me/submissions/44cabbad-264d-48e4-9bb9-89cf8cdf83a4

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_db.hex_b4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailExtra
import Definitions.hex_5f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumProdEqPow
import Theorems.hex_12.hex_f8.Thm_GlobalTheory_CompanionTheory_LatticeSum_tsum_prod_eq_pow
import Theorems.hex_3e.hex_95.Thm_GlobalTheory_CompanionTheory_LatticeSum_wt_nonneg
import Theorems.hex_d6.hex_92.Thm_GlobalTheory_CompanionTheory_LatticeSum_summable_wt
import Theorems.hex_8c.hex_0c.Thm_GlobalTheory_CompanionTheory_LatticeSum_pointwise_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeSum
namespace GlobalTheory.CompanionTheory.LatticeSum
theorem _root_.solution : PositivityTheory.Rg.BcB.E1.LatSum := by
  intro n M h
  have hS : ∑' k, ENNReal.ofReal (wt k) ≠ ⊤ := summable_wt.tsum_ofReal_ne_top
  have hle : ∑' m : Fin n → ℤ, ENNReal.ofReal ((1 + ‖fun i => (m i : ℝ)‖) ^ (-(M : ℤ))) ≤
      ∑' m : Fin n → ℤ, ∏ i, ENNReal.ofReal (wt (m i)) := by
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => wt_nonneg (m i)]
    exact ENNReal.ofReal_le_ofReal (pointwise_le n M h m)
  exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hS)
    (hle.trans_eq (tsum_prod_eq_pow (fun k => ENNReal.ofReal (wt k)) n))
end GlobalTheory.CompanionTheory.LatticeSum
