-- Prove2me | solution 1 for GlobalTheory.CubeSeries.constantCoeff_blin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T05:01:48.284615+00:00
-- url     : https://prove2.me/submissions/da8aa096-4d1a-43ce-b6f1-684a341def57

import Mathlib
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubeRatio
import Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalLogEqSumOfMultiplicativeParam
import Definitions.hex_8c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPderivOfBlinKill
import Theorems.hex_18.hex_8c.Thm_GlobalTheory_FormalCalc_constantCoeff_subst_of_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CubeSeries
open MvPowerSeries GlobalTheory.RayHoriz.CubeNorm
variable {S : Type} [CommRing S] {ρ : Type}
variable {K K' K'' : Type} [Fintype K'] [Fintype K'']
variable [Finite ρ]
variable [Finite K] (M : K → K' → ℤ) (v : K' → ℤ)
namespace GlobalTheory.CubeSeries
theorem _root_.solution (F : MvPowerSeries (K × ρ) S) : constantCoeff (blin M F) = constantCoeff F := by
  rw [blin, GlobalTheory.FormalCalc.constantCoeff_subst_of_zero (hasSubst_blinV M) (constantCoeff_blinV M)]
  rfl
end GlobalTheory.CubeSeries
