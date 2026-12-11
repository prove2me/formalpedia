-- Prove2me | solution 1 for GlobalTheory.CubeSeries.blin_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:45:05.346949+00:00
-- url     : https://prove2.me/submissions/b4a521fb-0d3a-42ff-a5b8-2f582a9accf1

import Mathlib
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubeRatio
import Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalLogEqSumOfMultiplicativeParam
import Definitions.hex_8c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPderivOfBlinKill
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
theorem solution : blin M (0 : MvPowerSeries (K × ρ) S) = 0 := by
  unfold blin
  rw [← MvPowerSeries.coe_substAlgHom (hasSubst_blinV (S := S) (ρ := ρ) M)]
  exact map_zero _
