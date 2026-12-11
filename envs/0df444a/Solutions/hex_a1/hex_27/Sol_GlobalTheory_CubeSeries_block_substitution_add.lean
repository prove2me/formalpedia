-- Prove2me | solution 1 for GlobalTheory.CubeSeries.block_substitution_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:55:06.791831+00:00
-- url     : https://prove2.me/submissions/3cafc999-40d7-4087-9e7d-b283957ffba5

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
theorem solution (g h : MvPowerSeries ρ S) : blin1 v (g + h) = blin1 v g + blin1 v h := by 
  simp only [blin1]
  exact MvPowerSeries.subst_add (hasSubst_blin1V v) g h

