-- Prove2me | solution 1 for GlobalTheory.CubeSeries.block_substitution_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:50:30.891346+00:00
-- url     : https://prove2.me/submissions/011b72bd-06c3-49a4-a00b-e67269145c12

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
theorem solution (g h : MvPowerSeries ρ S) : blin1 v (g * h) = blin1 v g * blin1 v h := by
  unfold blin1
  rw [← MvPowerSeries.coe_substAlgHom (hasSubst_blin1V (S := S) (ρ := ρ) v)]
  simp only [map_mul]

