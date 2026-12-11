-- Prove2me | solution 1 for GlobalTheory.CubeSeries.block_substitution_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T21:56:02.814983+00:00
-- url     : https://prove2.me/submissions/b917251c-ded2-4598-bd78-e4359253eb2d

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
theorem solution (g h : MvPowerSeries ρ S) : blin1 v (g - h) = blin1 v g - blin1 v h := by
  have e : ∀ x, blin1 v x = blin1Hom (S := S) (ρ := ρ) v x := fun x => by
    simp [blin1, blin1Hom, MvPowerSeries.coe_substAlgHom (hasSubst_blin1V v)]
  rw [e, e, e]
  exact map_sub _ _ _
