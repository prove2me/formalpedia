-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.gaussNorm_eq_one_of_sub_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:41:14.376275+00:00
-- url     : https://prove2.me/submissions/f25eb69a-32fe-4a54-926d-58cbb37d046f

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Definitions.hex_be.hex_44.Def_GroundTheory_PAdicHodge_RobbaDivisor
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {r s : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution {z : ℤ → K} {ρ : ℝ} (hρ : 0 < ρ) (hz : ConvergesAt z ρ)
    (h1 : gaussNorm (z - Pi.single 0 1) ρ < 1) : gaussNorm z ρ = 1 := by
  have hv : ConvergesAt (z - Pi.single 0 1) ρ := hz.sub hρ (convergesAt_single 0 1 ρ)
  have hw : ∀ m : ℤ, ‖(z - (Pi.single 0 (1 : K) : ℤ → K)) m‖ * ρ ^ m < 1 := fun m =>
    (hv.le_gaussNorm m).trans_lt h1
  have hz0 : ‖z 0‖ = 1 := by
    have := hw 0
    simp only [Pi.sub_apply, Pi.single_eq_same, zpow_zero, mul_one] at this
    have e : z 0 = 1 + (z 0 - 1) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact this.ne'),
      norm_one, max_eq_left this.le]
  refine le_antisymm (gaussNorm_le fun m => ?_) ?_
  · by_cases hm : m = 0
    · subst hm; rw [hz0, zpow_zero, mul_one]
    · have := hw m
      simp only [Pi.sub_apply, Pi.single_eq_of_ne hm, sub_zero] at this
      exact this.le
  · have := hz.le_gaussNorm 0; rwa [hz0, zpow_zero, mul_one] at this
end GroundTheory.PAdicHodge.Laurent
