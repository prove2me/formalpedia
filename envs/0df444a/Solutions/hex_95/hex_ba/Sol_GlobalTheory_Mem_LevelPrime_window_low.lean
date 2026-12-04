-- Prove2me | solution 1 for GlobalTheory.Mem.LevelPrime.window_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:18:06.398574+00:00
-- url     : https://prove2.me/submissions/e2b48cf6-d02c-42c6-8da3-7f8c700b9d58

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_fb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormPrime
import Definitions.hex_af.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelCharactersLarge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevelPrime
namespace GlobalTheory.Mem.LevelPrime
theorem _root_.solution {x T : ℝ} (hx : 0 < x) (hT : 0 ≤ T) :
    (4 * T ^ x / ((1 : ℕ) : ℝ)) ^ ((1 : ℝ) / x) * (2 : ℝ) ^ (-(2 : ℝ) / x) = T := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [Nat.cast_one, div_one, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hT _), ← Real.rpow_mul hT,
    mul_one_div_cancel hx.ne', Real.rpow_one, h4, ← Real.rpow_mul (by norm_num), mul_right_comm,
    ← Real.rpow_add (by norm_num)]
  have h0 : (2 : ℝ) * (1 / x) + -2 / x = 0 := by ring
  rw [h0, Real.rpow_zero, one_mul]
end GlobalTheory.Mem.LevelPrime
