-- Prove2me | solution 1 for LateralTheory.DivDb.TangentDegree.U_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:38.581103+00:00
-- url     : https://prove2.me/submissions/7817eb95-aa4f-41df-a3df-6057d632be95

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_0c.hex_5f.Def_Development_EtaleCohomology_DivisorCycles_TangentDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TangentDegree
open LateralTheory.DivDb
variable {C : Type} [Field C]
namespace LateralTheory.DivDb.TangentDegree
theorem _root_.solution {N : ℕ} (Y : Mat C N) : U Y = 1 + (PowerSeries.X : PowerSeries C) • Z Y := by
  ext i j k
  rcases k with _ | k
  · simp only [U, Z, PowerSeries.coeff_mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      PowerSeries.coeff_zero_X_mul, add_zero, Matrix.one_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one]
    split_ifs <;> simp
  · simp only [U, Z, PowerSeries.coeff_mk, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      PowerSeries.coeff_succ_X_mul, Matrix.one_apply]
    split_ifs <;> simp
end LateralTheory.DivDb.TangentDegree
