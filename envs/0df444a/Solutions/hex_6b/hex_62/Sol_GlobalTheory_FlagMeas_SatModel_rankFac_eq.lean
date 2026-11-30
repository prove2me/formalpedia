-- Prove2me | solution 1 for GlobalTheory.FlagMeas.SatModel.rankFac_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:00:34.390635+00:00
-- url     : https://prove2.me/submissions/3bdd2a9b-9943-4bac-9bb4-36b5dca52558

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SatModel
open Formalism.MainNotions.S GlobalTheory.Count
namespace GlobalTheory.FlagMeas.SatModel
theorem _root_.solution (E : Type) [Field E] [NumberField E] [StarRing E] (M : ℕ) :
    rankFac E (M + 1) = Formalism.HermitianLatticesTheory.massRatioRightSide E (M + 1) *
      (2 * Real.pi ^ (M + 1) / (M.factorial : ℝ) * 2 ^ M) ^ Formalism.HermitianLatticesTheory.fDeg E := by
  have hv : 0 < Formalism.HermitianLatticesTheory.vInv E := by
    unfold Formalism.HermitianLatticesTheory.vInv
    have : (0 : ℝ) < |(discr E : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero E)
    positivity
  unfold rankFac Formalism.HermitianLatticesTheory.massRatioRightSide
  generalize Formalism.HermitianLatticesTheory.vInv E = v at hv
  generalize Formalism.HermitianLatticesTheory.fDeg E = f
  have hπ := Real.pi_pos
  have e1 : ((M.factorial : ℝ) * (v / Real.pi) ^ (M + 1)) * (2 * Real.pi ^ (M + 1) / (M.factorial : ℝ) * 2 ^ M)
      = (2 * v) ^ (M + 1) := by
    have : (M.factorial : ℝ) ≠ 0 := by positivity
    rw [div_pow, mul_pow]; field_simp; ring
  have e2 : (2 * v) ^ ((f : ℝ) * (((M + 1 : ℕ) : ℝ) - 1 / 2)) =
      ((2 * v) ^ (M + 1)) ^ f / Real.sqrt ((2 * v) ^ f) := by
    rw [Real.sqrt_eq_rpow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_sub (by positivity)]
    congr 1; push_cast; ring
  rw [e2, ← e1, mul_pow, Nat.add_sub_cancel]
  ring
end GlobalTheory.FlagMeas.SatModel
