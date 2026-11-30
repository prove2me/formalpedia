-- Prove2me | solution 1 for GlobalTheory.ThA.TorusElt.aT_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:19:46.043254+00:00
-- url     : https://prove2.me/submissions/c7f8218a-4eb5-48fc-998a-a3f0be3c8203

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
import Theorems.hex_9f.hex_ff.Thm_GlobalTheory_ThA_TorusElt_aT_eq
import Theorems.hex_48.hex_be.Thm_GlobalTheory_ThA_TorusElt_dg_mid
import Theorems.hex_94.hex_62.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusElt
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {α : ℂ}
namespace GlobalTheory.ThA.TorusElt
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {h : B.Mat k r} (hh : h ∈ UWset k r z) :
    aT k r α * h = h * aT k r α := by
  have hb := WeylGroupFacts.uw_block hh
  rw [aT_eq]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hj : j.val < r ∨ r + k < j.val
  · rw [hb.1 i j hj]
    split_ifs with hij
    · rw [hij, mul_one, one_mul]
    · rw [mul_zero, zero_mul]
  · by_cases hi : i.val < r ∨ r + k < i.val
    · rw [hb.2 i j hi]
      split_ifs with hij
      · rw [hij, mul_one, one_mul]
      · rw [mul_zero, zero_mul]
    · rw [dg_mid i (by omega) (by omega), dg_mid j (by omega) (by omega), one_mul, mul_one]
end GlobalTheory.ThA.TorusElt
