-- Prove2me | solution 1 for GlobalTheory.ThA.TorusElt.aT_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:48:16.104142+00:00
-- url     : https://prove2.me/submissions/2eac8225-91ba-48b7-8527-0b83a0fb487e

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
import Theorems.hex_9f.hex_ff.Thm_GlobalTheory_ThA_TorusElt_aT_eq
import Theorems.hex_dd.hex_1f.Thm_GlobalTheory_ThA_TorusElt_dg_ne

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
theorem _root_.solution (hα : α ≠ 0) : (aT k r α)⁻¹ = Matrix.diagonal (fun i => (dg k r α i)⁻¹) := by
  rw [aT_eq]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (dg_ne hα i)
end GlobalTheory.ThA.TorusElt
