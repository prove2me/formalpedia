-- Prove2me | solution 1 for GlobalTheory.ThA.TorusElt.aT_fvec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:19:48.713621+00:00
-- url     : https://prove2.me/submissions/bdc6da89-2c02-4950-86c4-2a9fdcefa1d4

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
import Theorems.hex_9f.hex_ff.Thm_GlobalTheory_ThA_TorusElt_aT_eq
import Theorems.hex_48.hex_be.Thm_GlobalTheory_ThA_TorusElt_dg_mid
import Theorems.hex_aa.hex_9e.Thm_GlobalTheory_ThA_TorusElt_dg_eI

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
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (b : Fin (r + 1)) :
    aT k r α *ᵥ fvec k r z b = α ^ (r - b.val) • fvec k r z b := by
  funext i
  have hb0 := b.isLt
  rw [aT_eq, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  unfold fvec
  split_ifs with hb
  · by_cases hi : i = eI k r ⟨b.val, hb⟩
    · rw [hi, dg_eI]
    · rw [bvec, Pi.single_eq_of_ne hi, mul_zero, mul_zero]
  · have h0 : r - b.val = 0 := by omega
    rw [h0, pow_zero, one_mul]
    by_cases hi : i.val < r ∨ r + k < i.val
    · rw [hz i hi, mul_zero]
    · rw [dg_mid i (by omega) (by omega), one_mul]
end GlobalTheory.ThA.TorusElt
