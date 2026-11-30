-- Prove2me | solution 1 for GlobalTheory.UnitaryCoords.conjTranspose_mul_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:23:27.855385+00:00
-- url     : https://prove2.me/submissions/15558fb2-6618-4c03-bb8c-985940fc6c4d

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_97.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJLieCoordsConjLinear
import Theorems.hex_81.hex_b3.Thm_P2M_GlobalTheory_UnitaryCoords_uMat_mul_inv__a6434ecefd71

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.UnitaryCoords
open Formalism.REAL
namespace GlobalTheory.UnitaryCoords
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (a : UJ ε) :
    (uMat a)ᴴ * Jm ε = Jm ε * uMat a⁻¹ := by
  have h : (uMat a)ᴴ * Jm ε * uMat a = Jm ε := a.2
  calc (uMat a)ᴴ * Jm ε = (uMat a)ᴴ * Jm ε * (uMat a * uMat a⁻¹) := by
        rw [uMat_mul_inv', Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h]
end GlobalTheory.UnitaryCoords
