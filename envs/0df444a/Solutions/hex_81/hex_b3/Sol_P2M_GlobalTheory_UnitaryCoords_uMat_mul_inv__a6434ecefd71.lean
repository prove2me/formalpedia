-- Prove2me | solution 1 for P2M_GlobalTheory_UnitaryCoords_uMat_mul_inv__a6434ecefd71
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:13:22.150126+00:00
-- url     : https://prove2.me/submissions/57d4807a-b544-44c7-aa0b-c8389bec7330

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_97.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryJLieCoordsConjLinear
import Theorems.hex_aa.hex_71.Thm_P2M_GlobalTheory_UnitaryCoords_uMat_mul__85a23a60ddc3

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
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (a : UJ ε) : uMat a * uMat a⁻¹ = 1 := by
  rw [← uMat_mul', mul_inv_cancel]; rfl
end GlobalTheory.UnitaryCoords
