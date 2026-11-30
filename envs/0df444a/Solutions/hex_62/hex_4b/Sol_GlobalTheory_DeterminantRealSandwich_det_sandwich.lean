-- Prove2me | solution 1 for GlobalTheory.DeterminantRealSandwich.det_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:49:38.508796+00:00
-- url     : https://prove2.me/submissions/4c4b796a-7560-4818-8248-3dae7a5e6e51

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
import Definitions.hex_c9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetRealSandwich
import Theorems.hex_58.hex_14.Thm_GlobalTheory_DeterminantRealSandwich_det_rowAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DeterminantRealSandwich
open Matrix
namespace GlobalTheory.DeterminantRealSandwich
theorem _root_.solution {j : ℕ} (A B : Matrix (Fin j) (Fin j) ℂ) :
    LinearMap.det (sandwich A B) = B.det ^ j * A.det ^ j := by
  unfold sandwich
  rw [LinearMap.det_comp, LinearMap.det_conj, det_rowAct, det_rowAct, Matrix.det_transpose]
end GlobalTheory.DeterminantRealSandwich
