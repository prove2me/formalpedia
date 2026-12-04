-- Prove2me | solution 1 for GlobalTheory.CartanBound.cq_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:09:36.688123+00:00
-- url     : https://prove2.me/submissions/fd1daf67-9865-4395-bce9-506b691707e4

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_af.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBounded
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.CartanBound
open Matrix
namespace GlobalTheory.CartanBound
theorem _root_.solution {n : ℕ} (M θ : Matrix (Fin n) (Fin n) ℂ) : Continuous (cq M θ) := by
  unfold cq
  exact Complex.continuous_re.comp ((continuous_const.matrix_mulVec continuous_id).dotProduct
    (continuous_const.matrix_mulVec continuous_star))
end GlobalTheory.CartanBound
