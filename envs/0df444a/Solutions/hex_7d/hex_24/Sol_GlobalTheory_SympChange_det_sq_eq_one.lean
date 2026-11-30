-- Prove2me | solution 1 for GlobalTheory.SympChange.det_sq_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:42.286476+00:00
-- url     : https://prove2.me/submissions/3ecd70c3-80e5-4c94-ad9d-5aeea07cc894

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSymplecticPreimageEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.SympChange
namespace GlobalTheory.SympChange
theorem _root_.solution {g : ℕ} (γ : Sp g) : γ.mat.det ^ 2 = 1 := by
  unfold Sp.mat
  rw [SymplecticGroup.det_eq_one γ.2]; norm_num
end GlobalTheory.SympChange
