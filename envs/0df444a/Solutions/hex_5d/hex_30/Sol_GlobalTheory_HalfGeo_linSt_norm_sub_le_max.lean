-- Prove2me | solution 1 for GlobalTheory.HalfGeo.linSt_norm_sub_le_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:44:15.859906+00:00
-- url     : https://prove2.me/submissions/18d3dfbd-cfd0-4839-9104-d19f7160fca0

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_8d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearityResult

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.HalfGeo
namespace GlobalTheory.HalfGeo
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K] (x y : K) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _
end GlobalTheory.HalfGeo
