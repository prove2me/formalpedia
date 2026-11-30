-- Prove2me | solution 1 for GlobalTheory.norm_le_one_of_isIntegral_int_ultrametric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:25:45.105708+00:00
-- url     : https://prove2.me/submissions/6c9178ff-491b-4a95-833e-09028e6e2a95

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombination

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {C : Type*} [NormedField C] [IsUltrametricDist C] {x : C} (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have h := (Valuation.integer.integers (NormedField.valuation (K := C))).isIntegral_iff_v_le_one (x := x)
  have h2 : IsIntegral (NormedField.valuation (K := C)).integer x := hx.tower_top
  have h3 := h.1 h2
  rw [NormedField.valuation_apply] at h3
  exact_mod_cast h3
end GlobalTheory
