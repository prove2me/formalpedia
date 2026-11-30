-- Prove2me | solution 1 for LateralTheory.DivDb.TorusPtPf.E_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:34.491979+00:00
-- url     : https://prove2.me/submissions/24c97ec1-f81d-48b7-b10c-4a89be3b30e4

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_19.hex_46.Def_Development_EtaleCohomology_DivisorCycles_TorusPtPf
import Theorems.hex_a0.hex_b2.Thm_LateralTheory_DivDb_TorusPtPf_coeff_E

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TorusPtPf
open LateralTheory.DivDb
variable {C : Type} [Field C] [CharZero C]
namespace LateralTheory.DivDb.TorusPtPf
theorem _root_.solution (a b c : C) (h : E a - PowerSeries.C b * E c = 0) : b = 1 ∧ a = c := by
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [map_sub, PowerSeries.coeff_C_mul, coeff_E, map_zero] at h0 h1
  simp at h0 h1
  have hb : b = 1 := by linear_combination -h0
  refine ⟨hb, ?_⟩
  rw [hb] at h1
  linear_combination h1
end LateralTheory.DivDb.TorusPtPf
