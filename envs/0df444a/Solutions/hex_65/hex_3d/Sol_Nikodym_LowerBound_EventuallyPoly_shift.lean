-- Prove2me | solution 1 for Nikodym.LowerBound.EventuallyPoly.shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:31:18.493217+00:00
-- url     : https://prove2.me/submissions/e82edea3-d5ca-43ff-aa73-05b9e3ca6260

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly
namespace Nikodym.LowerBound.EventuallyPoly
theorem _root_.solution {h : ℕ → ℚ} (hh : EventuallyPoly h) (e : ℕ) :
    EventuallyPoly (fun t ↦ h (t - e)) := by
  obtain ⟨p, hp⟩ := hh
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  refine ⟨p.comp (X - C (e : ℚ)), ?_⟩
  filter_upwards [eventually_ge_atTop (N + e)] with t ht
  rw [eval_comp, eval_sub, eval_X, eval_C, ← Nat.cast_sub (by omega), hN _ (by omega)]
end Nikodym.LowerBound.EventuallyPoly
