-- Prove2me | solution 1 for Gleason.cos_arg_div_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:33:06.395207+00:00
-- url     : https://prove2.me/submissions/a47722dd-1e8f-4ea1-81a2-d837be17cb88

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron

set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
namespace Gleason
theorem _root_.solution (u : ℂ) {n : ℕ} (hn : 3 ≤ n) : 0 < Real.cos (Complex.arg u / n) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have habs := Complex.abs_arg_le_pi u
  have hpi := Real.pi_pos
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    have := (abs_le.mp habs).1
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    have := (abs_le.mp habs).2
    nlinarith
end Gleason
