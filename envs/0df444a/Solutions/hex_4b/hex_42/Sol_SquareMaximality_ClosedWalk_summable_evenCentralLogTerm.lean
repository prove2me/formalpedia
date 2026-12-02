-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.summable_evenCentralLogTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:13:09.330507+00:00
-- url     : https://prove2.me/submissions/43ab17c5-036b-46bd-889a-e6b50938fef9

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Theorems.hex_00.hex_c7.Thm_SquareMaximality_ClosedWalk_summable_boundaryCentralCoeff
section
namespace SquareMaximality
namespace ClosedWalk
open Filter Finset
open scoped Topology
private lemma boundaryCentralCoeff_odd_eq_evenCentralLogTerm (a : ℕ) :
    boundaryCentralCoeff (2 * a + 1) = evenCentralLogTerm a := by
  have harg₁ : 2 * (2 * a + 2) = 4 * (a + 1) := by omega
  have harg₂ : 2 * a + 2 = 2 * (a + 1) := by omega
  dsimp [boundaryCentralCoeff, centralRatio, evenCentralLogTerm]
  rw [Nat.centralBinom_eq_two_mul_choose, harg₁, harg₂]
  push_cast
  field_simp
  ring
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
open SquareMaximality
open SquareMaximality.ClosedWalk
open Filter Finset
open scoped Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution : Summable evenCentralLogTerm := by
  have h : Summable (fun a : ℕ ↦ boundaryCentralCoeff (2 * a + 1)) :=
    summable_boundaryCentralCoeff.comp_injective (fun _ _ h ↦ by omega)
  have heq : (fun a : ℕ ↦ boundaryCentralCoeff (2 * a + 1)) = evenCentralLogTerm := by
    funext a
    exact boundaryCentralCoeff_odd_eq_evenCentralLogTerm a
  rwa [heq] at h
end SquareMaximality.ClosedWalk
