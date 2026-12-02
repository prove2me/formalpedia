-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.tsum_evenCentralLogTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:48.323358+00:00
-- url     : https://prove2.me/submissions/b79ce4ec-3000-4d0e-b2ce-a240283f626c

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Theorems.hex_c7.hex_14.Thm_SquareMaximality_ClosedWalk_tsum_boundaryCentralCoeff_odd_log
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
theorem _root_.solution :
    (∑' a : ℕ, evenCentralLogTerm a) = Real.log (4 / (1 + Real.sqrt 2)) := by
  rw [← tsum_boundaryCentralCoeff_odd_log]
  apply tsum_congr
  exact fun a ↦ (boundaryCentralCoeff_odd_eq_evenCentralLogTerm a).symm
end SquareMaximality.ClosedWalk
