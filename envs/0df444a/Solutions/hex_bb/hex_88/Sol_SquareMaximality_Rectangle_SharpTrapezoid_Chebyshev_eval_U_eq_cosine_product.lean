-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.Chebyshev.eval_U_eq_cosine_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:07:30.826565+00:00
-- url     : https://prove2.me/submissions/7dc0bc57-fc33-428a-95f1-04dc04858d56

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
open SquareMaximality.Rectangle.SharpTrapezoid.Chebyshev
open Polynomial Polynomial.Chebyshev
namespace SquareMaximality.Rectangle.SharpTrapezoid.Chebyshev
theorem _root_.solution (n : ℕ) (x : ℝ) :
    (U ℝ n).eval x =
      2 ^ n * ∏ k ∈ Finset.range n,
        (x - Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))) := by
  let root : ℕ → ℝ := fun k =>
    Real.cos (((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
  have hinj : Set.InjOn root (Finset.range n) := by
    exact (Finset.range n).nodup_map_iff_injOn.mp
      (Polynomial.Chebyshev.roots_U_real_nodup n)
  have hcard : (U ℝ n).roots.card = (U ℝ n).natDegree := by
    rw [Polynomial.Chebyshev.natDegree_U_natCast,
      Polynomial.Chebyshev.roots_U_real]
    change (Finset.image root (Finset.range n)).card = n
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact hinj
  have hsplit : (U ℝ n).Splits := Polynomial.splits_iff_card_roots.mpr hcard
  have heval := hsplit.eval_eq_prod_roots x
  rw [Polynomial.Chebyshev.leadingCoeff_U_natCast,
    Polynomial.Chebyshev.roots_U_real] at heval
  change (U ℝ n).eval x = 2 ^ n * ∏ k ∈ Finset.range n, (x - root k)
  rw [heval]
  change 2 ^ n * ∏ y ∈ Finset.image root (Finset.range n), (x - y) = _
  congr 1
  rw [Finset.prod_image]
  exact hinj
end SquareMaximality.Rectangle.SharpTrapezoid.Chebyshev
