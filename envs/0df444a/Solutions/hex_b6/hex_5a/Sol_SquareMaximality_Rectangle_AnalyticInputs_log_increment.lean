-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.log_increment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:25.616159+00:00
-- url     : https://prove2.me/submissions/6a78e10f-d661-4194-9dc4-9bbe6f296cad

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)
namespace SquareMaximality.Rectangle.AnalyticInputs
theorem _root_.solution {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    Real.log (tauRect a (t + 1) : ℝ) - Real.log (tauRect a t : ℝ) =
      h.C a + h.residual a t := by
  rw [h.matrixTreeLog ha (by omega : 0 < t + 1),
    h.rectangularProductLog ha (by omega : 0 < t + 1),
    h.matrixTreeLog ha ht, h.rectangularProductLog ha ht]
  exact h.hyperbolicIncrement ha ht
end SquareMaximality.Rectangle.AnalyticInputs
