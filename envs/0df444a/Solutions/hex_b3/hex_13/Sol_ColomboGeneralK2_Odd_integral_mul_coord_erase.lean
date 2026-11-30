-- Prove2me | solution 1 for ColomboGeneralK2.Odd.integral_mul_coord_erase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:46.599873+00:00
-- url     : https://prove2.me/submissions/454f60b1-3750-4132-b679-a82d67bf4b07

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X] (mu : Measure X)
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} (h : Fin (n + 1))
    [SigmaFinite mu]
    (f : X → Real) (g : (Fin n → X) → Real) :
    (∫ t : Fin (n + 1) → X,
        f (t h) * g (fun q ↦ t (h.succAbove q))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ mu)) =
      (∫ x, f x ∂mu) *
        ∫ y : Fin n → X, g y ∂(Measure.pi fun _ : Fin n ↦ mu) := by
  calc
    _ = ∫ z : X × (Fin n → X), f z.1 * g z.2
        ∂(mu.prod (Measure.pi fun _ : Fin n ↦ mu)) := by
      rw [← (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ mu) h).integral_comp']
      rfl
    _ = _ := integral_prod_mul f g
end ColomboGeneralK2.Odd
