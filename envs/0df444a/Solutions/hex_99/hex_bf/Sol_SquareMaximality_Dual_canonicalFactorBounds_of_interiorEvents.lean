-- Prove2me | solution 1 for SquareMaximality.Dual.canonicalFactorBounds_of_interiorEvents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:36:19.832953+00:00
-- url     : https://prove2.me/submissions/e5b7f365-32bf-45e7-83ec-276d4055c8b1

import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_b7.hex_1f.Def_SquareMaximality_Multigraph_Incompatible
import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
import Theorems.hex_b7.hex_1a.Thm_SquareMaximality_Dual_CanonicalInteriorEventCertificate_log_factor

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {κ : ℝ} {A : Finset Point} {R S : ℕ}
    (hboundary :
      Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          Boundary.canonicalBoundary R S A) : ℝ) -
        Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
          -κ * (Boundary.canonicalBoundary R S A).card)
    (d : ∀ i, CanonicalInteriorEventCertificate κ A R S i) :
    CanonicalFactorBounds κ A R S where
  boundary := hboundary
  interior i := (d i).log_factor
end SquareMaximality.Dual
