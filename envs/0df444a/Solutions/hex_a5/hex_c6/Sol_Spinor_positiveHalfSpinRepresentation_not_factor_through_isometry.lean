-- Prove2me | solution 1 for Spinor.positiveHalfSpinRepresentation_not_factor_through_isometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:37:40.239281+00:00
-- url     : https://prove2.me/submissions/7ace93e4-25ec-4e31-8758-b8ee3d0c01a9

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_8d.hex_28.Thm_Spinor_HyperbolicPresentation_positiveChiralSpinRepresentation_not_factor_through_isometry_of_pos_finrank

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (hW : 0 < Q.wittIndex) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K (positiveHalfSpinorModule (K := K) Q),
        positiveHalfSpinRepresentation (K := K) Q hQ hsplit =
          ρ.comp (spinIsometryRepresentation (Q := Q)) := by
  have hW' : 0 < Module.finrank K (splitWittPresentation (K := K) Q hQ hsplit).W := by
    change 0 < Module.finrank K Q.wittSubspace
    rwa [Q.finrank_wittSubspace]
  exact HyperbolicPresentation.positiveChiralSpinRepresentation_not_factor_through_isometry_of_pos_finrank
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
    hW'
end Spinor
