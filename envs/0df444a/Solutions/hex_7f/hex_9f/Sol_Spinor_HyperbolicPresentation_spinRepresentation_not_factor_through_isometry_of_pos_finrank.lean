-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.spinRepresentation_not_factor_through_isometry_of_pos_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:33:42.131931+00:00
-- url     : https://prove2.me/submissions/4a7d6802-a1b3-4187-a9c9-d62a4962bc1e

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_94.hex_d4.Thm_Spinor_HyperbolicPresentation_exists_quadratic_eq_neg_one
import Theorems.hex_ca.hex_bf.Thm_Spinor_HyperbolicPresentation_spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
import Theorems.hex_c4.hex_5c.Thm_Spinor_spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.spinorModule,
        P.spinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by
  apply spinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
    (K := K) (Q := Q) P
  exact P.exists_quadratic_eq_neg_one hW
end Spinor.HyperbolicPresentation
