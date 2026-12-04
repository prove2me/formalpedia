-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.pderiv_CXX_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:22.993348+00:00
-- url     : https://prove2.me/submissions/05b136c6-3665-4b20-b715-720f45c9243c

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_e4.hex_28.Thm_P2M_Formalism_IndefR_Fock_Der_pderiv_X_mul__d90e1bc2ffd0
import Theorems.hex_4e.hex_07.Thm_Formalism_IndefR_Fock_Der_pderiv_CX_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {σ K : Type} [DecidableEq σ] [Fintype K] [DecidableEq K]
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution (a : ℂ) (b b' c : σ) (R : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv c (MvPolynomial.C a * MvPolynomial.X b * MvPolynomial.X b' * R) =
      MvPolynomial.C a * (MvPolynomial.X b * (MvPolynomial.X b' * MvPolynomial.pderiv c R + if b' = c then R else 0) +
        if b = c then MvPolynomial.X b' * R else 0) := by
  rw [mul_assoc (MvPolynomial.C a * MvPolynomial.X b), pderiv_CX_mul, pderiv_X_mul']
end Formalism.IndefR.Fock.Der
