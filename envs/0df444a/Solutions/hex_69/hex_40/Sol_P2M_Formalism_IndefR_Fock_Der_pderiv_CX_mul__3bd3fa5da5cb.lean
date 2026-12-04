-- Prove2me | solution 1 for P2M_Formalism_IndefR_Fock_Der_pderiv_CX_mul__3bd3fa5da5cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:18.391884+00:00
-- url     : https://prove2.me/submissions/71103cf9-9c25-42fe-9c6c-8c4407f1069f

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_e4.hex_28.Thm_P2M_Formalism_IndefR_Fock_Der_pderiv_X_mul__d90e1bc2ffd0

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
theorem _root_.solution (a : ℂ) (b c : σ) (R : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv c (MvPolynomial.C a * MvPolynomial.X b * R) =
      MvPolynomial.C a * (MvPolynomial.X b * MvPolynomial.pderiv c R + if b = c then R else 0) := by
  rw [mul_assoc, MvPolynomial.pderiv_C_mul, pderiv_X_mul']
end Formalism.IndefR.Fock.Der
