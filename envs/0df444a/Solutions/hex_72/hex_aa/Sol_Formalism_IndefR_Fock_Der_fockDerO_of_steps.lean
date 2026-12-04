-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.fockDerO_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:17:28.929609+00:00
-- url     : https://prove2.me/submissions/76c9ee90-f5cd-4778-af28-79d5a72585d9

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_cf.hex_7b.Thm_Formalism_IndefR_Fock_Der_fockDerO_of
import Theorems.hex_b0.hex_cc.Thm_Formalism_IndefR_Fock_Der_fCoordFacts
import Theorems.hex_1d.hex_09.Thm_Formalism_IndefR_Fock_Der_quadCommPol
import Theorems.hex_c5.hex_24.Thm_Formalism_IndefR_Fock_Der_dRhoPoly_of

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
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution {D : D7} (hT : ThetaDRho D) (hL : DRhoLin D) (hC : DRhoComm D) (hH : HeisFarDRho D)
    (hS : OmSmoothO D) (hDR : OmDerDRho D) (hFar : OmDerFar D) (hSk : OmDerSkew D) (hV : VacSchur D) :
    FockDerO D :=
  fockDerO_of hT hL hC quadCommPol fCoordFacts (dRhoPoly_of hT hL hC) hH hS hDR hFar hSk hV
end Formalism.IndefR.Fock.Der
