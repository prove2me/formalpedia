-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.fockDerO_of_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:21:03.673481+00:00
-- url     : https://prove2.me/submissions/e00565ae-bac2-4f4e-8e12-8fdf4fd73283

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_27.hex_a3.Thm_Formalism_IndefR_Fock_Der_heisFarDRho
import Theorems.hex_f7.hex_7c.Thm_Formalism_IndefR_Fock_Der_omDerFar
import Theorems.hex_72.hex_aa.Thm_Formalism_IndefR_Fock_Der_fockDerO_of_steps
import Theorems.hex_17.hex_bb.Thm_Formalism_IndefR_Fock_DRho_dRhoComm
import Theorems.hex_93.hex_97.Thm_Formalism_IndefR_Fock_DRho_dRhoLin
import Theorems.hex_a3.hex_ae.Thm_Formalism_IndefR_Fock_DRho_thetaDRho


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
theorem _root_.solution {D : D7} (hS : OmSmoothO D) (hDR : OmDerDRho D) (hSk : OmDerSkew D) (hV : VacSchur D) :
    FockDerO D :=
  fockDerO_of_steps (Formalism.IndefR.Fock.DRho.thetaDRho D) (Formalism.IndefR.Fock.DRho.dRhoLin D)
    (Formalism.IndefR.Fock.DRho.dRhoComm D) (heisFarDRho D) hS hDR (omDerFar D) hSk hV
end Formalism.IndefR.Fock.Der
