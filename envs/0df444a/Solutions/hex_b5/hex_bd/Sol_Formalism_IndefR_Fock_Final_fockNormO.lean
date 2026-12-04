-- Prove2me | solution 1 for Formalism.IndefR.Fock.Final.fockNormO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:11:06.875483+00:00
-- url     : https://prove2.me/submissions/1fd287ac-a210-4853-9edc-739d8f26d97b

import Definitions.hex_18.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjInvOfReal
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Theorems.hex_b4.hex_61.Thm_Formalism_IndefR_Fock_Final_fockNormO_of_drho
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
open Formalism.BasicNotions Formalism.IndefR.Fock.Sk
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Final
namespace Formalism.IndefR.Fock.Final
theorem _root_.solution (D : D7) : FockNormO D :=
  fockNormO_of_drho (Formalism.IndefR.Fock.DRho.thetaDRho D) (Formalism.IndefR.Fock.DRho.dRhoLin D) (Formalism.IndefR.Fock.DRho.dRhoComm D)
end Formalism.IndefR.Fock.Final
