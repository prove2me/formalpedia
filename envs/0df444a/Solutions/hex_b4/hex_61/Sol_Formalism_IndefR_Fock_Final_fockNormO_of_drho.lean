-- Prove2me | solution 1 for Formalism.IndefR.Fock.Final.fockNormO_of_drho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:14:52.376363+00:00
-- url     : https://prove2.me/submissions/dc479073-37cc-4e48-9827-94aa2aa538dd

import Definitions.hex_18.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjInvOfReal
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Theorems.hex_f3.hex_86.Thm_Formalism_IndefR_Fock_Final_ccrTheta_of_drho
import Theorems.hex_cb.hex_6c.Thm_Formalism_IndefR_Fock_Alg_fockNormAbs
import Theorems.hex_55.hex_0e.Thm_Formalism_IndefR_Fock_Norm_fockNormO_of
import Theorems.hex_42.hex_99.Thm_Formalism_IndefR_Fock_Skew_dRhoSkew_of
import Theorems.hex_f1.hex_1e.Thm_Formalism_IndefR_Fock_Skew_thetaIntO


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
theorem _root_.solution {D : D7} (hT : ThetaDRho D) (hL : DRhoLin D) (hC : DRhoComm D) : FockNormO D :=
  Formalism.IndefR.Fock.Norm.fockNormO_of (ccrTheta_of_drho hT hL hC) Formalism.IndefR.Fock.Alg.fockNormAbs
    (Formalism.IndefR.Fock.Skew.dRhoSkew_of D hT) (Formalism.IndefR.Fock.Skew.thetaIntO D) hT
end Formalism.IndefR.Fock.Final
