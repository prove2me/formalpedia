-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx6.PC.isPoly_upper_left_entry
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T07:02:00.710544+00:00
-- url     : https://prove2.me/submissions/515f14e8-d84c-49c1-89c3-3c5789b4a5f6

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_04.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MultiplicationOpHom
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EulerZetaGammaInvIdentity
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Theorems.hex_9b.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_const
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_e9.hex_87.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_const
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e0.hex_41.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_kap
import Theorems.hex_ff.hex_c7.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPolyS_wC
import Theorems.hex_9b.hex_45.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_xA
import Theorems.hex_27.hex_a4.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_l0A
import Theorems.hex_5e.hex_f4.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_m0A
import Theorems.hex_0d.hex_ab.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_S21
import Theorems.hex_97.hex_d6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_S12
import Theorems.hex_00.hex_6d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_isPoly_quartic_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx6 Formalism.FourierDecayAlt.P.Mx6.PC
open Matrix Finset Polynomial Formalism.FourierDecayAlt.M Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W
noncomputable section
variable (P : Par)
namespace Formalism.FourierDecayAlt.P.Mx6.PC
theorem _root_.solution : IsPoly fun Y => t11 P Y :=
  (((((IsPoly.const _).mul (isPoly_kap P (isPolyS_wC P))).add
    ((((IsPoly.const _).mul (isPoly_xA P)).mul (isPoly_m0A P)).mul (isPoly_l0A P))).add
    ((((IsPoly.const _).mul (isPoly_m0A P)).mul (IsPoly.const _)).mul (isPoly_S21 P))).add
    ((isPoly_S12 P).mul (isPoly_l0A P))).add ((IsPoly.const _).mul (isPoly_quartic_sum P))
end Formalism.FourierDecayAlt.P.Mx6.PC
