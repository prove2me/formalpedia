-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Wd4.det2
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T21:52:16.602098+00:00
-- url     : https://prove2.me/submissions/d26bbe73-16f6-45cf-bcf5-941ebc293707

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_96.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondEmbedMulFirstEmbedApply
import Definitions.hex_2c.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QEFirstMulSecondEqSwap
import Theorems.hex_6c.hex_1f.Thm_Formalism_FourierDecayAlt_P_Wd4_J_QE
import Theorems.hex_bb.hex_21.Thm_Formalism_FourierDecayAlt_P_Wd4_PE_J_QE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd4
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.W
variable {K B : Type} [Field K] [Ring B] [Algebra K B]
variable {e : Fin 2 → Fin 2 → B}
namespace Formalism.FourierDecayAlt.P.Wd4
theorem _root_.solution (he : MU e) (D : K) :
    (D • (1 : M2 B) - PE e) * YangianSpanCharacter.T.J B * ((D + 1) • (1 : M2 B) - QE e) =
      ((D + 1) * (D - 1)) • YangianSpanCharacter.T.J B := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
    PE_J_QE he, J_QE he]
  module
end Formalism.FourierDecayAlt.P.Wd4
