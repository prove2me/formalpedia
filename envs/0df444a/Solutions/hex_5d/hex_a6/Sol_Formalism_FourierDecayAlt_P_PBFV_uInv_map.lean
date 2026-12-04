-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBFV.uInv_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:15:34.557875+00:00
-- url     : https://prove2.me/submissions/22c1a4ee-07da-408b-ad77-e3c8f3d276ed

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Definitions.hex_78.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVstep
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_40.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVrad
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBFV
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.PBFV
theorem _root_.solution {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] (T : X →ₗ[ℂ] Y) (s : ℂ) :
    ∀ (w : List C.Letter) (x : Ix (Fin w.length) → X) (e : Ix (Fin w.length)),
      T (KB.uInv s w x e) = KB.uInv s w (fun e => T (x e)) e
  | [], x, e => rfl
  | l :: w, x, e => by
    unfold KB.uInv
    split_ifs
    · exact solution T s w _ _
    · rw [map_add, map_smul, solution T s w, solution T s w]
    · rw [map_add, map_smul, solution T s w, solution T s w]
end Formalism.FourierDecayAlt.P.PBFV
