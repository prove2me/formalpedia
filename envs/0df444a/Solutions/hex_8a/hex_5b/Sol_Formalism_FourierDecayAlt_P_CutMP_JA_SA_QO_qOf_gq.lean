-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO.qOf_gq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:26.49173+00:00
-- url     : https://prove2.me/submissions/ffad82a8-301f-42d4-ad3d-3212df250174

import Definitions.hex_56.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairL
import Definitions.hex_e6.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsAgree
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_d1.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLQOf
import Theorems.hex_19.hex_3d.Thm_Formalism_FourierDecayAlt_P_BigCellZetaMinors_cmin_gq
import Theorems.hex_77.hex_d6.Thm_Formalism_FourierDecayAlt_P_BigCellZetaMinors_zeta_gq
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) {q : (Fin r → ℂ) × ℂ} (hq : q ∈ JF.QDom k r Bs.z Bs.z') :
    qOf Bs.z Bs.z' (B.gq Bs q) = q :=
  Prod.ext (funext fun a => Formalism.FourierDecayAlt.P.BigCellZetaMinors.cmin_gq Bs hq a) (Formalism.FourierDecayAlt.P.BigCellZetaMinors.zeta_gq Bs hq)
end Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO
