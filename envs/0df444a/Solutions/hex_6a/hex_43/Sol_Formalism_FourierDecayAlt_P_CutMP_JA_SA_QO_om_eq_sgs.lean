-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO.om_eq_sgs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:20:04.377232+00:00
-- url     : https://prove2.me/submissions/14a0ff89-da49-47ee-8e44-a21773e35ec0

import Definitions.hex_56.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairL
import Definitions.hex_e6.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsAgree
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_d1.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLQOf
import Theorems.hex_03.hex_76.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_QO_qOf_sgs
import Theorems.hex_8a.hex_5b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_QO_qOf_gq
import Theorems.hex_54.hex_2e.Thm_Formalism_FourierDecayAlt_P_psiOnto_true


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
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) {g : B.Mat k r} (hg : g ∈ JF.Om k r Bs.z Bs.z') :
    ∃ p, Bs.inSS p ∧ qOf Bs.z Bs.z' g ∈ JF.QDom k r Bs.z Bs.z' ∧ g = B.sgs p (B.gq Bs (qOf Bs.z Bs.z' g)) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := Formalism.FourierDecayAlt.P.psiOnto_true k r Wp Wq Bs g hg
  rw [qOf_sgs Bs hp, qOf_gq Bs hq]
  exact ⟨p, hp, hq, rfl⟩
end Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO
