-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas.ldV_post
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:56.415508+00:00
-- url     : https://prove2.me/submissions/a8125d99-0f30-48a6-9293-c1f2e45bb559

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_e8.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PartialBesselSmoothCompactSupport
import Theorems.hex_2a.hex_3d.Thm_Formalism_FourierDecayAlt_P_PartialBesselLeftWordLemmas_postL_apply
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_b1.hex_cd.Thm_Formalism_FourierDecayAlt_P_PBN_JA_postL_apply
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_3a.hex_0e.Thm_Formalism_FourierDecayAlt_P_SandwichRhoAction_deriv_comp_of_leftInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B4
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
theorem _root_.solution {P Q : Wp →L[ℂ] Wp} (hQP : Q.comp P = 1) (X : Mat k r) (f : Mat k r → (Wq →L[ℂ] Wp))
    (g : Mat k r) : LdV X (fun y => P.comp (f y)) g = P.comp (LdV X f g) := by
  show deriv (fun s : ℝ => postL P (f (NormedSpace.exp (-((s : ℂ) • X)) * g))) 0 =
    postL P (deriv (fun s : ℝ => f (NormedSpace.exp (-((s : ℂ) • X)) * g)) 0)
  refine Formalism.FourierDecayAlt.P.SandwichRhoAction.deriv_comp_of_leftInv (postL P) (postL Q) (fun A => ?_) _ 0
  rw [postL_apply, postL_apply, ← ContinuousLinearMap.comp_assoc, hQP]
  rfl
end Formalism.FourierDecayAlt.P.PartialBesselLeftWordLemmas
