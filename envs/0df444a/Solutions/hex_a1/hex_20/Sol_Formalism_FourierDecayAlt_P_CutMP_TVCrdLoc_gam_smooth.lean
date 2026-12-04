-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.TVCrdLoc.gam_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:43:24.010596+00:00
-- url     : https://prove2.me/submissions/d573df9e-253f-4060-917d-b7829ca24f98

import Definitions.hex_db.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCut
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_2e.hex_81.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRPres
import Definitions.hex_6d.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlgebraSmulCommClassComplex
import Definitions.hex_ca.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdLoc
import Theorems.hex_58.hex_1b.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_pow
import Theorems.hex_77.hex_5c.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_pow
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_pow
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TVCrdLoc
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.TVCrdLoc
theorem _root_.solution (a : Fin r) : ContDiffOn ℝ ∞ (gam k r a) (OmX r) := by
  intro x hx
  have h1 : ContDiffAt ℝ ∞ (fun c : Fin r → ℂ => ‖c a‖) x :=
    (contDiffAt_norm ℝ (hx a)).comp x
      (ContinuousLinearMap.proj a : (Fin r → ℂ) →L[ℝ] ℂ).contDiff.contDiffAt
  have h2 := Complex.ofRealCLM.contDiff.contDiffAt.comp x (h1.pow (Mdim k r a - 1))
  exact h2.contDiffWithinAt
end Formalism.FourierDecayAlt.P.CutMP.TVCrdLoc
