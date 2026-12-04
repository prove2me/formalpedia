-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.TVCrdLoc.gaugeF_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:51:03.794666+00:00
-- url     : https://prove2.me/submissions/25a3a691-6dec-457b-a970-00ee510dc09f

import Definitions.hex_db.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCut
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_2e.hex_81.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRPres
import Definitions.hex_6d.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlgebraSmulCommClassComplex
import Definitions.hex_ca.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapTodaVCrdLoc
import Theorems.hex_c4.hex_21.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdLoc_gaugeF_eq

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
theorem _root_.solution {c : Fin r → ℂ} (hc : c ∈ OmX r) : gaugeF k r c ≠ 0 := by
  rw [gaugeF_eq]
  exact Finset.prod_ne_zero_iff.mpr fun a _ =>
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (hc a)))
end Formalism.FourierDecayAlt.P.CutMP.TVCrdLoc
