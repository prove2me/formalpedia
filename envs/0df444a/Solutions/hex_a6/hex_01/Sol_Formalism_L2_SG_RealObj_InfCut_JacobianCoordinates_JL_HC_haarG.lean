-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.HC.haarG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:55:20.540208+00:00
-- url     : https://prove2.me/submissions/cc3b07b7-1d2b-425c-9f1b-2ffbd71d1981

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_5a.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UpMatZero
import Definitions.hex_ed.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SigmaFiniteOfFcG
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_f8.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IsClosedSLoc
import Theorems.hex_c6.hex_e6.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_HC_isUnit_det_of
import Theorems.hex_9b.hex_69.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_HC_psiP_eq
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_c7.hex_dc.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_haar_map
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_53.hex_a1.Thm_Formalism_QuantumDeterminants_uHConj
import Theorems.hex_ca.hex_71.Thm_Formalism_REAL_uJEmb
import Theorems.hex_76.hex_b9.Thm_Formalism_REAL_unimodular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Topology
open scoped ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.HC
variable {k r : ℕ}
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.HC
theorem _root_.solution (ε : Fin (2 * r + k + 1) → Bool) (P : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hH : Pᴴ * Formalism.REAL.Jm ε * P = Formalism.QuantumDeterminants.Hpk k r) :
    Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) ((Formalism.REAL.muG ε).map (psiP P)) := by
  have hP := isUnit_det_of ε P hH
  have h := Formalism.FourierDecayAlt.P.HaarUniquenessConjugation.haar_map (ε := ε) Formalism.REAL.uJEmb Formalism.REAL.unimodular Formalism.QuantumDeterminants.uHConj hP hH
  rw [psiP_eq]
  haveI : IsFiniteMeasureOnCompacts ((Formalism.REAL.muG ε).map (Formalism.FourierDecayAlt.P.HaarUniquenessConjugation.phi ε P)) := ⟨h.finite_compact⟩
  exact ⟨inferInstance, h.ne_zero, h.conc, h.left⟩
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.HC
