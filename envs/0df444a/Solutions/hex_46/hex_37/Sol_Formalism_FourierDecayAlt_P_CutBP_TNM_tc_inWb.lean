-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TNM.tc_inWb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:54:28.721587+00:00
-- url     : https://prove2.me/submissions/1151db15-c638-4a80-950d-e2756de35870

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Theorems.hex_18.hex_2e.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_m0_mulVec_mem_orthogonal
import Theorems.hex_9b.hex_ec.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_uw_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TNM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : B.Mat k r → (W →L[ℂ] W)}
namespace Formalism.FourierDecayAlt.P.CutBP.TNM
theorem _root_.solution {g : B.Mat k r} (hg : g ∈ UWset k r z) {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) :
    inWb k r (g *ᵥ w) := by
  obtain ⟨hU, hme, hms, -⟩ := P.Dx2.VV.uw_parts hg
  exact P.Dx2.DF.m0_mulVec_mem_orthogonal g hU hme hms hw
end Formalism.FourierDecayAlt.P.CutBP.TNM
