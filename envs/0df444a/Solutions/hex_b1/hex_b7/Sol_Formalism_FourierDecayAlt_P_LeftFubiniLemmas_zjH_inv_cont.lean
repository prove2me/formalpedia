-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.zjH_inv_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:22:35.67256+00:00
-- url     : https://prove2.me/submissions/989e03c0-0a72-45ef-bdc1-cd152e5dba57

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Theorems.hex_47.hex_0d.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_zjH_cont
import Theorems.hex_fb.hex_eb.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_zjH_det
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_05.hex_be.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_const_smul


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (Z : G.Mat 0) :
    Continuous (fun η : U.XiH p 0 σ => (U.ZjH σ d η Z)ᴴ⁻¹) := by
  have e : (fun η : U.XiH p 0 σ => (U.ZjH σ d η Z)ᴴ⁻¹) =
      fun η => Ring.inverse (star (U.hMat σ d).det) • ((U.ZjH σ d η Z)ᴴ).adjugate := by
    funext η
    rw [Matrix.inv_def, Matrix.det_conjTranspose, zjH_det]
  rw [e]
  exact Continuous.const_smul (c := Ring.inverse (star (U.hMat σ d).det)) ((zjH_cont σ d Z).matrix_conjTranspose.matrix_adjugate)
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
