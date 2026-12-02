-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.psi_rnAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:27:09.356142+00:00
-- url     : https://prove2.me/submissions/d27d071c-3b69-4f59-8d2f-64708f636bc6

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_e2.hex_6d.Thm_Formalism_FourierDecayAlt_P_PBM_embG_conj_Rn
import Theorems.hex_c0.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBM_psi_conj_UW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (z0 : Fin (2 * ρ + k + 1) → ℂ) (c : ℂ) (y : B.Mat k ρ) (hy : y ∈ UWset k ρ z0)
    (x : U.RC k j ρ) :
    psi k (j + ρ) (liftVec k j ρ z0) c (U.Rn k j ρ (rnAct y⁻¹ x)) = psi k (j + ρ) (liftVec k j ρ z0) c (U.Rn k j ρ x) := by
  have hE : U.embG k j ρ y ∈ UWset k (j + ρ) (liftVec k j ρ z0) := by
    rw [← lev_eq_embG]; exact lev_UW j ρ z0 y hy
  rw [← embG_conj_Rn y hy.1 x, psi_conj_UW _ c _ hE]
end Formalism.FourierDecayAlt.P.PBM
