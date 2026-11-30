-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.scalar_transfer_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:21:08.067376+00:00
-- url     : https://prove2.me/submissions/47f591d2-ca8d-43cb-9b4a-ce2ff69592f0

import Definitions.hex_94.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddScal
import Definitions.hex_64.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatPolyOK
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_1c.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddScalBound
import Theorems.hex_76.hex_34.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_scal_bound_of_ubl
import Theorems.hex_21.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ckOn_phiR
import Theorems.hex_5d.hex_33.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ckOn_phiD
import Theorems.hex_d5.hex_09.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_phiR_le
import Theorems.hex_77.hex_fe.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_phiD_le
import Theorems.hex_54.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ubl_phiR
import Theorems.hex_b7.hex_23.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ubl_phiD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution : JAScalBound := by
  refine ⟨2, by norm_num, ?_⟩
  intro k r Wp Wq _ _ _ _ D Bg hBg
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  refine ⟨⟨ckOn_phiR D, fun ε hε m => ?_⟩, ⟨ckOn_phiD D, fun ε hε m => ?_⟩⟩
  · exact scal_bound_of_ubl D _ r (r + 1) Bg (by push_cast; linarith) ε (phiR_le D hε)
      (fun n => ubl_phiR D hε n) m
  · exact scal_bound_of_ubl D _ (r + 1) (r + 1) Bg (by push_cast; linarith) ε (phiD_le D ε)
      (fun n => ubl_phiD D hε n) m
end Formalism.FourierDecayAlt.P.CutMP.JA
