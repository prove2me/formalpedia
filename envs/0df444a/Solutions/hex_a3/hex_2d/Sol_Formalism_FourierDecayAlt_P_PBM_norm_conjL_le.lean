-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.norm_conjL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:16:10.32986+00:00
-- url     : https://prove2.me/submissions/59270b15-325c-4590-acf9-c7bed3d5b8ce

import Definitions.hex_3e.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiCStarMul
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_07.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
import Theorems.hex_0d.hex_e8.Thm_Formalism_FourierDecayAlt_P_PBM_conjL_apply
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_27.hex_c2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_inv
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_67.hex_81.Thm_P2M_PI_MirrorSection__uw_inv_20d23c57ffe1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (S : B.RealPlaceData k r Wp Wq) (h h' : Mt k r) (hh : Matrix.of h ∈ UWset k r S.z)
    (hh' : Matrix.of h' ∈ UWset k r S.z') (X : Wq →L[ℂ] Wp) : ‖conjL S h h' X‖ ≤ ‖X‖ := by
  rw [conjL_apply]
  have h1 : ‖S.π (Matrix.of h)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [S.π_unitary _ hh v, one_mul]
  have hi : (Matrix.of h')⁻¹ ∈ UWset k r S.z' := WeylGroupFacts.uw_inv hh'
  have h2 : ‖S.π' (Matrix.of h')⁻¹‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [S.π'_unitary _ hi v, one_mul]
  calc ‖(S.π (Matrix.of h)).comp (X.comp (S.π' (Matrix.of h')⁻¹))‖
      ≤ ‖S.π (Matrix.of h)‖ * (‖X‖ * ‖S.π' (Matrix.of h')⁻¹‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖X‖ * 1) := by gcongr
    _ = ‖X‖ := by ring
end Formalism.FourierDecayAlt.P.PBM
