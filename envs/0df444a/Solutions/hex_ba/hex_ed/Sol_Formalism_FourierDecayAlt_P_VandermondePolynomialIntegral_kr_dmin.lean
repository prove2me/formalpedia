-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral.kr_dmin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:03:05.011255+00:00
-- url     : https://prove2.me/submissions/da5180aa-8879-4ee8-be61-669cd2651983

import Definitions.hex_5e.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixRightTranslate
import Definitions.hex_e9.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVSplit
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_b0.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingCompactSupport
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_ab.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CharacterStabilizerEqOne
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_3d.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBG_ae_inR
import Theorems.hex_43.hex_be.Thm_Formalism_FourierDecayAlt_P_PBG_dmin_pR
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
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
theorem _root_.solution [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Bs : B.RealPlaceData k r Wp Wq) (H : B.Mat k r → (Wq →L[ℂ] Wp)) (l : Fin (r + 2)) (x : B.Mat k r) :
    PBG.Kr Bs (fun g => (Dmin k r Bs.z Bs.z' g l)⁻¹ • H g) x = (Dmin k r Bs.z Bs.z' x l)⁻¹ • PBG.Kr Bs H x := by
  unfold PBG.Kr
  rw [← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [PBG.ae_inR Bs] with ξ hξ
  show star (psi k r Bs.z' cStd (Matrix.of ξ.2)) • ((Dmin k r Bs.z Bs.z' (x * Matrix.of ξ.2 * Matrix.of ξ.1) l)⁻¹ •
      H (x * Matrix.of ξ.2 * Matrix.of ξ.1)).comp (Bs.π' (Matrix.of ξ.1)⁻¹) =
    (Dmin k r Bs.z Bs.z' x l)⁻¹ • (star (psi k r Bs.z' cStd (Matrix.of ξ.2)) •
      (H (x * Matrix.of ξ.2 * Matrix.of ξ.1)).comp (Bs.π' (Matrix.of ξ.1)⁻¹))
  rw [PBG.dmin_pR Bs hξ x l, ContinuousLinearMap.smul_comp, smul_comm]
end Formalism.FourierDecayAlt.P.VandermondePolynomialIntegral
