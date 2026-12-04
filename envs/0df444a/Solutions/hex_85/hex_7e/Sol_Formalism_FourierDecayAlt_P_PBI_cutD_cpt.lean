-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.cutD_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:58:23.59639+00:00
-- url     : https://prove2.me/submissions/15f51c1e-4bd0-4772-86cc-d2053a8754e6

import Definitions.hex_df.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbHeadTopOf
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_4b.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsCompactCutoffCoefficient
import Theorems.hex_75.hex_0f.Thm_Formalism_FourierDecayAlt_P_PBI_cutD_ne
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_d3.hex_b3.Thm_Formalism_FourierDecayAlt_P_JCx1_contDiff_Dmin
import Theorems.hex_6b.hex_50.Thm_Formalism_FourierDecayAlt_P_ListSumInequalities_ckOn_rsmul
import Theorems.hex_29.hex_43.Thm_Formalism_FourierDecayAlt_P_MinorPolynomials_ckOn_rsmul
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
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
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (Bs : B.RealPlaceData P.k P.r Wp Wq) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : KB.CptCoef Bs F) : KB.CptCoef Bs (cutD Bs χ F) := by
  obtain ⟨hck, ⟨R, hR⟩, ε, hε, hεG⟩ := hF
  have hb : ContDiff ℝ ∞ (fun g : B.Mat P.k P.r => χ (Dmin P.k P.r Bs.z Bs.z' g ⟨P.r, by omega⟩)) :=
    hχ.comp (Formalism.FourierDecayAlt.P.JCx1.contDiff_Dmin Bs.z Bs.z' _)
  refine ⟨Formalism.FourierDecayAlt.P.MinorPolynomials.ckOn_rsmul hb hck, ⟨R, fun g hg hne => hR g hg (cutD_ne hne).1⟩, ε, hε,
    fun g hg hne => hεG g hg (cutD_ne hne).1⟩
end Formalism.FourierDecayAlt.P.PBI
