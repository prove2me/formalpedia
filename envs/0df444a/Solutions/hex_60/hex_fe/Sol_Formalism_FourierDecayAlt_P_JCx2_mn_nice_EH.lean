-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx2.mn_nice_EH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:03:54.110763+00:00
-- url     : https://prove2.me/submissions/3db8ecc4-72c0-4629-91bb-51092d4d00b8

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_c4.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZinvBound
import Definitions.hex_89.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SplLen
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_44.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOrbitSet
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_ba.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNormalization
import Definitions.hex_eb.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliUnderIntegral
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_21.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFiniteClass
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Theorems.hex_e1.hex_73.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_add
import Theorems.hex_37.hex_3f.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_smul
import Theorems.hex_1c.hex_19.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_RdV
import Theorems.hex_b2.hex_03.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hpart1_lie
import Theorems.hex_d1.hex_09.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hpart2_lie
import Theorems.hex_90.hex_d6.Thm_Formalism_FourierDecayAlt_P_Qx2_hpart1_lie
import Theorems.hex_3f.hex_88.Thm_Formalism_FourierDecayAlt_P_Qx2_hpart2_lie
import Theorems.hex_1a.hex_6b.Thm_QmCapCommW_hpart1_lie
import Theorems.hex_b2.hex_9b.Thm_QmCapCommW_hpart2_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {Bs : RealPlaceData k r Wp Wq} {ε : ℝ}
namespace Formalism.FourierDecayAlt.P.JCx2
theorem _root_.solution (a b : Fin (2 * r + k + 1)) {F : Mat k r → (Wq →L[ℂ] Wp)} (hF : JC.NiceCoef Bs ε F) :
    JC.NiceCoef Bs ε (Q.EH k r a b F) :=
  mn_nice_add (mn_nice_RdV (Formalism.FourierDecayAlt.P.Qx2.hpart1_lie (k := k) (r := r) (Matrix.single a b 1)) hF)
    (mn_nice_smul Complex.I (mn_nice_RdV (Formalism.FourierDecayAlt.P.Qx2.hpart2_lie (k := k) (r := r) (Matrix.single a b 1)) hF))
end Formalism.FourierDecayAlt.P.JCx2
