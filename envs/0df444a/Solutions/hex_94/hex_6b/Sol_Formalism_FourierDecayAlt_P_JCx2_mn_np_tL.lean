-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx2.mn_np_tL
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T19:01:24.948654+00:00
-- url     : https://prove2.me/submissions/f760f9ab-dd13-4758-905a-b262a41595e7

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
import Theorems.hex_95.hex_a3.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_np_qminorOp
import Theorems.hex_23.hex_c0.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_np_EH
import Theorems.hex_57.hex_c4.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_np_chatL
import Theorems.hex_49.hex_4c.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_np_chat2L
import Theorems.hex_ed.hex_79.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_good_const
import Theorems.hex_1e.hex_73.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_good_inv
import Theorems.hex_d6.hex_16.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_good_herm
import Theorems.hex_09.hex_88.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_neg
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
open Matrix
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] {Bs : RealPlaceData k r Wp Wq} {ε : ℝ}
theorem solution (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ) (a b : Fin 2) :
    mnNP Bs ε (Q.tL k r z z' 0 Y a b) := by
  fin_cases a <;> fin_cases b <;> simp only [Q.tL]
  · intro F hF
    exact mn_np_qminorOp mn_np_EH (Q.posL k r 0) (Q.posL k r 0) (Q.uC k r 0 Y) F hF
  · intro F hF
    exact mn_nice_neg (mn_np_chatL mn_np_EH (Q.posL k r 0) (Q.uC k r 0 Y - 1)
      (fun _ => Q.xv k r z' 0) (Q.ybv k r z 0)
      (fun j => mn_good_const (Q.xv k r z' 0 j))
      (fun j => mn_good_herm (bvec (Q.posL k r 0 j)) (fvec k r z 0)) F hF)
  · intro F hF
    exact mn_nice_neg (mn_np_chatL mn_np_EH (Q.posL k r 0) (Q.uC k r 0 Y)
      (Q.yv k r z 0) (fun _ => Q.xbv k r z' 0)
      (fun j => mn_good_inv (fvec k r z 0) (Q.posL k r 0 j))
      (fun j => mn_good_const (Q.xbv k r z' 0 j)) F hF)
  · intro F hF
    exact mn_nice_neg (mn_np_chat2L mn_np_EH (Q.posL k r 0) (Q.uC k r 0 Y - 1)
      (Q.yv k r z 0) (fun _ => Q.xv k r z' 0) (Q.ybv k r z 0) (fun _ => Q.xbv k r z' 0)
      (fun j => mn_good_inv (fvec k r z 0) (Q.posL k r 0 j))
      (fun j => mn_good_const (Q.xv k r z' 0 j))
      (fun j => mn_good_herm (bvec (Q.posL k r 0 j)) (fvec k r z 0))
      (fun j => mn_good_const (Q.xbv k r z' 0 j)) F hF)
