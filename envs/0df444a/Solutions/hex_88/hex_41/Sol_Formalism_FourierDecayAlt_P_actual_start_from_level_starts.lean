-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.actual_start_from_level_starts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:43:31.963055+00:00
-- url     : https://prove2.me/submissions/7b24baa1-79c0-4a17-911c-5ca598ca3e58

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx8_Dp_dom
import Theorems.hex_35.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx8_isStart_pair
import Theorems.hex_a2.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx8_slice_FF
import Theorems.hex_09.hex_f8.Thm_Formalism_FourierDecayAlt_P_Qx8_rad_ext
import Theorems.hex_f3.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx8_t_comp
import Theorems.hex_02.hex_b2.Thm_Formalism_FourierDecayAlt_P_Qx8_qC_star
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx8
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Q.ActualStartFromLevels := by
  intro hR hDet hT Wp Wq _ _ _ _ _ _ P z z' π π' hP X
  obtain ⟨hOK, hz, hz', -, -, -, -⟩ := id hP
  have hdom := Dp_dom P.k P.r z z'
  have key := isStart_pair (V := RadSp P.k P.r z z' π π') X.t (M.qC P) (qC_star P) ?_ ?_ ?_
  · exact key
  · intro u v a b c d
    apply LinearMap.ext
    intro Φ
    apply rad_ext
    intro x hx
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_smul, Submodule.coe_sub,
      Pi.smul_apply, Pi.sub_apply]
    rw [t_comp hT, t_comp hT, t_comp hT, t_comp hT]
    exact hR P.k P.r (Fin.last P.r) Wp Wq z z' π π' _ hz hz' hdom _ (slice_FF hz hz' Φ.2 hx.1) x.2
      ⟨hx.2.1, hx.2.2⟩ u v a b c d
    all_goals exact hx
  · intro Y c d
    apply LinearMap.ext
    intro Φ
    apply rad_ext
    intro x hx
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_smul, Submodule.coe_sub,
      Pi.smul_apply, Pi.sub_apply, Module.End.one_apply]
    rw [t_comp hT, t_comp hT]
    exact (hDet Wp Wq P z z' π π' _ hP hdom _ (slice_FF hz hz' Φ.2 hx.1) x.2 ⟨hx.2.1, hx.2.2⟩ Y c d).1
    all_goals exact hx
  · intro Y c d
    apply LinearMap.ext
    intro Φ
    apply rad_ext
    intro x hx
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_smul, Submodule.coe_sub,
      Pi.smul_apply, Pi.sub_apply, Module.End.one_apply]
    rw [t_comp hT, t_comp hT]
    exact (hDet Wp Wq P z z' π π' _ hP hdom _ (slice_FF hz hz' Φ.2 hx.1) x.2 ⟨hx.2.1, hx.2.2⟩ Y c d).2
    all_goals exact hx
end Formalism.FourierDecayAlt.P
