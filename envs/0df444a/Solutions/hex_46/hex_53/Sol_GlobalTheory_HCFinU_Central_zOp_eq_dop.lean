-- Prove2me | solution 1 for GlobalTheory.HCFinU.Central.zOp_eq_dop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:51:10.874207+00:00
-- url     : https://prove2.me/submissions/ca6886b4-bfc8-4097-9c18-fc766554b102

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_ae.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DopEqSum
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_98.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmMulRightOfIsCMExt
import Definitions.hex_cd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActionIterateMatchesDifferential
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_HCFinU_Central_gelf_eq
import Theorems.hex_7d.hex_70.Thm_GlobalTheory_HCFinU_Central_gelfG_right
import Theorems.hex_4b.hex_b1.Thm_GlobalTheory_HCFinU_Central_byWords_gelfG
import Theorems.hex_25.hex_74.Thm_GlobalTheory_HCFinU_Central_iota_apply
import Theorems.hex_76.hex_57.Thm_GlobalTheory_HCFinU_Central_iota_conj
import Theorems.hex_b2.hex_81.Thm_GlobalTheory_HCFinU_Central_isRealLine_line
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_83.hex_a8.Thm_GlobalTheory_Dec_slice_apply
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_f3.hex_de.Thm_GlobalTheory_Mem_RealTranslate_gelf_eq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fa.hex_f9.Thm_GlobalTheory_UAut_DopComp_dop_dop
import Theorems.hex_9d.hex_1a.Thm_GlobalTheory_UAut_IsCentral_zero
import Theorems.hex_00.hex_e8.Thm_GlobalTheory_UAut_isSm_mul_right_of_isCMExt
import Theorems.hex_c9.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_iota_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HCFinU GlobalTheory.HCFinU.Central
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.SmoothForms GlobalTheory.Dec
open scoped ContDiff
open GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.AdBridge
open GlobalTheory.Orb (archMat)
open scoped TensorProduct
variable (I : AutInst)
namespace GlobalTheory.HCFinU.Central
theorem _root_.solution : ∀ (I : Formalism.MainNotions.S.AutInst) (s : I.E →ₐ[I.F] I.E) (hs : s = I.cm.sig) (v : InfinitePlace I.F) (m : ℕ),
    ∃ z : List (ℝ → GlobalTheory.AdelicU.GAd s I.J) →₀ ℂ, GlobalTheory.UAut.IsCentral s I.J z ∧
      ∀ (N : ℕ) (φ : GlobalTheory.AdelicU.GAd s I.J → ℂ), GlobalTheory.UAut.IsSm s I.J φ →
        (GlobalTheory.Dec.zOp I v m)^[N] (fun x => φ (GlobalTheory.HCFinU.bridgeS I s hs x)) =
          fun x => (GlobalTheory.UAut.dop z)^[N] φ (GlobalTheory.HCFinU.bridgeS I s hs x) := by
  intro I s hs v m
  subst hs
  obtain ⟨z, hz, e⟩ := byWords_gelfG (iota I I.cm.sig rfl v) (fun X hX => isRealLine_line I v hX) m
  have hcm : IsCMExt I.F I.E I.cm.sig := ⟨I.cm.totReal, I.cm.cmUnram.1, I.cm.deg2, I.cm.cmUnram.2.1⟩
  refine ⟨z, ⟨hz, fun f hf a _ g => ?_⟩, fun N => ?_⟩
  · obtain ⟨b, rfl⟩ := (bridgeS I I.cm.sig rfl).surjective a
    rw [← e f hf, ← e _ (GlobalTheory.UAut.isSm_mul_right_of_isCMExt _ _ hcm f _ hf)]
    exact congrFun (gelfG_right _ (iota_conj I _ rfl v b) m fun r Y hY g =>
      hf r (fun i => line _ (Y i)) (fun i => isRealLine_line I v (hY i)) g) g
  · induction N with
    | zero => exact fun _ _ => rfl
    | succ N ih =>
      intro φ hφ
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        ← ih _ (GlobalTheory.UAut.DopComp.dop_dop _ _ φ hφ z z hz hz).1]
      congr 1
      funext x
      rw [← e φ hφ]
      exact gelf_eq _ (fun h => by rw [slice_apply, map_mul, iota_apply]) m
end GlobalTheory.HCFinU.Central
