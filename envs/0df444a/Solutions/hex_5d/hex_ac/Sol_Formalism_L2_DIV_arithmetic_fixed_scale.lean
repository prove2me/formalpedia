-- Prove2me | solution 1 for Formalism.L2.DIV.arithmetic_fixed_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T06:07:44.790482+00:00
-- url     : https://prove2.me/submissions/da1ef0de-d5c8-42b0-84e4-8bd9d0850eb2

import Mathlib
import Definitions.hex_e3.hex_b3.Def_Formalism_LocalToGlobal_Divisibility_NumericScaleExponentEqExtended
import Definitions.hex_d1.hex_90.Def_Formalism_LocalToGlobal_Divisibility_TwistedPlaceEtaSumLeExtended
import Definitions.hex_a0.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEightAlt
import Definitions.hex_59.hex_67.Def_Formalism_LocalToGlobal_Divisibility_SmallTies
import Definitions.hex_22.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_VwResChar
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_38.hex_bf.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LwPNonneg
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_29.hex_d8.Def_Formalism_LocalToGlobal_Divisibility_EigenvalueSumLeClosedOf
import Theorems.hex_c4.hex_2c.Thm_Formalism_L2_DIV_closedScale3_fix
import Theorems.hex_74.hex_e4.Thm_Formalism_L2_DIV_levelSix_fixed_eq
import Theorems.hex_09.hex_f5.Thm_Formalism_L2_DIV_arithAt_scale3
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_6a.hex_e5.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_dg
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_64.hex_91.Thm_GZeroLogBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (A3 : FamIn3 K G Pl0 I0 Ty T m) (s : ℕ) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G)
    (ψ1 : P1 →* Kˣ) (Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs))
    (Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)) (Nd : NumDatum) (eJz : A3.fam3.base3.J ≃ Fin Nd.R.m) (Nc : ℝ)
    (cf : ConvFace A3.fam3.base3) (C CH : ℝ) (eJ : A3.fam3.base3.J ≃ Fin Nd.R.m) (δ : Code Nd) (Tl : ℕ)
    (lam0 C0 ce Ch Sw C1 : ℝ) (H : Nd.NumFacts δ Nc lam0 C0 ce Ch Sw C1)
    (Pk : IndefPkgR A3.fam3.amb3 (Formalism.IndefR.Cx.faceOf3 A3 P0 ψ0 P1 ψ1 Dc Sp (ZscFix3 A3 P0 ψ0 Nd eJz Nc Ch)) cf C CH)
    (bd : Fin m → ℝ) (dg : ℕ) (hC0 : 0 ≤ C) (h28 : 28 ≤ C0) (hG : Real.log (Fintype.card G) ≤ lam0)
    (c13 cG cD : ℝ) (hbd : ∀ j, bd j ≤ c13 * Nd.unitE Nc)
    (hLam : lam0 + Real.log (s : ℝ) ≤ cG * ((Nd.R.m : ℝ) * Nd.unitE Nc))
    (hdg : Real.log (dg : ℝ) + Real.log (s : ℝ) ≤ cD * Nd.unitE Nc) (hce : C + cG + C + (c13 + cD) + 1 ≤ ce)
    (B : ℝ)
    (hB : boundBR Pk.core (lgDef (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H) s) 1 (etaSumBound bd dg s) ≤ B)
    (hg : 24 * (Nd.R.f : ℝ) * (Nd.R.r : ℝ) * QOfR B ((ZscFix3 A3 P0 ψ0 Nd eJz Nc Ch Pk.Zs).num C CH) ≤
      ((min (Nd.g 0) (Nd.g 1) : ℕ) : ℝ)) :
    ArithAt A3 s P0 ψ0 P1 ψ1 Dc Sp (ZscFix3 A3 P0 ψ0 Nd eJz Nc Ch) cf C CH Pk
      (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H) bd dg :=
  arithAt_scale3 A3 s P0 ψ0 P1 ψ1 Dc Sp Nd eJz Nc _ (closedScale3_fix A3 P0 ψ0 Nd eJz Nc Ch) cf C CH Pk eJ δ Tl
    lam0 C0 ce Ch Sw C1 H bd dg (fun j => le_of_eq (levelSix_fixed_eq A3 P0 ψ0 Nd eJz Nc Ch Pk.Zs C j).symm) hC0 h28 hG
    c13 cG cD hbd hLam hdg hce B hB hg
end Formalism.L2.DIV
