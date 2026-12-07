-- Prove2me | solution 1 for GlobalTheory.ChainEquiv.act_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:45.411274+00:00
-- url     : https://prove2.me/submissions/cecf859f-2e4a-447a-882d-0f9d1c31023c

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_86.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftTranslateOfKernelFixed
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_bb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKORatLeftAndEigenRight
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_79.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FundamentalDomainSetIntegralMulRight
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChainStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastStepVectorLiftPairFlagLevelCharactersStatement
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Theorems.hex_4d.hex_2e.Thm_GlobalTheory_ChainEquiv_lifts_chain
import Theorems.hex_74.hex_63.Thm_GlobalTheory_ChainEquiv_parLev_of_rank
import Theorems.hex_6b.hex_80.Thm_GlobalTheory_ChainEquiv_rank_zero_le
import Theorems.hex_20.hex_c9.Thm_GlobalTheory_ChainEquiv_levChi_zero
import Theorems.hex_82.hex_f3.Thm_GlobalTheory_ChainEquiv_hasType_of_mem
import Theorems.hex_68.hex_6a.Thm_Formalism_IndefR_Lev_level_action_spec
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_6d.hex_d6.Thm_GlobalTheory_HeckeParts_SphAt_full
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainEquiv
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks]
  [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
variable {R}
namespace GlobalTheory.ChainEquiv
theorem _root_.solution (h : R.toLevCh.Is A.μ0) (t : T0) (g0 : G0 R.Pg D.R.r) (U U' : R.CC t 0) (hU : Rel R t g0 0 U U')
    (v : SmT (R.MY 0)) :
    (U' : SmT (R.MY 0) →ₗ[ℂ] (GA D (Yc D 0) → ℂ)) v =
      actL _ (R.βY 0) (R.dat0 R.triv) g0 ((U : SmT (R.MY 0) →ₗ[ℂ] (GA D (Yc D 0) → ℂ)) v) := by
  obtain ⟨k, hk⟩ := lifts_chain R.toLevCh _ h t 0 (by have := D.R.two_le_m; omega) g0
  have hk0 : IsLevelLift (Yc D 0) (R.βY 0) (R.dat0 R.triv) g0 k :=
    ⟨hk.1, parLev_of_rank _ (R.datYt t 0 R.triv) (R.dat0 R.triv) rank_zero_le rfl rfl rfl hk.2.1, hk.2.2⟩
  funext z
  have h1 := level_action_spec (L := R.dat0 R.triv) (hasType_of_mem t U v) ⟨k, hk0⟩ k hk0 z
  have h2 : levChi _ (R.βY 0) (flagL (R.datYt t 0 R.triv)) k = levChi _ (R.βY 0) (flagL (R.dat0 R.triv)) k :=
    levChi_zero R.toLevCh t (LevelP.full _ _ _) k
  rw [hU k hk v z, h2]
  exact h1.symm
end GlobalTheory.ChainEquiv
