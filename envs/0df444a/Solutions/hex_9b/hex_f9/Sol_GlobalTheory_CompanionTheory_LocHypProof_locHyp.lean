-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocHypProof.locHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:39:13.766915+00:00
-- url     : https://prove2.me/submissions/a41565ae-b1f5-45b6-8ccd-6c4795be5b34

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_01.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGoodReductionStatement
import Definitions.hex_3e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitAlmostEverywhereFactsStatement
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_e2.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalConditionsOfEquivStatement
import Definitions.hex_0e.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitConditionsOfEquivStatement
import Definitions.hex_d6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerIndexNeZeroStatement
import Definitions.hex_10.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedDoubleCosetsStatement
import Definitions.hex_a2.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartLeStatement
import Definitions.hex_d5.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartInProdStatement
import Definitions.hex_28.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonsplitPlacePairEquivStatement
import Definitions.hex_4d.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairLocalAuxiliaryStatementStatement
import Definitions.hex_4c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairInvolutionContinuousStatement
import Definitions.hex_5f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalElementIntegralAlmostAllStatement
import Definitions.hex_c6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyOfSectionPlacesStatement
import Definitions.hex_2e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionMeetsAbovePlaceStatement
import Definitions.hex_b6.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCharpolySeparableOfEllipticStatement
import Definitions.hex_c4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceLocalElementStatement
import Definitions.hex_3d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHypothesesHold
import Theorems.hex_bc.hex_02.Thm_GlobalTheory_CompanionTheory_LocHypProof_rat_mem
import Theorems.hex_1c.hex_1d.Thm_GlobalTheory_CompanionTheory_LocHypProof_cofinite_sec
import Theorems.hex_7c.hex_66.Thm_GlobalTheory_CompanionTheory_LocHypProof_exists_above
import Theorems.hex_77.hex_f6.Thm_GlobalTheory_CompanionTheory_LocHypProof_test_facts
import Theorems.hex_9f.hex_04.Thm_GlobalTheory_CompanionTheory_LocHypProof_locConds_inert
import Theorems.hex_7c.hex_21.Thm_GlobalTheory_CompanionTheory_LocHypProof_locConds_split
import Theorems.hex_f9.hex_e7.Thm_GlobalTheory_CompanionTheory_LocHypProof_unitConds_inert
import Theorems.hex_d4.hex_b9.Thm_GlobalTheory_CompanionTheory_LocHypProof_unitConds_split
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_c0.hex_e1.Thm_GlobalTheory_T_unit_almost_everywhere_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHypProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.LocHypProof
theorem _root_.solution : PositivityTheory.Rg.BcB.G8.Fin.LocHyp := by
  intro hC E _ _ _ hU a b S hS φ₁ φ₂ h₁ h₂ δ₁ δ₂ he₁ he₂
  have hloc : ∀ v : PlF E, LocConds (thv a b v) (Kv a b v) (pv a b v (ratF E a δ₁, ratF E b δ₂)) (fv S φ₁ φ₂ v) := by
    intro v
    obtain ⟨w, hw⟩ := exists_above E S hS v
    by_cases hs : IsSplitAt w.1
    · exact locConds_split hC hU hS h₁ h₂ δ₁ δ₂ he₁ he₂ v w hw hs
    · exact locConds_inert hC hU hS h₁ δ₁ δ₂ he₁ he₂ v w hw hs
  have hunit : ∀ᶠ v : PlF E in cofinite,
      UnitConds (thv a b v) (Kv a b v) (pv a b v (ratF E a δ₁, ratF E b δ₂)) (fv S φ₁ φ₂ v) := by
    refine cofinite_sec E S hS _ ?_
    have hinj : Tendsto (Subtype.val : {w : Pl E // w ∈ S} → Pl E) cofinite cofinite :=
      Function.Injective.tendsto_cofinite Subtype.val_injective
    obtain ⟨-, -, -, -, t₁⟩ := test_facts h₁
    obtain ⟨-, -, -, -, t₂⟩ := test_facts h₂
    have c₁ := rat_mem E a δ₁
    have c₂ := rat_mem E b δ₂
    have c₃ := rat_mem E a (GeneralLinearGroup.map (IsCMField.complexConj E).toRingEquiv.toRingHom δ₁)
    have c₄ := rat_mem E b (GeneralLinearGroup.map (IsCMField.complexConj E).toRingEquiv.toRingHom δ₂)
    filter_upwards [hinj.eventually t₁, hinj.eventually t₂, hinj.eventually c₁, hinj.eventually c₂, hinj.eventually c₃,
      hinj.eventually c₄, GlobalTheory.T.unit_almost_everywhere_facts E hU a b S hS δ₁ δ₂ he₁ he₂] with w r₁ r₂ m₁ m₂ m₃ m₄ hy
    have hy' := hy _ rfl
    by_cases hs : IsSplitAt w.1
    · exact unitConds_split hC hS δ₁ δ₂ _ ⟨w.1, rfl⟩ w.2 hs r₁ r₂ ⟨m₁, m₂⟩ ⟨m₃, m₄⟩ hy'.2
    · exact unitConds_inert hC hS δ₁ δ₂ _ ⟨w.1, rfl⟩ w.2 hs r₁ hy'
  exact ⟨fun v => (hloc v).1, fun v y => (hloc v).2.1 y, fun v => (hloc v).2.2.1, fun v y => (hloc v).2.2.2 y, hunit⟩
end GlobalTheory.CompanionTheory.LocHypProof
