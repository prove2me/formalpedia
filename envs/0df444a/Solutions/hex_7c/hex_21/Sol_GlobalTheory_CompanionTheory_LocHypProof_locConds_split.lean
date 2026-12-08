-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocHypProof.locConds_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:40:50.799834+00:00
-- url     : https://prove2.me/submissions/4fae3dc8-b358-4add-bca5-9447bf2ee77e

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
import Theorems.hex_e1.hex_b2.Thm_GlobalTheory_CompanionTheory_LocHypProof_transport_loc
import Theorems.hex_1d.hex_1b.Thm_GlobalTheory_CompanionTheory_LocHypProof_split_iso
import Theorems.hex_1a.hex_34.Thm_GlobalTheory_CompanionTheory_LocHypProof_sg_facts
import Theorems.hex_b7.hex_72.Thm_GlobalTheory_CompanionTheory_LocHypProof_sep_locEl
import Theorems.hex_50.hex_ab.Thm_GlobalTheory_CompanionTheory_LocHypProof_norm_split
import Theorems.hex_07.hex_8d.Thm_GlobalTheory_CompanionTheory_LocHypProof_fv_eq
import Theorems.hex_77.hex_f6.Thm_GlobalTheory_CompanionTheory_LocHypProof_test_facts
import Theorems.hex_84.hex_62.Thm_GlobalTheory_CompanionTheory_LocHypProof_split_all
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_4a.hex_48.Thm_GlobalTheory_CompanionTheory_LocInert_fv_eq
import Theorems.hex_97.hex_21.Thm_GlobalTheory_CompanionTheory_SplitIso_split_iso
import Theorems.hex_09.hex_22.Thm_GlobalTheory_CompanionTheory_TwistOrbit_isOpen_isCompact_pair_integral_points
import Theorems.hex_48.hex_7b.Thm_GlobalTheory_CompanionTheory_TwistOrbit_locSupp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_d7.hex_a1.Thm_GlobalTheory_T_local_good_reduction
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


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
theorem _root_.solution (hC : CjEx) (hU : Unr E) {S : Set (Pl E)} (hS : IsSection S)
    {φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ} (h₁ : IsTestP φ₁) (h₂ : IsTestP φ₂) (δ₁ : GL (Fin a) E) (δ₂ : GL (Fin b) E)
    (he₁ : polE δ₁ ∈ Ell E a) (he₂ : polE δ₂ ∈ Ell E b) (v : PlF E) (w : Above v) (hw : w.1 ∈ S) (hs : IsSplitAt w.1) :
    LocConds (thv a b v) (Kv a b v) (pv a b v (ratF E a δ₁, ratF E b δ₂)) (fv S φ₁ φ₂ v) := by
  obtain ⟨e, he, hθ, hK, hr⟩ := split_iso hC E a b v w hs
  obtain ⟨hσc, hσ, hσK⟩ := sg_facts E a b w.1
  refine transport_loc e _ (swTw (sgP a b w.1)) _ ((K2 a b w.1).prod (K2 a b w.1)) _ _
    (fun y => φ₁ w.1 y.1 * φ₂ w.1 (sgP a b w.1 y.2)) hθ hK (fun x => ?_) ?_
  · rw [fv_eq hS φ₁ φ₂ v w hw, if_pos hs, ← he, ← he, hθ]
    rfl
  obtain ⟨K₁, hKo₁, -, hH₁, -⟩ := test_facts h₁
  obtain ⟨K₂, hKo₂, -, hH₂, -⟩ := test_facts h₂
  obtain ⟨hKo, hKc⟩ := GlobalTheory.CompanionTheory.TwistOrbit.isOpen_isCompact_pair_integral_points (E := E) a b w.1
  rw [hr]
  have hN : (ratW a w.1 δ₁, ratW b w.1 δ₂) * sgP a b w.1 (ratW a w.1 (GeneralLinearGroup.map (IsCMField.complexConj E).toRingEquiv.toRingHom δ₁),
    ratW b w.1 (GeneralLinearGroup.map (IsCMField.complexConj E).toRingEquiv.toRingHom δ₂)) = (locEl a w.1 δ₁, locEl b w.1 δ₂) :=
    Prod.ext (norm_split E a w.1 δ₁ hs) (norm_split E b w.1 δ₂ hs)
  have s₁ := sep_locEl hC E a w.1 δ₁ he₁
  have s₂ := sep_locEl hC E b w.1 δ₂ he₂
  have hG := GlobalTheory.T.local_good_reduction E hU a b w.1 (locEl a w.1 δ₁, locEl b w.1 δ₂) s₁ s₂
  have hL := (GlobalTheory.CompanionTheory.TwistOrbit.locSupp E hU a b w.1 (locEl a w.1 δ₁, locEl b w.1 δ₂) s₁ s₂).1
  have hid : (thL a w.1).prodMap (thL b w.1) = MonoidHom.id _ := by
    have e₁ : thL a w.1 = MonoidHom.id _ := by rw [thL, if_pos hs]
    have e₂ : thL b w.1 = MonoidHom.id _ := by rw [thL, if_pos hs]
    rw [e₁, e₂]
    rfl
  rw [hid, ← hN] at hG hL
  exact split_all _ _ (K₁ w.1) (K₂ w.1) _ _ _ _ hσc hσ hσK hKo hKc (hKo₁ _) (hKo₂ _) (hH₁ _) (hH₂ _) hG hL
end GlobalTheory.CompanionTheory.LocHypProof
