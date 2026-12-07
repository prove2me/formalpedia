-- Prove2me | solution 1 for GlobalTheory.RecTTransport.isRecT_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:57:27.353901+00:00
-- url     : https://prove2.me/submissions/d23e339b-cf3a-4e7d-82c5-90bccd08ec10

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_04.hex_33.Def_CompanionTheory_EightfoldTheory_ZeroLevelTheory_LocalLanglands_Imports
import Definitions.hex_52.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTheRecOfIsRecLit
import Definitions.hex_22.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRingEquivLocalFieldPreservesValuationStatement
import Definitions.hex_4c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportIrrGLBijectiveDegreeCharZeroStatement
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportKeepsCuspidalTwistsCharactersStatement
import Definitions.hex_48.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLanglandsDataTransportLocalFieldIsoStatement
import Definitions.hex_4c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoStatement
import Definitions.hex_a6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoSymmStatement
import Definitions.hex_56.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinMapUniqueTransportPlaceIsoStatement
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsTransport
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportKeepsCuspidalTwistsCharacters
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlobalArtinReciprocityHolds
import Definitions.hex_f1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChevalleyUnits
import Definitions.hex_fe.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceFixedVectorsNeBotTransportStatement
import Definitions.hex_b2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIrrGLTransportAlongFieldIsoStatement
import Definitions.hex_de.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameWeilDeligneUnderIdentityRelationStatement
import Definitions.hex_72.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIsoCompatibleLocalLanglandsTwoStatement
import Definitions.hex_c5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIsoCompatibleLocalLanglandsThreeStatement
import Definitions.hex_da.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIsoCompatibleLocalLanglandsFourStatement
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIsomorphismLocalCompatible
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_aa.hex_9a.Thm_GlobalTheory_LocLanglands_FieldCompat_charZero_compl
import Theorems.hex_11.hex_25.Thm_GlobalTheory_LocLanglands_FieldCompat_repRel_symm
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_25.hex_4e.Thm_GlobalTheory_T_continuous_ringEquiv_localField_preserves_valuation
import Theorems.hex_54.hex_38.Thm_GlobalTheory_T_good_irrGL_transport_along_fieldIso
import Theorems.hex_51.hex_82.Thm_GlobalTheory_T_place_iso_compatible_local_langlands_four
import Theorems.hex_61.hex_79.Thm_GlobalTheory_T_place_iso_compatible_local_langlands_one
import Theorems.hex_8e.hex_1d.Thm_GlobalTheory_T_place_iso_compatible_local_langlands_three
import Theorems.hex_60.hex_5d.Thm_GlobalTheory_T_place_iso_compatible_local_langlands_two
import Theorems.hex_c4.hex_92.Thm_GlobalTheory_T_place_over_transport_ring_iso_symm
import Theorems.hex_6c.hex_13.Thm_GlobalTheory_T_principalCongruence_fixedVectors_ne_bot_transport
import Theorems.hex_97.hex_4a.Thm_GlobalTheory_T_transportIrrGL_bijective_degree_charZero
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_88.hex_ea.Thm_PI_PrimeLogOverPWork_l5
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.RecTTransport
theorem _root_.solution : ∀ (E E' Ω : Type) [Field E] [NumberField E] [Field E'] [NumberField E'] [Field Ω] [Algebra E Ω] [Algebra E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (w' : HeightOneSpectrum (𝓞 E')) (h : IsPlaceOver A w) (h' : IsPlaceOver A w') (j : E →+* E') (i : w.adicCompletion E ≃+* w'.adicCompletion E'), GlobalTheory.LocLanglands.PlaceIso A w A w' (RingEquiv.refl Ω) j i → ∀ rc : IrrGL (w.adicCompletion E) → WD h, UpperTheory.Zero.LLC.IsRecT h rc → (∃ rc₀ : IrrGL (w'.adicCompletion E') → WD h', UpperTheory.Zero.LLC.IsRecT h' rc₀) → ∃ rc' : IrrGL (w'.adicCompletion E') → WD h', UpperTheory.Zero.LLC.IsRecT h' rc' ∧ ∀ x x', GlobalTheory.LocLanglands.RepRel i x x' → GlobalTheory.LocLanglands.WDRel (RingEquiv.refl Ω) (rc x) (rc' x') := by
  intro E E' Ω _ _ _ _ _ _ _ _ _ A w w' h h' j i P rc hrc hrc₀
  obtain ⟨rc₀, a', ha', -⟩ := hrc₀
  have := FieldCompat.charZero_compl w
  have := FieldCompat.charZero_compl w'
  have hs : Continuous i.symm := (GlobalTheory.T.continuous_ringEquiv_localField_preserves_valuation _ _ i P.cont).1
  obtain ⟨T, hT, -⟩ := GlobalTheory.T.transportIrrGL_bijective_degree_charZero _ _ i P.cont
  obtain ⟨S, hS, -⟩ := GlobalTheory.T.place_over_transport_ring_iso_symm E Ω A w h E' Ω A w' h' (RingEquiv.refl Ω) j i P
  obtain ⟨a, ha, H⟩ := hrc
  have hR : ∀ x x', RepRel i x x' → WDRel (RingEquiv.refl Ω) (rc x) ((fun x' => S (rc (T.symm x'))) x') :=
    fun x x' hx => (hS _ _).2 (by rw [← (hT _ _).1 hx]; exact congrArg (fun z => S (rc z)) (T.symm_apply_apply x).symm)
  have hG : ∀ x x', RepRel i x x' → (UpperTheory.Zero.LLC.Good x ↔ UpperTheory.Zero.LLC.Good x') := fun x x' hx =>
    ⟨GlobalTheory.T.good_irrGL_transport_along_fieldIso _ _ i P.cont x x' hx,
      GlobalTheory.T.good_irrGL_transport_along_fieldIso _ _ i.symm hs x' x (FieldCompat.repRel_symm hx)⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := GlobalTheory.T.place_iso_compatible_local_langlands_three E E' Ω A w w' h h' j i P rc _ hR a ha H a' ha'
  obtain ⟨m1, m2, m3, m4, m5⟩ := GlobalTheory.T.place_iso_compatible_local_langlands_four E E' Ω A w w' h h' j i P rc _ hR hG a ha H a' ha'
  refine ⟨fun x' => S (rc (T.symm x')), ⟨a', ha', ⟨l1, l2, l3, l4, l5, m1, m2, m3, m4, m5, fun x' hg hf => ?_,
    GlobalTheory.T.place_iso_compatible_local_langlands_two E E' Ω A w w' h h' j i P rc _ hR H.type⟩⟩, hR⟩
  have hx : RepRel i (T.symm x') x' := (hT _ _).2 (T.apply_symm_apply x')
  have hx' := FieldCompat.repRel_symm hx
  refine GlobalTheory.T.place_iso_compatible_local_langlands_one E E' Ω A w w' h h' j i P _ _ (hR _ _ hx) (H.depth _ ?_ ?_)
  · exact GlobalTheory.T.good_irrGL_transport_along_fieldIso _ _ i.symm hs _ _ hx' hg
  · exact GlobalTheory.T.principalCongruence_fixedVectors_ne_bot_transport _ _ i.symm hs _ _ hx' hf
end GlobalTheory.RecTTransport
