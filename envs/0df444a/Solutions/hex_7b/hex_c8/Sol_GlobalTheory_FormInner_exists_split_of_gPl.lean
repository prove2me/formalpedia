-- Prove2me | solution 1 for GlobalTheory.FormInner.exists_split_of_gPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:11:39.238648+00:00
-- url     : https://prove2.me/submissions/bad8641e-6025-4dce-ba8e-166679049936

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeAleph0SmoothIrreducibleUnitaryAdelic
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSplitPlaceEqFixedTypePrimePlace
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOrIsConjPlaceOfOverSplitPlace
import Definitions.hex_3d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitOfGPl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b2.hex_87.Thm_GlobalTheory_SplitPlaceOfFixed_exists_splitPlace_plGw
import Theorems.hex_83.hex_23.Thm_P2M_GlobalTheory_SplitPlaceOver_host_conj_eq__c513b093a2e2
import Theorems.hex_b0.hex_d9.Thm_ReciprocityTheory_Aut_SplitPlace_w_under
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.HeightCounting
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FormInner
namespace GlobalTheory.FormInner
theorem _root_.solution (D : D7) : ∀ v ∈ Formalism.L2.gPl D, ∃ (k : Fin 2) (u : D.nd.PlG k) (s : SplitPlace D.host.E),
    s.v = v ∧ s.w = D.naut.plGw k u := by
  rintro v ⟨w, hw, k, hk⟩
  obtain ⟨u, hu⟩ := GlobalTheory.DimPartsCompare.cover k w hk
  obtain ⟨s, hs⟩ := GlobalTheory.SplitPlaceOfFixed.exists_splitPlace_plGw D ⟨k, u⟩
  refine ⟨k, u, s, HeightOneSpectrum.ext ?_, hs⟩
  rw [← s.w_under, hs]
  refine Eq.trans ?_ hw
  rcases hu with rfl | rfl
  · rfl
  · ext a
    refine GlobalTheory.DimPartsCompare.isConjPl_cPl _ _ _ ?_
    rw [GlobalTheory.SplitPlaceOver.host_conj_eq']
    exact ((IsCMField.complexConj D.host.E).commutes (a : maximalRealSubfield D.host.E)).symm
end GlobalTheory.FormInner
