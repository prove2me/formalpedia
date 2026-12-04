-- Prove2me | solution 1 for GlobalTheory.AutomorphismSplitting.tieAut_and_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:45:54.241022+00:00
-- url     : https://prove2.me/submissions/ab05f774-d071-4cab-85e7-5397ffa425e7

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneLocalComponentDetStatement
import Definitions.hex_99.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharLocalComponentExistsUniqueUnitaryStatement
import Definitions.hex_bf.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedOfLpDimLeOneOfUnitEigenvalues
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRecLawsSuppUnitSurj
import Definitions.hex_cd.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCSDOfIsEtaT
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_7f.hex_56.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_PlaceInjective
import Definitions.hex_02.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TieAutAndSplit
import Theorems.hex_43.hex_06.Thm_P2M_GlobalTheory_AutomorphismSplitting_isCSD_inv__6cb492fb71d4
import Theorems.hex_6d.hex_16.Thm_GlobalTheory_AutomorphismSplitting_hasInf_inv
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_74.hex_bf.Thm_GlobalTheory_CuspRep_ParLaws_isRec_locRec
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_ParLaws_unr_iff
import Theorems.hex_eb.hex_0b.Thm_GlobalTheory_EtaSelfDual_isCSD_of_isEtaT
import Theorems.hex_10.hex_ad.Thm_GlobalTheory_FixedPlaceSplit_isSplitPl_plGw
import Theorems.hex_83.hex_60.Thm_GlobalTheory_GalOfCusp_IsAttached_frob
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_ee.hex_b1.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unr_iff
import Theorems.hex_aa.hex_1a.Thm_GlobalTheory_InfAdeleCM_mk_eq_iff
import Theorems.hex_ff.hex_8e.Thm_GlobalTheory_LocLanglands_IsRec_recUnit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_3a.hex_63.Thm_GlobalTheory_T_heckeChar_localComponent_exists_unique_unitary
import Theorems.hex_55.hex_5a.Thm_GlobalTheory_T_rank_one_local_component_det
import Theorems.hex_1f.hex_1f.Thm_GlobalTheory_TripleLocal_IsAttachedAway_frob
import Theorems.hex_94.hex_b9.Thm_GlobalTheory_VolRatioCheck_place_bijective
import Theorems.hex_00.hex_a5.Thm_GlobalTheory_WeilDeligne_WD_tempered_of_lpDim_le_one_of_norm_eig
import Theorems.hex_65.hex_06.Thm_GlobalTheory_WeilDeligne_WD_tempered_unr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.AutomorphismSplitting
namespace GlobalTheory.AutomorphismSplitting
theorem _root_.solution : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D),
    Formalism.MainNotions.SumRepresentations.At.TieAut D.nd D.naut ∧ ∀ (k : Fin 2) (v : D.nd.PlG k), IsSplitPl D.host (D.naut.plGw k v) := by
  intro hAF hL D P
  have hcsd : IsCSD D.host P.cf.eta := GlobalTheory.EtaSelfDual.isCSD_of_isEtaT _ _ _ P.cf.isEta
  have hE : (P.chr.e1 D.naut.etaT).1.HasInfQ (embPsi D.host) (fun _ => (1 / 2 : ℚ)) :=
    ⟨fun _ => 1, fun _ => by norm_num, by rw [P.chr.etaT]; exact P.cf.isEta.inf⟩
  have hE' : (P.chr.e1 D.naut.etaTinv).1.HasInfQ (embPsi D.host) (fun _ => (-(1 / 2) : ℚ)) :=
    ⟨fun _ => -1, fun _ => by norm_num, by rw [P.chr.etaTinv]; exact hasInf_inv P.cf.isEta.inf⟩
  refine ⟨⟨⟨?_, ?_⟩, fun τ => ?_, fun w => ?_, fun i w => ?_⟩, fun k v => GlobalTheory.FixedPlaceSplit.isSplitPl_plGw D k v⟩
  · rw [P.chr.csd, P.chr.etaT]; exact hcsd
  · rw [P.chr.csd, P.chr.etaTinv]; exact isCSD_inv' hcsd
  · obtain ⟨ρ, hρ⟩ := (GlobalTheory.VolRatioCheck.place_bijective D).2 (InfinitePlace.mk τ)
    rcases InfinitePlace.mk_eq_iff.1 hρ with h | h
    · have ht : τ = embPsi D.host (D.eTau ρ) := h.symm
      rw [ht, (P.chr.infG _ _ hE (D.eTau ρ)).1, (P.chr.infG _ _ hE' (D.eTau ρ)).1]
      refine ⟨Or.inl (by push_cast; rfl), ?_⟩
      rw [Multiset.map_singleton]; push_cast; rfl
    · have ht : τ = (starRingEnd ℂ).comp (embPsi D.host (D.eTau ρ)) := by
        rw [← h]; ext x; rfl
      rw [ht, (P.chr.infG _ _ hE (D.eTau ρ)).2, (P.chr.infG _ _ hE' (D.eTau ρ)).2]
      refine ⟨Or.inr (by push_cast; rfl), ?_⟩
      rw [Multiset.map_singleton]; push_cast; ring_nf
  · have hu : D.naut.unr (D.naut.locG D.naut.etaT w) := D.naut.etaT_unr w
    rw [D.naut.tempered_unr _ hu, P.chr.frob _ w ((P.chr.unr_iff _ w).1 hu)]
    intro α hα
    rw [Multiset.mem_singleton] at hα
    subst hα
    have h1 : ‖(((P.chr.e1 D.naut.etaT).1.val w : ℂˣ) : ℂ)‖ = 1 :=
      (P.chr.e1 D.naut.etaT).2 _
    rw [Units.val_inv_eq_inv_val, norm_inv, h1, inv_one]
  · obtain ⟨ξ, hξ, -, hξu⟩ := GlobalTheory.T.heckeChar_localComponent_exists_unique_unitary D.host.E (P.chr.e1 (D.naut.muC i)).1 w
    have he := GlobalTheory.T.rank_one_local_component_det hAF hL D P (D.naut.muC i) w ξ hξ
    rw [P.T.tempered, he]
    refine GlobalTheory.WeilDeligne.WD.tempered_of_lpDim_le_one_of_norm_eig _ _ _ _ _ _ ?_ ?_
    · rw [← he, P.T.dim, D.naut.locG_dim]
    · intro φ _ α hα
      exact GlobalTheory.LocLanglands.IsRec.recUnit (GlobalTheory.CuspRep.ParLaws.isRec_locRec hL (D.nd.plOm.2 w)) ξ
        (Irr.ofDet 1 ξ hξ.1) (hξu (P.chr.e1 _).2) ⟨Representation.Equiv.refl _⟩ φ α hα
end GlobalTheory.AutomorphismSplitting
