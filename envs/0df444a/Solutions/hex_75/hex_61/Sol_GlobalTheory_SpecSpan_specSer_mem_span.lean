-- Prove2me | solution 1 for GlobalTheory.SpecSpan.specSer_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:26:52.670131+00:00
-- url     : https://prove2.me/submissions/a89ab762-1baa-4ce0-a356-7fbe18856d5a

import Mathlib
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemThPsiOfMemSpan
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Definitions.hex_84.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesIntegralSourceTranslationRightMulStatement
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_ee.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleConjugatePairPlacesEqOfTwistConditionAStatement
import Definitions.hex_13.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueCharacterTwistUniversalCharAtChosenPlaceStatement
import Definitions.hex_b8.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientRowsExteriorDetEqConstMulTopBlockDetStatement
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitCardResidueFieldOffExceptionalPlacesStatement
import Definitions.hex_d6.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedSeriesSpecialisedUniversalDatumMemSpan
import Theorems.hex_60.hex_ab.Thm_GlobalTheory_SpecSpan_twist_series_mem_span
import Theorems.hex_1a.hex_4c.Thm_GlobalTheory_SpecSpan_univ_spec
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_f9.hex_05.Thm_GlobalTheory_SeriesTie_Setup_Good_weil_base
import Theorems.hex_46.hex_33.Thm_GlobalTheory_SeriesTie_Setup_eOk_injective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_51.hex_8f.Thm_GlobalTheory_T_admissibleConjugatePairPlaces_eq_of_twOK
import Theorems.hex_e6.hex_3b.Thm_GlobalTheory_T_isUnit_card_residueField_off_exceptional_places
import Theorems.hex_42.hex_57.Thm_GlobalTheory_T_quotientRowsExteriorDet_eq_const_mul_topBlockDet
import Theorems.hex_6b.hex_b1.Thm_GlobalTheory_T_residueCharacter_twist_universalChar_at_chosen_place
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_3a.hex_17.Thm_GlobalTheory_TwistGood_tw_good
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SpecSpan
namespace GlobalTheory.SpecSpan
theorem _root_.solution : ∀ {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (ρ : Setup X), ρ.Good →
  ∀ (Y : NExp D.R D.host D.what₂ D.LL0 N X), GlobalTheory.UnivChar.IsUnivChar Y →
  ∀ (i : X.Tw) (j : Fin D.R.m) (b : Bool) (k : ℕ) (Q : Finset (Pl D.host.E)) (M : ℕ)
    (χ : Multiplicative (DelQM D.host (X.l i) Q M) →* (X.Ok i k)ˣ),
    TwOK i k Q (χ.comp (Y.delU i Q M)) → InRange X i Q →
    ∀ (s : Finset (Pl D.host.E)) (h : GA D (Vc D j)) (P : PolF D (Wc D j).rank (Vc D j).rank),
      ρ.IsDatum i j b s h P → (∀ v ∈ Q, ((normProd s : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal) →
      specSer ρ Y i j b k Q M χ h P ∈
        Submodule.span (ρ.eOk i b k).range (ρ.gens i j b k Q (χ.comp (Y.delU i Q M)) h P) := by
  intro D N X ρ hρ Y hY i j b k Q M χ hT _ s h P _ _
  classical
  have hA : admissibleConjugatePairPlaces X i Q M = Q := GlobalTheory.T.admissibleConjugatePairPlaces_eq_of_twOK Y hY i k Q M χ hT
  obtain ⟨-, hadm, -⟩ := GlobalTheory.TwistGood.tw_good D N X ρ hρ i j b k Q (χ.comp (Y.delU i Q M)) hT
  have hS : (Vc D j).SigOK := D.sp.V_sig _
  haveI : ∀ PP : Pl D.host.E, Fintype (Planes (kP PP) (Wc D j).rank (Vc D j).rank) := fun PP => Fintype.ofFinite _
  choose gC cC hgc using fun (PP : Pl D.host.E) (U : Planes (kP PP) (Wc D j).rank (Vc D j).rank) =>
    GlobalTheory.T.quotientRowsExteriorDet_eq_const_mul_topBlockDet (kP PP) (Wc D j).rank (Vc D j).rank (ρ.β j PP) U
  have key : ∀ (Q₀ : Finset (Pl D.host.E)), Q₀ = (ρ.tw i b k Q (χ.comp (Y.delU i Q M))).Q →
      ∀ (loc : ∀ PP : ↥Q₀, Matrix (Fin (Wc D j).rank) (Fin (Vc D j).rank) (kP PP.1) → ℂ)
        (a : ∀ PP : ↥Q₀, Planes (kP PP.1) (Wc D j).rank (Vc D j).rank → ℂ),
        (∀ PP u, a PP u ∈ (ρ.eOk i b k).range) →
        (∀ PP y, loc PP y = ∑ u, a PP u * flat ((ρ.tw i b k Q (χ.comp (Y.delU i Q M))).resC PP.1)
          (y * (gC PP.1 u : Matrix (Fin (Vc D j).rank) (Fin (Vc D j).rank) (kP PP.1)))) →
        twistBy (Wc D j) (ρ.tw i b k Q (χ.comp (Y.delU i Q M))).chi
          (series (ρ.B i j b).F (ρ.om i j b 1) ((ρ.B i j b).vecAt Q₀ loc) h P) ∈
          Submodule.span (ρ.eOk i b k).range (ρ.gens i j b k Q (χ.comp (Y.delU i Q M)) h P) := by
    intro Q₀ hQ₀
    subst hQ₀
    intro loc a ha hloc
    exact twist_series_mem_span (ρ.B i j b) (hρ.base i j b) hS (ρ.om i j b 1) (hρ.weil_base i j b) _ hadm _
      (fun PP => Planes (kP PP.1) (Wc D j).rank (Vc D j).rank) a ha (fun PP u => gC PP.1 u) loc hloc h P

  let ν : ∀ PP : ↥(half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M)), Multiplicative (ZMod (X.l i ^ M)) →* ℂˣ := fun PP =>
    (Units.map (ρ.eOk i b k).toMonoidHom).comp (χ.comp (AddMonoidHom.toMultiplicative
      ((spread Y i Q M (ρ.ch i)).comp (AddMonoidHom.single (fun _ : ↥(half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M)) => ZMod (X.l i ^ M)) PP))))
  have hν : ∀ PP a, (ν PP (Multiplicative.ofAdd a) : ℂ) =
      ρ.eOk i b k ((χ (Multiplicative.ofAdd (spread Y i Q M (ρ.ch i) (Pi.single PP a))) : (X.Ok i k)ˣ) : X.Ok i k) := by
    intro PP a; rfl
  have hres : ∀ PP : ↥(half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M)),
      (ν PP).comp ((univOf Y i (admissibleConjugatePairPlaces X i Q M) M ρ.rc).kap PP.1) = (ρ.tw i b k Q (χ.comp (Y.delU i Q M))).resC PP.1 := by
    intro PP
    ext x
    rw [GlobalTheory.T.residueCharacter_twist_universalChar_at_chosen_place ρ hρ Y hY i b k Q M χ hT PP x, MonoidHom.comp_apply, ← hν, ofAdd_toAdd]
  have hnS : ∀ PP : ↥(half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M)), PP.1 ∉ X.S0 i := fun PP =>
    Finset.disjoint_left.1 hT.2.1 (admissibleConjugatePairPlaces_subset i Q M (mem_half.1 PP.2).1)
  let qi : Pl D.host.E → ℂ := fun PP => ((Nat.card (kP PP) : ℂ) ^ ((Wc D j).rank * ((Vc D j).rank - (Wc D j).rank)))⁻¹
  have hqi : ∀ PP : ↥(half (ρ.ch i) (admissibleConjugatePairPlaces X i Q M)), qi PP.1 ∈ (ρ.eOk i b k).range := by
    intro PP
    obtain ⟨w, hw⟩ := GlobalTheory.T.isUnit_card_residueField_off_exceptional_places X i k PP.1 (hnS PP)
    refine ⟨((w⁻¹ ^ ((Wc D j).rank * ((Vc D j).rank - (Wc D j).rank)) : (X.Ok i k)ˣ) : X.Ok i k), ?_⟩
    have e : ρ.eOk i b k (w : X.Ok i k) = (Nat.card (kP PP.1) : ℂ) := by rw [hw, map_natCast]
    have e' : ρ.eOk i b k (w : X.Ok i k) ≠ 0 := by
      intro h0; exact w.ne_zero ((map_eq_zero_iff _ (ρ.eOk_injective i b k)).1 h0)
    have e2 : ρ.eOk i b k ((w⁻¹ : (X.Ok i k)ˣ) : X.Ok i k) = (Nat.card (kP PP.1) : ℂ)⁻¹ := by
      rw [← e]
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    show _ = ((Nat.card (kP PP.1) : ℂ) ^ ((Wc D j).rank * ((Vc D j).rank - (Wc D j).rank)))⁻¹
    rw [Units.val_pow_eq_pow_val, map_pow, e2, inv_pow]
  refine key _ (by show half _ _ = half _ _; rw [hA]) (specLoc ρ Y i j b k Q M χ)
    (fun PP U => qi PP.1 * (ν PP ((univOf Y i (admissibleConjugatePairPlaces X i Q M) M ρ.rc).kap PP.1 (cC PP.1 U)) : ℂ)) ?_ ?_
  · intro PP U
    refine Subring.mul_mem _ (hqi PP) ?_
    exact ⟨_, rfl⟩
  · intro PP y
    have := univ_spec (ρ.β j PP.1) ((univOf Y i (admissibleConjugatePairPlaces X i Q M) M ρ.rc).kap PP.1) (ν PP) (gC PP.1) (cC PP.1)
      (hgc PP.1) y
    rw [hres PP] at this
    exact this
end GlobalTheory.SpecSpan
