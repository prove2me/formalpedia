-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.BirEx.exists_rule_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:22:05.877759+00:00
-- url     : https://prove2.me/submissions/af10178f-c200-47ae-9ab7-fe094a9f6105

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_71.hex_bf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoRead
import Definitions.hex_ad.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegerExponentSectionOfChartRegular
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionsGenericIndicators
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_ee.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameRelayStatement
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_ee.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompat
import Definitions.hex_07.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerComponentsEquivOfGivenStatement
import Definitions.hex_03.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightIdentity
import Definitions.hex_75.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrame
import Definitions.hex_41.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompLawsRootModelRelayStatement
import Definitions.hex_6a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginComponentSections
import Theorems.hex_dd.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Plug_BirEx_isIntegral_of_forall_valuationSubring
import Theorems.hex_2c.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Plug_BirEx_mem_val_of_chart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_6a.hex_17.Thm_GlobalTheory_SecGlueInt_exists_secZ_of_regular
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_25.hex_3a.Thm_GlobalTheory_isIntegrallyClosed_of_smooth
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.BirEx
namespace GlobalTheory.CompanionTheory.Ar.Plug.BirEx
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (RM : Top.RootModel (CMType H) (Dw.p + Dw.q)) (Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))) (Fx : FixedData Y Sys) (Or : RootOrigin Y S RM Fx) (Fr : Small.GenFrame Or) (h : GenFrEx Xo c) (Z : Comp Xo c) : letI := Small.cstAlg Or
    ∀ (φ : Om Z →ₐ[c.F] RM.Ω) (P : FrPt Xo c RM.Ω) (t : Ix Dw → (RM.Ω)ˣ), FrMap φ (genFr h Z) P → FrBor t P Fr.y₀ →
    Function.Surjective φ → ∀ (u : GlobalTheory.AllWt.Weight Dw), ∀ s ∈ chartLatNm RM.y (degOf RM u) 1,
      ∃ f ∈ GlobalTheory.AllWt.secZ Xo c (GlobalTheory.AllWt.exOf Dw u 0), φ (evC h Z f) = s / gaugeT Or t u := by
  letI := Small.cstAlg Or
  intro φ P t hP hb hsurj u s hs
  classical
  obtain ⟨x, hx⟩ := hsurj (s / gaugeT Or t u)
  let bb : ∀ Z' : Comp Xo c, Om Z' := fun Z' => if hZ : Z' = Z then hZ ▸ x else 0
  have hbb : bb Z = x := dif_pos rfl
  obtain ⟨g, hg, hgv⟩ := GlobalTheory.SecGlueInt.exists_secZ_of_regular E H Dw l Xo c h (GlobalTheory.AllWt.exOf Dw u 0) bb (fun C => by
    by_cases hZ : C.Z = Z
    · subst hZ
      rw [hbb]
      set a0 : Om C.Z := ((∏ i, C.t i ^ GlobalTheory.AllWt.exOf Dw u 0 i : (Om C.Z)ˣ) : Om C.Z) with ha0
      let eq : Om C.Z ≃+* RM.Ω := RingEquiv.ofBijective (φ : Om C.Z →+* RM.Ω) ⟨φ.toRingHom.injective, hsurj⟩
      have hR : ∀ a : Om C.Z, IsIntegral C.R.toSubring a → a ∈ C.R.toSubring := fun a ha => by
        haveI := C.sm
        haveI : IsIntegrallyClosed C.R := isIntegrallyClosed_of_smooth c.F C.R
        haveI : IsFractionRing C.R (Om C.Z) := IsFractionRing.of_field _ _ fun x => by
          obtain ⟨p, hp, q, hq, hq0, e'⟩ := C.frac x
          exact ⟨⟨p, hp⟩, ⟨q, hq⟩, by
            show x = p / q
            rw [eq_div_iff hq0, e']⟩
        have ha' : IsIntegral C.R a := ha
        obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ha'
        exact y.2
      refine hR _ (isIntegral_of_forall_valuationSubring _ _ fun W hW => ?_)
      have h1 := mem_val_of_chart E H Dw l Xo c Y S RM Sys Fx Or Fr h C φ P t hP hb u s hs
        (W.comap (eq.symm : RM.Ω →+* Om C.Z)) (fun a => by
          rw [ValuationSubring.mem_comap]
          have : (eq.symm : RM.Ω →+* Om C.Z) (φ a) = a := eq.symm_apply_apply _
          rw [this]
          exact hW a.2)
      rw [ValuationSubring.mem_comap, ← hx, ← map_mul] at h1
      have : (eq.symm : RM.Ω →+* Om C.Z) (φ (a0 * x)) = a0 * x := eq.symm_apply_apply _
      rwa [this] at h1
    · have : bb C.Z = 0 := dif_neg hZ
      rw [this, mul_zero]
      exact zero_mem _)
  exact ⟨g, hg, by rw [hgv Z, hbb, hx]⟩
end GlobalTheory.CompanionTheory.Ar.Plug.BirEx
