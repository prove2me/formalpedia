-- Prove2me | solution 1 for GlobalTheory.ZH.nonempty_clos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:32.015996+00:00
-- url     : https://prove2.me/submissions/53bc0f66-fa4c-4c8c-b090-28fee3c3ab9c

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_11.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjBundleClosureStatement
import Definitions.hex_1c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleMatrixChangeOfSpanEq
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_4e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomSpecOfLeRingOnStatement
import Definitions.hex_eb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFunctionFieldOfIsDominantStatement
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DivIffMemNonzeroLocusStatement
import Definitions.hex_ff.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedImmersionBaseChangeProjChartStatement
import Definitions.hex_d1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatiosStatement
import Definitions.hex_36.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullbackStatement
import Definitions.hex_a2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibilityStatement
import Definitions.hex_b3.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsPullbackOfProjChartStatement
import Definitions.hex_89.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomogeneousCoordinatesMulVecOfGenericValueStatement
import Definitions.hex_48.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyAbelianSchemeProjectiveClosure
import Theorems.hex_c3.hex_46.Thm_GlobalTheory_ZH_RatModel_ProjChart_closure_eq_top
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_ZH_RatModel_IsHom_genericPoint_mem
import Theorems.hex_fc.hex_52.Thm_GlobalTheory_ZH_RatModel_Lat_exists_frame
import Theorems.hex_db.hex_68.Thm_GlobalTheory_ZH_RatModel_Lat_Frame_eq_mulVec
import Theorems.hex_c0.hex_ad.Thm_GlobalTheory_ZH_RatModel_Lat_Frame_div_mem
import Theorems.hex_f8.hex_43.Thm_P2M_GlobalTheory_ZH_RatModel_Lat_Frame_div_mem__463be1ab3880
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1c.hex_0e.Thm_GlobalTheory_T_closedImmersionBaseChange_projChart
import Theorems.hex_b1.hex_14.Thm_GlobalTheory_T_div_iff_mem_nonzeroLocus_and_crd_ratio
import Theorems.hex_3d.hex_c9.Thm_GlobalTheory_T_exists_projBundle_closure_alt
import Theorems.hex_70.hex_ba.Thm_GlobalTheory_T_genericTrivialisation_section_and_pullback
import Theorems.hex_e4.hex_2f.Thm_GlobalTheory_T_homogeneousCoordinates_mulVec_of_genericValue
import Theorems.hex_a3.hex_43.Thm_GlobalTheory_T_isClosedImmersion_of_coordinate_divisibility
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_O_eq
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_75.hex_1f.Thm_GlobalTheory_ZH_RatModel_IsHom_inducedModelMorphism_comp_structureMap
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_ZH_RatModel_IsHom_val_comp
import Theorems.hex_0f.hex_12.Thm_GlobalTheory_ZH_RatModel_isHom_openPart
import Theorems.hex_35.hex_92.Thm_GlobalTheory_ZH_ThetaSys_Real_immBy_basis
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_46.hex_43.Thm_P2M_GlobalTheory_T_exists_functionField_of_isDominant__ac8a97e254d6
import Theorems.hex_be.hex_ce.Thm_P2M_GlobalTheory_T_exists_hom_spec_of_le_ringOn__650f19768e36
import Theorems.hex_62.hex_a3.Thm_P2M_GlobalTheory_T_exists_isLB_genTriv_of_ratios__02ad314a90e3
import Theorems.hex_bf.hex_70.Thm_P2M_GlobalTheory_T_exists_isPullback_of_projChart__91d145066230
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_8d.hex_ba.Thm_ReciprocityTheory_AnForm_R_val_comp
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
namespace GlobalTheory.ZH
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), BaseFacts S M U₀ EE → Nonempty (Clos ρ M U₀ EE) := by
  intro hL o Ω _ _ _ _ S ρ M U₀ EE hB
  have := ArithBase.ded (o := o) (Ω := Ω)
  have hne := hB.ov.ne
  obtain ⟨u₀, hu₀⟩ := GlobalTheory.T.exists_hom_spec_of_le_ringOn' o Ω M U₀ S.R hne hB.ov.le
  have himm := ThetaSys.Real.immBy_basis hL o Ω S ρ
  have hH : (LPow ρ.P.A ρ.P.L S.N (baseOver (Sp S.R))).IsLB := LB.isLB_linComb ρ.P.isLB _ _

  have := ρ.P.isAb.smooth
  have := ρ.P.isAb.proper
  have := ρ.P.isAb.geomConnected
  have : GeometricallyIntegral ρ.P.A.hom := grpObj_geometricallyIntegral_of_smooth _ _
  have := M.isLocallyNoetherian
  have := M.sep
  have := M.lft
  have := M.qc
  have : IsIntegral U₀.toScheme := (M.openPart U₀ hne).integral
  have : IsIntegral (pullback ρ.P.A.hom u₀) :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (pullback.snd ρ.P.A.hom u₀)
  have : IsDominant U₀.ι := by
    have : IsDominant (M.ptOpen U₀ hne ≫ U₀.ι) := by rw [M.ptOpen_ι]; infer_instance
    exact IsDominant.of_comp (M.ptOpen U₀ hne) U₀.ι
  have : IsDominant (pullback.snd ρ.P.A.hom u₀ ≫ U₀.ι) := inferInstance
  obtain ⟨Ω', _, _, φ, pt, hgen, honto, hpt⟩ := GlobalTheory.T.exists_functionField_of_isDominant' o Ω M _ (pullback.snd ρ.P.A.hom u₀ ≫ U₀.ι)
  let N : RatModel o Ω' :=
    { Z := pullback ρ.P.A.hom u₀
      s := (pullback.snd ρ.P.A.hom u₀ ≫ U₀.ι) ≫ M.s
      sep := inferInstance
      lft := inferInstance
      qc := inferInstance
      pt := pt
      pt_s := by
        rw [← Category.assoc, hpt, Category.assoc, M.pt_s, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        exact φ.comp_algebraMap
      gen := hgen
      onto := honto }
  have hN : M.IsHom N φ (pullback.snd ρ.P.A.hom u₀ ≫ U₀.ι) := hpt
  have hsq : IsPullback (snd (baseOver (Sp S.R)) ρ.P.A).left (baseOver (Sp S.R) ⊗ ρ.P.A).hom ρ.P.A.hom (𝟙 _) := by
    have e : (baseOver (Sp S.R) ⊗ ρ.P.A).hom = (fst (baseOver (Sp S.R)) ρ.P.A).left :=
      (Over.w (fst (baseOver (Sp S.R)) ρ.P.A)).symm.trans (Category.comp_id _)
    rw [e]
    exact (IsPullback.of_hasPullback _ ρ.P.A.hom).flip
  let a : N.Z ⟶ (baseOver (Sp S.R) ⊗ ρ.P.A).left :=
    hsq.lift (pullback.fst ρ.P.A.hom u₀) (pullback.snd ρ.P.A.hom u₀ ≫ u₀)
      (pullback.condition.trans (Category.comp_id _).symm)
  have ha₁ : a ≫ (snd (baseOver (Sp S.R)) ρ.P.A).left = pullback.fst ρ.P.A.hom u₀ := hsq.lift_fst _ _ _
  have ha₂ : a ≫ (baseOver (Sp S.R) ⊗ ρ.P.A).hom = pullback.snd ρ.P.A.hom u₀ ≫ u₀ := hsq.lift_snd _ _ _
  have hpb : IsPullback a (pullback.snd ρ.P.A.hom u₀) (baseOver (Sp S.R) ⊗ ρ.P.A).hom u₀ := by
    refine IsPullback.of_right ?_ ha₂ hsq
    rw [ha₁, Category.comp_id]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨t, ht⟩ := CrdCalc.crd_exists hH ρ.s (N.pt ≫ a)
  obtain ⟨hdiv, hval⟩ := GlobalTheory.T.div_iff_mem_nonzeroLocus_and_crd_ratio o Ω' N _ a _ _ ρ.s t hH (by simpa using himm.1) ht
  have hchN := GlobalTheory.T.closedImmersionBaseChange_projChart o Ω M Ω' φ N U₀ _ _ _ u₀ a _ _ _ ρ.s t hpb hN himm ht hdiv
  obtain ⟨W₀, hW₀, hz₀, hle₀⟩ := exists_isAffineOpen_mem_and_subset (U := U₀) hne.some_mem
  obtain ⟨ht0, htop⟩ := (hchN W₀ hle₀ hW₀ ⟨_, hz₀⟩).closure_eq_top hN ⟨_, hz₀⟩

  obtain ⟨P, f, hf, hproj, hP⟩ := GlobalTheory.T.exists_projBundle_closure_alt o Ω M Ω' φ S.J EE t hB.ov.proj ht0 htop
  have hch : ∀ l : EE.Frame, M.ProjChart P φ f l.W (l.co φ t) := fun l => hP l.W l.B l.aff l.ne l.basis
  have hstd : ∀ (W : M.Z.Opens) (hW : IsAffineOpen W) (hWne : (W : Set M.Z).Nonempty) (h : _),
      (EE.stdFrame hW hWne h).co φ t = t := fun W hW hWne h => by
    show ((1 : Matrix S.J S.J Ω).map φ).mulVec t = t
    rw [Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.one_mulVec]
  have hchP : ∀ W : M.Z.Opens, W ≤ U₀ → IsAffineOpen W → (W : Set M.Z).Nonempty → M.ProjChart P φ f W t :=
    fun W hle hW hWne => by
      have := hch (EE.stdFrame hW hWne fun z hz => hB.ee.1 z (hle hz))
      rwa [hstd] at this
  obtain ⟨a₀, ha₀, hcart⟩ := GlobalTheory.T.exists_isPullback_of_projChart' o Ω M Ω' φ N P U₀ _ f S.J t hN hf
    fun W hle hW hWne => ⟨hchN W hle hW hWne, hchP W hle hW hWne⟩

  let I : Type := {k : EE.Frame × S.J // k.1.co φ t k.2 ≠ 0}
  let d : I → Ω' := fun k => k.1.1.co φ t k.1.2
  let U : I → P.Z.Opens := fun k => f ⁻¹ᵁ k.1.1.W ⊓ ⟨_, P.isOpen_setOf_div (k.1.1.co φ t) k.1.2⟩
  have hUcov : ⨆ k, U k = ⊤ := top_unique fun z _ => by
    obtain ⟨l, hl⟩ := EE.exists_frame hB.mem (f z)
    obtain ⟨i, hi⟩ := (hch l).1 z hl
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨(l, i), hi.1⟩, hl, hi⟩
  obtain ⟨g, hLB, hG⟩ := GlobalTheory.T.exists_isLB_genTriv_of_ratios' o Ω' P I U d hUcov (fun k => k.2)
    fun k k' z hz => RatModel.Lat.Frame.div_mem hf k.1.1 k'.1.1 hz.1.1 hz.2.1 hz.1.2 k'.1.2
  let O1 : LB P.Z := ⟨I, U, g⟩
  obtain ⟨hsec, hpull⟩ := GlobalTheory.T.genericTrivialisation_section_and_pullback o Ω' P O1 d hG
  choose st hst using fun j => hsec (t j) fun k z hz => RatModel.Lat.Frame.div_mem' hf k.1.1 hz.1 hz.2 j
  have hV : ∀ l : EE.Frame, ((f ⁻¹ᵁ l.W : P.Z.Opens) : Set P.Z).Nonempty := fun l => ⟨_, hf.genericPoint_mem l.ne⟩
  let Q : EE.Frame → RatModel o Ω' := fun l => P.openPart _ (hV l)
  have hQ : ∀ l, P.IsHom (Q l) (AlgHom.id o Ω') (f ⁻¹ᵁ l.W).ι := fun l => P.isHom_openPart _ _
  have hQf : ∀ l, M.IsHom (Q l) φ ((f ⁻¹ᵁ l.W).ι ≫ f) := fun l => by
    have := hf.comp (hQ l)
    rwa [AlgHom.id_comp] at this
  have hGQ : ∀ l, (Q l).GenTriv (O1.pull (f ⁻¹ᵁ l.W).ι) fun k => d (k PUnit.unit) :=
    fun l => hpull Ω' (AlgHom.id o Ω') (Q l) _ (hQ l)
  have hmem : ∀ (l : EE.Frame) (k : (O1.pull (f ⁻¹ᵁ l.W).ι).ι) (z : (f ⁻¹ᵁ l.W).toScheme),
      z ∈ (O1.pull (f ⁻¹ᵁ l.W).ι).U k → (f ⁻¹ᵁ l.W).ι z ∈ U (k PUnit.unit) :=
    fun l k z hz => LB.wchart_le O1 (fun _ => (f ⁻¹ᵁ l.W).ι) k PUnit.unit hz
  have hO : ∀ (l : EE.Frame) (z : (f ⁻¹ᵁ l.W).toScheme), (Q l).O z = P.O ((f ⁻¹ᵁ l.W).ι z) :=
    fun l z => @RatModel.IsHom.O_eq _ _ _ _ _ _ _ _ (hQ l) (inferInstanceAs (IsOpenImmersion (f ⁻¹ᵁ l.W).ι)) z
  have hD : ∀ (l : EE.Frame) (z : (f ⁻¹ᵁ l.W).toScheme) (u : S.J → Ω') (i : S.J),
      (Q l).Div u i z ↔ P.Div u i ((f ⁻¹ᵁ l.W).ι z) := fun l z u i => by
    simp only [RatModel.Div, hO]
  choose σ hσ using fun (l : EE.Frame) (j : S.J) => (GlobalTheory.T.genericTrivialisation_section_and_pullback o Ω' (Q l) _ _ (hGQ l)).1 (l.co φ t j)
    fun k z hz => (hO l z).ge (RatModel.Lat.Frame.div_mem hf _ l (hmem l k z hz).1 z.2 (hmem l k z hz).2 j)
  have : IsProper (f ≫ M.s) := by
    rw [hf.inducedModelMorphism_comp_structureMap]
    exact projProper _ _ _ hproj
  refine ⟨{
    u₀ := u₀
    u₀_pt := hu₀
    P := Over.mk f
    intP := P.integral
    proper := IsProper.of_comp f M.s
    proj := by
      show IsProjOver (f ≫ M.s)
      rw [hf.inducedModelMorphism_comp_structureMap]
      exact hproj
    a₀ := a₀
    cart := hcart
    O1 := O1
    isLB := hLB
    st := st
    crd := ?_
    Λ := EE.Frame
    W := fun l => l.W
    aff := fun l => l.aff
    ne := fun l => l.ne
    cover := top_unique fun z _ => TopologicalSpace.Opens.mem_iSup.2 (EE.exists_frame hB.mem z)
    B := fun l => l.B
    basis := fun l => l.basis
    c := fun l => l.c
    c_inv := fun l => l.c_inv
    σ := σ
    rel := fun l R _ _ x w hw => GlobalTheory.T.homogeneousCoordinates_mulVec_of_genericValue o Ω M Ω' φ P (Q l) _ _ l.W O1 d S.J st (σ l) t (l.co φ t) l.c (hQ l) (hQf l)
      (fun z => z.2) hst (hσ l) (l.eq_mulVec t) R x w hw
    imm := fun l => ?_ }⟩
  · rintro K _ x v ⟨a', ha', hv⟩
    have : IsIso (snd (baseOver (Sp S.R)) ρ.P.A).left := hsq.isIso_fst_of_isIso
    obtain rfl : a' = x ≫ a := by
      rw [← cancel_mono (snd (baseOver (Sp S.R)) ρ.P.A).left, ha', Category.assoc, ha₁]
    have hzU : f (a₀ (x (IsLocalRing.closedPoint K))) ∈ U₀ := by
      rw [← Scheme.Hom.comp_apply, hcart.w, Scheme.Hom.comp_apply]
      exact (pullback.snd ρ.P.A.hom u₀ (x (IsLocalRing.closedPoint K))).2
    obtain ⟨W, hW, hzW, hle⟩ := exists_isAffineOpen_mem_and_subset hzU
    obtain ⟨i, hi⟩ := (hchP W hle hW ⟨_, hzW⟩).1 _ hzW
    obtain ⟨hv0, hvj⟩ := hval K x v i hv (ha₀.div hi)
    let l := EE.stdFrame hW ⟨_, hzW⟩ fun z hz => hB.ee.1 z (hle hz)
    have hl : l.co φ t = t := hstd _ _ _ _
    let k : I := ⟨(l, i), by rw [hl]; exact hi.1⟩
    have hk : a₀ (x (IsLocalRing.closedPoint K)) ∈ U k := ⟨hzW, by
      show P.Div (l.co φ t) i _
      rw [hl]
      exact hi⟩
    have hk' : ⊤ ≤ (x ≫ a₀) ⁻¹ᵁ U k := (le_preimage_iff _ _).2 hk
    refine ⟨k, Units.mk0 (v i) hv0, hk', fun j => ?_⟩
    have e1 : valF P.pt (U k) ((st j).f k) = t j / t i := (hst j k ⟨_, hk⟩).trans (congrArg (t j / · i) hl)
    have e2 := RatModel.val_eq ((top_le_preimage_iff _ _).1 hk') e1
    have e3 := ha₀.val_comp x (IsLocalRing.closedPoint K) (hi.2 j)
    rw [hvj j, mul_comm]
    exact congrArg (v i * ·) (e3.symm.trans e2)
  · refine GlobalTheory.T.isClosedImmersion_of_coordinate_divisibility o Ω' (Q l) _ _ S.J (σ l) (l.co φ t) _ _ (φ.toRingHom.comp (M.res l.W l.ne))
      (LB.isLB_pull hLB _) (hGQ l) (hσ l) (fun k z hz => ?_) ?_ fun i hi => ?_
    · obtain ⟨i, hi⟩ := (hch l).1 ((f ⁻¹ᵁ l.W).ι z) z.2
      exact ⟨i, hi.1, (hO l z).ge (RatModel.Lat.Frame.div_mem hf l _ z.2 (hmem l k z hz).1 hi _)⟩
    · rw [← cancel_mono l.aff.fromSpec]
      have e : ((f ∣_ l.W) ≫ l.aff.isoSpec.hom) ≫ l.aff.fromSpec = (f ⁻¹ᵁ l.W).ι ≫ f := by
        rw [Category.assoc, l.aff.isoSpec_hom_fromSpec, morphismRestrict_ι]
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans ((hQf l).trans ?_))
      conv_lhs => rw [← specMap_valMap_fromSpec l.aff M.pt (M.top_le_preimage_pt l.ne)]
      rw [← Spec.map_comp_assoc]
      rfl
    · obtain ⟨V, hVa, hVe, hVr⟩ := (hch l).2 i hi
      have hle : V ≤ f ⁻¹ᵁ l.W := fun z hz => by
        have : z ∈ (V : Set P.Z) := hz
        rw [hVe] at this
        exact this.1
      have hVa' : IsAffineOpen ((f ⁻¹ᵁ l.W).ι ⁻¹ᵁ V) := hVa.preimage_of_isOpenImmersion _ (by simpa using hle)
      refine ⟨(f ⁻¹ᵁ l.W).ι ⁻¹ᵁ V, hVa', ?_, fun x hx => ?_⟩
      · ext z
        show (f ⁻¹ᵁ l.W).ι z ∈ (V : Set P.Z) ↔ (Q l).Div _ i z
        rw [hVe]
        exact ⟨fun h => (hD l z _ i).2 h.2, fun h => ⟨z.2, (hD l z _ i).1 h⟩⟩
      · have hx' : x ∈ P.ringOn V := RatModel.mem_ringOn.2 fun z hz =>
          (hO l ⟨z, hle hz⟩).le (RatModel.mem_ringOn.1 hx ⟨z, hle hz⟩ hz)
        rw [hVr] at hx'
        clear hx
        induction hx' using Algebra.adjoin_induction with
        | mem y hy =>
          rcases hy with ⟨y, hy, rfl⟩ | hy
          · obtain ⟨r, rfl⟩ := (RatModel.mem_ringOn_iff_exists l.ne).1 hy
            exact Subring.subset_closure (Or.inl ⟨r, congrArg φ (M.res_apply _ _ r)⟩)
          · exact Subring.subset_closure (Or.inr hy)
        | algebraMap r =>
          exact Subring.subset_closure (Or.inl ⟨constFn M.s l.W r,
            (congrArg φ ((M.res_apply _ _ _).trans (M.valF_constFn l.ne r))).trans (φ.commutes r)⟩)
        | add _ _ _ _ h1 h2 => exact add_mem h1 h2
        | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
end GlobalTheory.ZH
