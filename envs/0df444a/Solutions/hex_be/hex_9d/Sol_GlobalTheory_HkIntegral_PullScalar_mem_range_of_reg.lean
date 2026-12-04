-- Prove2me | solution 1 for GlobalTheory.HkIntegral.PullScalar.mem_range_of_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:44.965833+00:00
-- url     : https://prove2.me/submissions/db6a69a7-b17c-4f58-8114-6a823989fad1

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValVEqOneIntegralGenerators
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SabMapOfIsoOfExtendGen
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_29.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralScalarOfPulledBackGeneratorExtendsModel
import Theorems.hex_f3.hex_34.Thm_GlobalTheory_HkIntegral_PullScalar_not_vanish
import Theorems.hex_98.hex_64.Thm_GlobalTheory_HkIntegral_PullScalar_notMem_basicOpen_of_generic
import Theorems.hex_e6.hex_15.Thm_GlobalTheory_HkIntegral_PullScalar_rigVal_eq
import Theorems.hex_de.hex_ee.Thm_GlobalTheory_HkIntegral_PullScalar_exists_units_quot
import Theorems.hex_b0.hex_29.Thm_GlobalTheory_HkIntegral_PullScalar_exists_toFibre
import Theorems.hex_fa.hex_03.Thm_GlobalTheory_HkIntegral_PullScalar_theta_pt
import Theorems.hex_90.hex_6a.Thm_GlobalTheory_HkIntegral_PullScalar_tie_pt
import Theorems.hex_5b.hex_48.Thm_GlobalTheory_HkIntegral_PullScalar_units_mul_relation_rearrange_commRing
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_EndDivisible_gs_appLE
import Theorems.hex_db.hex_1a.Thm_GlobalTheory_HeckeFrCompare_conj_apply
import Theorems.hex_20.hex_be.Thm_GlobalTheory_HeckeFrCompare_gx_ext
import Theorems.hex_85.hex_60.Thm_GlobalTheory_IntegralGenerator_rigIso_iff
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_ThetaTrace_sv_smul
import Theorems.hex_bd.hex_f0.Thm_GlobalTheory_ThetaTrace_val_rigT
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_VeryAmplePow_gs_appLE
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.HkIntegral GlobalTheory.HkIntegral.PullScalar
open TopologicalSpace IsLocalRing
set_option maxHeartbeats 800000
namespace GlobalTheory.HkIntegral.PullScalar
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y y' : IntFr Xo c T io) (I : IntData Xo c T io y.1) (I' : IntData Xo c T io y'.1) (f : Fib Xo (xOf y) ⟶ Fib Xo (xOf y')) (F : I.G.G ⟶ I'.G.G) (F' : I'.G.G ⟶ I.G.G) (N M : ℕ) (a : T.Fr) (t : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((M : ℤ) ^ 2) (Over.mk (xOf y)))), IsMonHom F → IsMonHom F' → Ext I.m1 I.m2 I'.m1 I'.m2 f F → F' ≫ F = 𝟙 _ ^ N → IsUnit (N : T.V) → letI := io.toAlgebra; IsPullOf M f a y'.1.s t → Reg I M t → a ∈ Set.range (algebraMap T.V T.Fr) := by
  intro E _ _ _ H Dw l Xo c T io y y' I I' f F F' N M a t hF hF' ⟨ψ, hψ, hψ₂, hψ₁⟩ hFF hN
    ⟨β, s'', ⟨_, hβ, hrig⟩, hs'', hcar⟩ ⟨σ, hσ⟩
  letI := io.toAlgebra
  by_contra ha
  obtain ⟨g, g₁, g₂⟩ := exists_toFibre (x := xOf y) I.m1
  obtain ⟨g', g₁', g₂'⟩ := exists_toFibre (x := xOf y') I'.m1
  have hg : g ≫ conj (xOf y) (xOf y') f.left = ψ.left ≫ g' := by
    have := hψ₁ (g ≫ (swap _).hom) (g' ≫ (swap _).hom) (by rw [Category.assoc, swap_hom_fst]; exact g₁)
      (by rw [Category.assoc, swap_hom_snd]; exact g₂) (by rw [Category.assoc, swap_hom_fst]; exact g₁')
      (by rw [Category.assoc, swap_hom_snd]; exact g₂')
    rw [conj_apply, ← Category.assoc, ← Category.assoc]
    exact (Iso.comp_inv_eq _).2 (this.trans (Category.assoc _ _ _).symm)
  generalize conj (xOf y) (xOf y') f.left = Ψ at β hβ hrig hcar hg
  have φ₀ : ∀ {Z : Scheme.{0}} (r : Z ⟶ I.t'.G.left), (r ≫ g) ≫ isoφ Xo.univ.t.G Ψ 0 = r ≫ I.m1.φ := fun r => by
    rw [Category.assoc]; exact congrArg (r ≫ ·) g₁
  have φ₁ : ∀ {Z : Scheme.{0}} (r : Z ⟶ I.t'.G.left),
      (r ≫ g) ≫ isoφ Xo.univ.t.G Ψ 1 = (r ≫ ψ.left) ≫ I'.m1.φ := fun r => by
    rw [← g₁', Category.assoc, Category.assoc, ← reassoc_of% hg]; rfl
  have hb : ∀ {Z : Scheme.{0}} (r : Z ⟶ I.t'.G.left) (z : Z) j j', I.m1.φ (r z) ∈ Xo.univ.t.PP.L.U j →
      I'.m1.φ (ψ.left (r z)) ∈ Xo.univ.t.PP.L.U j' →
      (r ≫ g) z ∈ LB.wchart Xo.univ.t.PP.L (isoφ Xo.univ.t.G Ψ) ![j, j'] := fun r z j j' hj hj' =>
    Set.mem_iInter.2 fun k => by
      fin_cases k
      · exact (congrArg (fun q => q z ∈ Xo.univ.t.PP.L.U j) (φ₀ r)).mpr hj
      · exact (congrArg (fun q => q z ∈ Xo.univ.t.PP.L.U j') (φ₁ r)).mpr hj'
  let b : Xo.univ.t.PP.L.ι → Xo.univ.t.PP.L.ι → PtUnit I.t'.G.left := fun j j' _ r z =>
    gm (r ≫ g) z (LB.wchart Xo.univ.t.PP.L (isoφ Xo.univ.t.G Ψ) ![j, j']) (β.s ![j, j'])
  have bv : ∀ {Z : Scheme.{0}} (r : Z ⟶ I.t'.G.left) (z : Z) J,
      val β (r ≫ g) z J = b (J (r ≫ I.m1.φ)) (J ((r ≫ ψ.left) ≫ I'.m1.φ)) _ r z := fun r z J =>
    val_of β _ z J _ fun k => by
      fin_cases k
      exacts [congrArg J (φ₀ r), congrArg J (φ₁ r)]
  let eK : Sp T.Fr ⟶ I.t'.G.left := eSec I.t'.G
  have eψ : eK ≫ ψ.left = eSec I'.t'.G := congrArg (fun z => z.left) (IsMonHom.one_hom ψ)
  have eF : eSec I.G.G ≫ F.left = eSec I'.G.G := congrArg (fun z => z.left) (IsMonHom.one_hom F)
  have hB := exists_units_quot Xo.univ.t.PP.isLB ((IntegralGenerator.rigIso_iff _ _).1 I.rig1).1
    ((IntegralGenerator.rigIso_iff _ _).1 I'.rig1).1 I.rig2 I'.rig2 hψ₂ eK rfl eψ eF ((M : ℤ) ^ 2) b
    (fun j j' => by
      refine Rep.pull g (LB.wchart Xo.univ.t.PP.L (isoφ Xo.univ.t.G Ψ) ![j, j']) (fun z hz => ?_) _
      exact hb (𝟙 _) z _ _ hz.1 hz.2)
    (fun z j j' i i' hj hj' hi hi' => by
      have e₁ := gen_trans hβ (𝟙 _ ≫ g) z (hb (𝟙 _) z _ _ hj hj') (hb (𝟙 _) z _ _ hi hi')
      rw [trF, Fin.prod_univ_two, φ₀, φ₁] at e₁
      exact e₁)
    (fun z κ κ' hκ hκ' => by
      choose J hJ using fun χ : Sp T.Fr ⟶ Xo.univ.t.G.left => exists_chart Xo.univ.t.PP.isLB (χ z)
      refine ⟨J (eK ≫ I.m1.φ), J ((eK ≫ ψ.left) ≫ I'.m1.φ), hJ _, hJ _, ?_⟩
      have c₁ : eK ≫ I.m1.φ = xOf y ≫ eSec _ := I.m1.cm.e_comm.trans (congrArg (· ≫ _) I.m1.base)
      have c₂ : (eK ≫ ψ.left) ≫ I'.m1.φ = xOf y' ≫ eSec _ :=
        (congrArg (· ≫ _) eψ).trans (I'.m1.cm.e_comm.trans (congrArg (· ≫ _) I'.m1.base))
      have c₃ : 𝟙 _ ≫ (ptSecT Xo.univ.t.G (1 : Over.mk (xOf y) ⟶ _)).left = eK ≫ g := by
        refine gx_ext ?_ ?_
        · rw [Category.assoc, Category.assoc, g₂, ptSecT, lift_l_fst]
          exact (Category.id_comp _).trans (Over.w η[I.t'.G]).symm
        · rw [Category.assoc, Category.assoc, g₁, ptSecT, lift_l_snd, c₁]
          exact Category.id_comp _
      have e₁ := (val_pull hJ _ _ _).symm.trans ((val_corr hJ hrig (𝟙 _)).trans (val_mul hJ _ _ _))
      have e₂ := (bv eK z J).symm.trans ((congrArg (fun q => val β q z J) c₃).symm.trans (e₁.trans
        (congrArg₂ (· * ·) (val_rigT (Over.mk (xOf y)) _ (𝟙 _) z hJ) (val_rigT (Over.mk (xOf y')) _ (𝟙 _) z hJ))))
      have r₁ := rigVal_eq I.rig1 eK rfl z _ κ (hJ (eK ≫ I.m1.φ)) hκ
      have r₃ := rigVal_eq I'.rig1 _ eψ z _ κ' (hJ ((eK ≫ ψ.left) ≫ I'.m1.φ)) hκ'
      have v₁ := (val_of (φ := fun _ : PUnit => eSec Xo.univ.t.G) (ε := fun _ => 1) Xo.univ.t.PP.rig
        (xOf y) z J _ (fun _ => congrArg J c₁.symm)).trans r₁
      have v₂ := (val_of (φ := fun _ : PUnit => eSec Xo.univ.t.G) (ε := fun _ => 1) Xo.univ.t.PP.rig
        (xOf y') z J _ (fun _ => congrArg J c₂.symm)).trans r₃
      rw [Category.id_comp, Category.id_comp] at e₂
      exact e₂.trans (congrArg₂ (· * ·) (congrArg (· ^ _) v₁) (congrArg (· ^ (-1 : ℤ)) v₂)))
  refine not_vanish I'.G.G I'.G.semi I'.θ I'.θgen hN fun x hx ν' hν' => ?_
  rw [← hFF] at hν'
  obtain ⟨ν, hν⟩ := exists_chart I.G.PP.isLB (F'.left x)
  obtain ⟨B, hB⟩ := hB ν' ν
  have l₂ : F.left ⁻¹ᵁ I'.G.PP.L.U ν' ⊓ I.G.PP.L.U ν ≤
      LB.wchart I.G.PP.L (fun _ : Fin 1 => 𝟙 I.G.G.left) fun _ => ν := fun z hz => Set.mem_iInter.2 fun _ => hz.2
  have := I.G.semi.smooth
  refine notMem_basicOpen_of_generic I.m2.cart.1 ((F.left.appLE _ _ inf_le_left).hom (I'.θ.f ν'))
    (B.val * (I.G.G.left.presheaf.map (homOfLE l₂).op).hom (σ.f fun _ => ν)) ha (fun z hz => ?_) (x := F'.left x)
    ((congrArg (fun q => q x) (Over.w F')).trans hx) ?_
  · obtain ⟨κ, hκ⟩ := exists_chart I.t'.PP.isLB z
    obtain ⟨κ', hκ'⟩ := exists_chart I'.t'.PP.isLB (ψ.left z)
    choose J hJ using fun χ : I.t'.G.left ⟶ Xo.univ.t.G.left => exists_chart Xo.univ.t.PP.isLB (χ z)
    have e₁ := hB z (J (𝟙 _ ≫ I.m1.φ)) (J ((𝟙 _ ≫ ψ.left) ≫ I'.m1.φ)) κ κ' hz (hJ _) (hJ _) hκ hκ'
    obtain ⟨τ, t₁, t₂⟩ := tie_pt I g₁ g₂ hσ (𝟙 _) z hJ ν κ hz.2 hκ
    obtain ⟨τ', u₁, u₂⟩ := theta_pt I' g₁' g₂' (𝟙 _ ≫ ψ.left) z _ ν' κ' (hJ ((𝟙 _ ≫ ψ.left) ≫ I'.m1.φ))
      ((congrArg (fun q => q z ∈ I'.G.PP.L.U ν') hψ₂).mpr hz.1) hκ'
    have c₁ : (𝟙 _ ≫ g) ≫ Ψ = (𝟙 _ ≫ ψ.left) ≫ g' := by rw [Category.assoc, hg, Category.assoc]
    have c₂ : ((𝟙 _ ≫ ψ.left) ≫ g') ≫ (snd (Over.mk (xOf y')) Xo.univ.t.G).left = (𝟙 _ ≫ ψ.left) ≫ I'.m1.φ := by
      rw [Category.assoc, g₁']
    have c₃ : ((𝟙 _ ≫ ψ.left) ≫ g') ≫ (fst (Over.mk (xOf y')) Xo.univ.t.G).left = I.t'.G.hom := by
      rw [Category.assoc, g₂', Category.id_comp, Over.w]
    have e₂ := hcar.val (𝟙 _ ≫ g) z hJ
    have e₃ := sv_smul (T := Over.mk (xOf y')) (a := toΓ _ a) hs'' ((𝟙 _ ≫ ψ.left) ≫ g') z hJ
    have e₄ := (sval_of (φ := fun _ : Fin 1 => (snd (Over.mk (xOf y')) Xo.univ.t.G).left) (ε := fun _ => 1) y'.1.s
      ((𝟙 _ ≫ ψ.left) ≫ g') z J _ (fun _ => congrArg J c₂)).trans u₁
    rw [c₃] at e₃
    replace e₃ := e₃.trans (congrArg₂ (· * ·) (rfl : _ = cst I.t'.G.hom z a) e₄)
    rw [c₁, e₃, t₁, bv] at e₂
    rw [Category.assoc, hψ₂, Category.id_comp (I.m2.φ ≫ _)] at u₂
    rw [Category.id_comp I.m2.φ] at t₂
    exact (congrArg₂ (· * ·) rfl ((gs_appLE _ _ _ _ _ z hz _).trans u₂)).trans ((units_mul_relation_rearrange_commRing e₂).trans
      ((gs_mul _ z _ hz _ _).trans (congrArg₂ (· * ·) ((gs_unit _ z _ hz _).trans (congrArg Units.val e₁))
        ((gs_res _ z l₂ hz _).trans t₂))).symm)
  · rw [Scheme.basicOpen_appLE]
    exact ⟨⟨I'.G.G.left.basicOpen_le _ hν', hν⟩, hν'⟩
end GlobalTheory.HkIntegral.PullScalar
