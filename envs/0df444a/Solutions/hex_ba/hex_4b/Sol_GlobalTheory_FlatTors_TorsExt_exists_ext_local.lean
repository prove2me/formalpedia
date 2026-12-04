-- Prove2me | solution 1 for GlobalTheory.FlatTors.TorsExt.exists_ext_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:16:36.628229+00:00
-- url     : https://prove2.me/submissions/d7e4758d-f5f4-418d-a468-bd281c8238c2

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionDescentFiniteEtaleCover
import Theorems.hex_da.hex_6d.Thm_GlobalTheory_FlatTors_TorsExt_exists_chart
import Theorems.hex_10.hex_39.Thm_GlobalTheory_FlatTors_TorsExt_spH_comp
import Theorems.hex_0f.hex_a3.Thm_GlobalTheory_FlatTors_TorsExt_exists_ext_affine
import Theorems.hex_65.hex_e2.Thm_GlobalTheory_FlatTors_TorsExt_tors_univ
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatTors GlobalTheory.FlatTors.TorsExt
variable {R : Type} [CommRing R] [IsDomain R] {W : (Sp R).Opens} {G : Over (Sp R)} [GrpObj G] {k : ℕ}
namespace GlobalTheory.FlatTors.TorsExt
theorem _root_.solution [IsCommMonObj G] [IsSeparated G.hom] (hG : TorsFiniteFlat G W k) (N : Over W.toScheme)
    (hN : FinFlatEt N) (hs : Surjective N.hom) (u : genPart (overW W N) ⟶ G) (d : overW W (N ⊗ N) ⟶ G)
    (hu : u ^ k = 1) (hd : d ^ k = 1)
    (H : ∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F]
      (a b : TF (R := R) F ⟶ genPart (overW W N)) (c : TF (R := R) F ⟶ overW W (N ⊗ N)),
      c ≫ (Over.map W.ι).map (fst N N) = a ≫ genι _ → c ≫ (Over.map W.ι).map (snd N N) = b ≫ genι _ →
      a ≫ u = (b ≫ u) * (c ≫ d))
    (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] [IsIntegrallyClosed S] [Algebra R S]
    [Algebra S (FractionRing R)] [IsScalarTower R S (FractionRing R)] [IsFractionRing S (FractionRing R)]
    (j : Sp S ⟶ W.toScheme) (hj : j ≫ W.ι = spMap (algebraMap R S)) :
    ∃ (T : Scheme.{0}) (g : T ⟶ N.left) (q : T ⟶ Sp S), IsPullback g q N.hom j ∧
      ∃ (e : (genPart (overW W N)).left ⟶ T) (v : T ⟶ G.left), e ≫ g = (genι _).left ∧
        v ≫ G.hom = g ≫ (overW W N).hom ∧ e ≫ v = u.left := by
  obtain ⟨Z, n, hZ, -, hn, univ⟩ := hG
  obtain ⟨hN1, hN2, hN3⟩ := hN
  obtain ⟨B, _, _, g, hg⟩ := exists_chart N.hom S j
  obtain ⟨C, _, _, z, hz⟩ := exists_chart Z.hom S j
  let K := FractionRing R
  let σ : Sp S ⟶ Sp R := j ≫ W.ι
  have : Module.Finite S B := RingHom.finite_algebraMap.1 ((IsFinite.SpecMap_iff _).1
    (MorphismProperty.of_isPullback (P := @IsFinite) hg hN1))
  have : Module.Finite S C := RingHom.finite_algebraMap.1 ((IsFinite.SpecMap_iff _).1
    (MorphismProperty.of_isPullback (P := @IsFinite) hz hZ))
  have : Module.Flat S B := RingHom.flat_algebraMap_iff.1 (Flat.SpecMap_iff.1
    (MorphismProperty.of_isPullback (P := @Flat) hg hN2))
  have : Module.FinitePresentation S B := Module.finitePresentation_of_finite S B
  have : Module.Projective S B := Module.Flat.projective_of_finitePresentation
  have hK : spMap (algebraMap S K) ≫ σ = jK R := by
    simp only [σ]
    rw [hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hA0 := (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct S K B)).flip.paste_horiz hg
  have hA1 : IsPullback (spMap (algebraMap S K) ≫ j) (𝟙 _) W.ι (jK R) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [Category.id_comp, Category.assoc]; exact hK⟩
  have hA : IsPullback (spMap (Algebra.TensorProduct.includeRight : B →ₐ[S] K ⊗[S] B).toRingHom ≫ g)
      (spMap (algebraMap K (K ⊗[S] B))) (overW W N).hom (jK R) := by
    have := hA0.paste_vert hA1
    rw [Category.comp_id] at this
    exact this
  have : Algebra.Etale K (K ⊗[S] B) := by
    rw [← RingHom.etale_algebraMap]
    refine (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (algebraMap K (K ⊗[S] B)))).1 ?_
    change Etale (spMap (algebraMap K (K ⊗[S] B)))
    rw [← hA.isoPullback_hom_snd]
    infer_instance
  have : Nontrivial (K ⊗[S] B) := by
    obtain ⟨y, -⟩ := (MorphismProperty.of_isPullback (P := @Surjective) hA0 hs).surj (IsLocalRing.closedPoint K)
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨y⟩
  let gO : spO σ B ⟶ overW W N := Over.homMk g (by
    change g ≫ N.hom ≫ W.ι = _ ≫ j ≫ W.ι
    rw [← Category.assoc, hg.w, Category.assoc])
  let zO : spO σ C ⟶ overW W Z := Over.homMk z (by
    change z ≫ Z.hom ≫ W.ι = _ ≫ j ≫ W.ι
    rw [← Category.assoc, hz.w, Category.assoc])
  let EO : spO σ (K ⊗[S] B) ⟶ genPart (overW W N) := Over.homMk hA.isoPullback.hom (by
    change hA.isoPullback.hom ≫ pullback.fst _ _ ≫ _ = _
    rw [← Category.assoc, hA.isoPullback_hom_fst]
    exact Over.w (spH σ (Algebra.TensorProduct.includeRight : B →ₐ[S] K ⊗[S] B) ≫ gO))
  have hEO : EO ≫ genι _ = spH σ Algebra.TensorProduct.includeRight ≫ gO :=
    Over.OverMorphism.ext hA.isoPullback_hom_fst
  let hB : ∀ φ : B →ₐ[S] B ⊗[S] B, Over.mk (spMap (algebraMap S (B ⊗[S] B)) ≫ j) ⟶ N := fun φ =>
    Over.homMk (spH σ φ ≫ gO).left (by
      rw [← cancel_mono W.ι, Category.assoc]
      exact (Over.w (spH σ φ ≫ gO)).trans (Category.assoc _ _ _).symm)
  let l := lift (hB Algebra.TensorProduct.includeLeft) (hB Algebra.TensorProduct.includeRight)
  let lO : spO σ (B ⊗[S] B) ⟶ overW W (N ⊗ N) := Over.homMk l.left (by
    change l.left ≫ (N ⊗ N).hom ≫ W.ι = _ ≫ j ≫ W.ι
    rw [← Category.assoc, Over.w l]
    exact Category.assoc _ _ _)
  have hl1 : lO ≫ (Over.map W.ι).map (fst N N) = spH σ Algebra.TensorProduct.includeLeft ≫ gO :=
    Over.OverMorphism.ext (congrArg CommaMorphism.left (lift_fst (hB Algebra.TensorProduct.includeLeft)
      (hB Algebra.TensorProduct.includeRight)) :)
  have hl2 : lO ≫ (Over.map W.ι).map (snd N N) = spH σ Algebra.TensorProduct.includeRight ≫ gO :=
    Over.OverMorphism.ext (congrArg CommaMorphism.left (lift_snd (hB Algebra.TensorProduct.includeLeft)
      (hB Algebra.TensorProduct.includeRight)) :)
  obtain ⟨v, hv⟩ := exists_ext_affine σ K B C G k (zO ≫ n) (by rw [← MonObj.comp_pow, hn]; simp)
    (fun A _ _ x hx => by
      obtain ⟨h, ⟨h1, h2⟩, h3⟩ := tors_univ univ _ (spMap (algebraMap S A) ≫ j) (Category.assoc _ _ _) x hx
      obtain ⟨φ, hφ⟩ := Spec.map_surjective (hz.lift h _ h1)
      have e1 : Spec.map φ ≫ z = h := by rw [hφ, hz.lift_fst]
      have e2 : Spec.map φ ≫ spMap (algebraMap S C) = spMap (algebraMap S A) := by rw [hφ, hz.lift_snd]
      rw [← Spec.map_comp] at e2
      have e3 := congrArg CommRingCat.Hom.hom (Spec.map_injective e2)
      let φ' : C →ₐ[S] A := ⟨φ.hom, fun s => DFunLike.congr_fun e3 s⟩
      refine ⟨φ', Over.OverMorphism.ext ?_, fun ψ hψ => ?_⟩
      · change Spec.map φ ≫ z ≫ n.left = x.left
        rw [← Category.assoc, e1, h2]
      · have w1 : spMap ψ.toRingHom ≫ spMap (algebraMap S C) = spMap (algebraMap S A) := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          congr 2
          exact ψ.comp_algebraMap
        have e4 : spMap ψ.toRingHom ≫ z = h := h3 _ ⟨by
          rw [Category.assoc, hz.w, ← Category.assoc, w1], by
          rw [Category.assoc]; exact congrArg CommaMorphism.left hψ⟩
        have e5 : spMap ψ.toRingHom = Spec.map φ := hz.hom_ext (by rw [e4, e1]) (by
          rw [w1, ← Spec.map_comp, e2])
        have e6 := congrArg CommRingCat.Hom.hom (Spec.map_injective e5)
        exact AlgHom.ext fun c => DFunLike.congr_fun e6 c)
    (EO ≫ u) (lO ≫ d) (by rw [← MonObj.comp_pow, hu]; simp) (by rw [← MonObj.comp_pow, hd]; simp)
    (fun F _ _ _ _ _ a b => by
      let i : spO σ F ⟶ TF (R := R) F := Over.homMk (𝟙 _) (by
        change 𝟙 _ ≫ spMap (algebraMap K F) ≫ jK R = spMap (algebraMap S F) ≫ σ
        rw [Category.id_comp, ← hK, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq])
      let i' : TF (R := R) F ⟶ spO σ F := Over.homMk (𝟙 _) (by
        have := Over.w i
        exact (Category.id_comp _).trans (this.symm.trans (Category.id_comp _)))
      have hi : i ≫ i' = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
      have h := H F (i' ≫ spH σ a ≫ EO) (i' ≫ spH σ b ≫ EO)
        (i' ≫ spH σ (Algebra.TensorProduct.productMap (a.comp Algebra.TensorProduct.includeRight)
          (b.comp Algebra.TensorProduct.includeRight)) ≫ lO)
        (by simp only [Category.assoc, hl1, hEO]
            simp only [← Category.assoc (spH σ _), ← spH_comp, Algebra.TensorProduct.productMap_left])
        (by simp only [Category.assoc, hl2, hEO]
            simp only [← Category.assoc (spH σ _), ← spH_comp, Algebra.TensorProduct.productMap_right])
      have h' := congrArg (i ≫ ·) h
      simp only [MonObj.comp_mul, Category.assoc, reassoc_of% hi] at h'
      exact h')
  refine ⟨_, g, _, hg, hA.isoPullback.inv ≫ (spH σ Algebra.TensorProduct.includeRight).left, v.left, ?_, ?_, ?_⟩
  · rw [Category.assoc, Iso.inv_comp_eq]
    exact (congrArg CommaMorphism.left hEO).symm
  · exact (Over.w v).trans (Over.w gO).symm
  · rw [Category.assoc, Iso.inv_comp_eq]
    exact congrArg CommaMorphism.left hv
end GlobalTheory.FlatTors.TorsExt
