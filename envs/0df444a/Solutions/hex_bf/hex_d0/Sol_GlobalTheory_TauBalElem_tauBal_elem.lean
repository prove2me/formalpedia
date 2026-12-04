-- Prove2me | solution 1 for GlobalTheory.TauBalElem.tauBal_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:05:50.468053+00:00
-- url     : https://prove2.me/submissions/4d210842-eccf-4a4d-94b2-31009058fde9

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_b2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TauBalPow
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointBalancedPowerLift
import Theorems.hex_60.hex_ef.Thm_GlobalTheory_TauBalElem_exists_unbox
import Theorems.hex_24.hex_5a.Thm_GlobalTheory_TauBalElem_formEq_elem
import Theorems.hex_8d.hex_13.Thm_GlobalTheory_TauBalElem_tau_zero_left
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_32.hex_d5.Thm_GlobalTheory_TauBalBox_tau_box
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_2b.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tauK_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_3e.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ros
import Theorems.hex_fb.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique
import Theorems.hex_68.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_ros
import Theorems.hex_5b.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_comp
import Theorems.hex_52.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_snd
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TauBalElem
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.TauBalBox
namespace GlobalTheory.TauBalElem
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (j : ℕ) (D D' : DegPre R) (pD : IsPowDeg D' D j), D.TauBimult → ∀ (f g : D.P.A ⟶ D.P.A) [IsMonHom f] [IsMonHom g] (a b : D.X → D.X), (∀ y, D.c (a y) = D.c y ≫ f) → (∀ y, D.c (b y) = D.c y ≫ g) → RosatiAdj D.P.A D.P.L f g → D.TauBal f g a b → ∀ (f' g' : D'.P.A ⟶ D'.P.A) (i l : Fin j), (∀ s, f' ≫ pD.pw.pr s = if s = i then pD.pw.pr l ≫ f else 1) → (∀ s, g' ≫ pD.pw.pr s = if s = l then pD.pw.pr i ≫ g else 1) → D'.TauBal f' g' (fun y => pD.xe.symm (Pi.single i (a (pD.xe y l)))) (fun y => pD.xe.symm (Pi.single l (b (pD.xe y i)))) := by
  intro hG R _ _ j D D' pD hB f g _ _ a b ca cb hr hT f' g' i l hf hg u' hu' hn' x x'
  obtain ⟨u, hu, hn⟩ := exists_ros hG D.P.isAb D.P.isLB f g hr
  have lin : ∀ (f : D.P.A ⟶ D.P.A) (f' : D'.P.A ⟶ D'.P.A) (a : D.X → D.X) (i l : Fin j),
      (∀ s, f' ≫ pD.pw.pr s = if s = i then pD.pw.pr l ≫ f else 1) → (∀ y, D.c (a y) = D.c y ≫ f) → ∀ x,
      cP D' (TK R) (pD.xe.symm (Pi.single i (a (pD.xe x l)))) = cP D' (TK R) x ≫ f' := by
    intro f f' a i l hf ca x
    apply pD.pw.lim.hom_ext
    rintro ⟨s⟩
    show cP D' (TK R) _ ≫ pD.pw.pr s = (cP D' (TK R) x ≫ f') ≫ pD.pw.pr s
    rw [cPoint_pr, AddEquiv.apply_symm_apply, Category.assoc, hf]
    by_cases hs : s = i
    · subst hs
      rw [if_pos rfl, Pi.single_eq_same, ← Category.assoc, cPoint_pr, cP, cP, ca, Category.assoc]
    · rw [if_neg hs, Pi.single_eq_of_ne hs, cPoint_zero, MonObj.comp_one]
  have one : ∀ (f : D.P.A ⟶ D.P.A) [IsMonHom f] (f' : D'.P.A ⟶ D'.P.A) (i l : Fin j),
      (∀ s, f' ≫ pD.pw.pr s = if s = i then pD.pw.pr l ≫ f else 1) → η[D'.P.A] ≫ f' = η[D'.P.A] := by
    intro f _ f' i l hf
    apply pD.pw.lim.hom_ext
    rintro ⟨s⟩
    show (η[D'.P.A] ≫ f') ≫ pD.pw.pr s = η[D'.P.A] ≫ pD.pw.pr s
    haveI := pD.pw.hom s
    haveI := pD.pw.hom l
    rw [Category.assoc, hf, IsMonHom.one_hom (pD.pw.pr s)]
    split_ifs
    · rw [IsMonHom.one_hom]
    · simp [Hom.one_def]
  let ρ : (D'.P.A ⊗ D'.P.A).left ⟶ (D.P.A ⊗ D.P.A).left :=
    (lift (fst D'.P.A D'.P.A ≫ pD.pw.pr l) (snd D'.P.A D'.P.A ≫ pD.pw.pr i)).left
  have hρ : ∀ {T : Over (Spec (CommRingCat.of R))} (p q : T ⟶ D'.P.A), (lift p q).left ≫ ρ =
      (lift (p ≫ pD.pw.pr l) (q ≫ pD.pw.pr i)).left := fun p q => by
    show (lift p q ≫ lift _ _).left = _
    rw [comp_lift, lift_fst_assoc, lift_snd_assoc]
  obtain ⟨t₀, ht₀, hv₀⟩ := exists_gen D.P.isLB (formEq_elem pD.pw f g f' g' i l hf hg) (LB.pullGen D.P.L _ _ u ρ)
    (pullGen_isGen _ _ _ _ hu _)
  obtain ⟨t, ht, hv⟩ := exists_unbox (pr := fun i => (pD.pw.pr i).left) D.P.isLB D'.P.isLB pD.w pD.w_gen
    (rosatiφ D'.P.A f' g') rosatiε t₀ ht₀
  have hv' : ∀ (Z : Scheme.{0}) (q : Z ⟶ (D'.P.A ⊗ D'.P.A).left) (y : Z) (J J'), Good D.P.L y J → Good D'.P.L y J' →
      (∏ k, om pD.w y J J' (q ≫ rosatiφ D'.P.A f' g' k) ^ rosatiε k) * val t q y J' = val u (q ≫ ρ) y J :=
    fun Z q y J J' hJ hJ' => (hv Z q y J J' hJ hJ').trans ((hv₀ Z q y J hJ).trans (val_pull hJ _ _ _))
  have sj : Function.Surjective ((snd D'.P.A D'.P.A).left ≫ D'.P.A.hom).appTop.hom :=
    surj_comp (surj_snd hG D'.P.isAb _) (hG _ _ D'.P.isAb).2
  have he : zero2 D'.P.A ≫ (snd D'.P.A D'.P.A).left ≫ D'.P.A.hom = 𝟙 _ := by
    rw [Over.w]; exact Over.w (lift η[D'.P.A] η[D'.P.A])
  refine corr_of_val D'.P.isLB fun y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := exists_good_at D.P.isLB y
  have uq := gen_unique D'.P.isLB _ (zero2 D'.P.A) he sj hu' ht (fun s I' hI' => by
      obtain ⟨I, hI⟩ := exists_good_at D.P.isLB s
      have o : (η[D'.P.A] : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ D'.P.A) = 1 := by simp [Hom.one_def]
      have p := prod_ros f' g' η[D'.P.A] η[D'.P.A] (om pD.w s I I')
      rw [one f f' i l hf, one g g' l i hg, show η[D'.P.A] * η[D'.P.A] = η[D'.P.A] by rw [o, _root_.mul_one]] at p
      have v' := val_corr hI' hn' (𝟙 _)
      rw [val_pull hI', Category.id_comp, val_one] at v'
      have v := val_corr hI hn (𝟙 _)
      rw [val_pull hI, Category.id_comp, val_one] at v
      have k := (congrArg₂ (· * ·) p rfl).symm.trans (hv' _ (zero2 D'.P.A) s I I' hI hI')
      haveI := pD.pw.hom i
      haveI := pD.pw.hom l
      rw [show zero2 D'.P.A ≫ ρ = _ from hρ _ _, IsMonHom.one_hom, IsMonHom.one_hom] at k
      have k' := k.trans v
      refine v'.trans (Eq.symm ?_)
      simpa using k') _ (D'.pt2 x x') y J' hJ'
  have p := prod_ros f' g' (cP D' (TK R) x) (cP D' (TK R) x') (om pD.w y J J')
  have key' := (congrArg₂ (· * ·) p uq.symm).symm.trans (hv' _ (D'.pt2 x x') y J J' hJ hJ')
  have t₁ := tau_box pD hJ hJ' (pD.xe.symm (Pi.single i (a (pD.xe x l)))) x'
  have t₂ := tau_box pD hJ hJ' x (pD.xe.symm (Pi.single l (b (pD.xe x' i))))
  rw [lin f f' a i l hf ca, AddEquiv.apply_symm_apply, Finset.prod_eq_single i (fun s _ hs => by
    rw [Pi.single_eq_of_ne hs, tau_zero_left hB hJ]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same] at t₁
  rw [lin g g' b l i hg cb, AddEquiv.apply_symm_apply, Finset.prod_eq_single l (fun s _ hs => by
    rw [Pi.single_eq_of_ne hs, tauK_symm hJ, tau_zero_left hB hJ]) (fun h => absurd (Finset.mem_univ _) h),
    Pi.single_eq_same] at t₂
  have E := val_corr hJ (hT u hu hn (pD.xe x l) (pD.xe x' i)) (𝟙 _)
  rw [val_mul hJ, val_pull hJ, Category.id_comp] at E
  have z : D'.pt2 x x' ≫ ρ = D.pt2 (pD.xe x l) (pD.xe x' i) := by
    refine (hρ _ _).trans ?_
    rw [Category.assoc, Category.assoc, pD.c_pr, pD.c_pr]; rfl
  rw [← z, ← t₁, ← t₂, ← key'] at E
  rw [val_mul hJ', val_pull hJ', Category.id_comp]
  have E' := congrArg Additive.ofMul E
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv] at E' ⊢
  rw [← sub_eq_zero] at E' ⊢
  refine Eq.trans ?_ E'
  abel
end GlobalTheory.TauBalElem
