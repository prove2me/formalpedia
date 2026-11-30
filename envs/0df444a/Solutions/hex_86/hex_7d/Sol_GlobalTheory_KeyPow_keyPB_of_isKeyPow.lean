-- Prove2me | solution 1 for GlobalTheory.KeyPow.keyPB_of_isKeyPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:23:46.85269+00:00
-- url     : https://prove2.me/submissions/c4c3989d-0bb8-4b75-bdfa-22bf8f8dd6c0

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Theorems.hex_e3.hex_31.Thm_GlobalTheory_KeyPow_pow_left_ext
import Theorems.hex_1c.hex_a9.Thm_GlobalTheory_KeyPow_exists_isGrpPullback_pow
import Theorems.hex_39.hex_97.Thm_GlobalTheory_KeyPow_mem_wchart_iff
import Theorems.hex_7f.hex_4a.Thm_GlobalTheory_KeyPow_exists_boxIso
import Theorems.hex_3b.hex_83.Thm_GlobalTheory_KeyPow_exists_conjIso
import Theorems.hex_3a.hex_67.Thm_GlobalTheory_KeyPow_eSec_pr
import Theorems.hex_de.hex_28.Thm_GlobalTheory_KeyPow_gm_boxRig
import Theorems.hex_8e.hex_b6.Thm_GlobalTheory_KeyPow_gs_box_of_appLE
import Theorems.hex_2f.hex_80.Thm_GlobalTheory_KeyPow_gs_pull_of_appLE
import Theorems.hex_94.hex_2f.Thm_GlobalTheory_KeyPow_appLE_eq_of_stalk
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_c9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_maps_pt
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.KeyPow
namespace GlobalTheory.KeyPow
theorem _root_.solution : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') (x y : KeyIn R) (x' y' : KeyIn R')
    (j : ℕ), KeyPB x' x f → GlobalTheory.KeyPow.IsKeyPow y x j → GlobalTheory.KeyPow.IsKeyPow y' x' j → KeyPB y' y f := by
  rintro R R' _ _ f x y x' y' j ⟨φ, he, w, hg, F, hφ, hw, hr, hth, hF₁, hF₂, hv⟩ ⟨p, hp, pr, pth, pv⟩
    ⟨p', hp', pr', pth', pv'⟩
  have := x.P.isAb.comm
  have := y.P.isAb.comm
  have := x'.P.isAb.comm
  have := y'.P.isAb.comm
  obtain ⟨ψ, hψ, hc⟩ := exists_isGrpPullback_pow hφ p.toIsPowGrp p'.toIsPowGrp
  obtain ⟨u, hu, hu'⟩ := exists_boxIso hc w ((isGen_iff w).1 hw)
  obtain ⟨W, hW, hW'⟩ := exists_conjIso (DVR.linComb_isLB _ x.P.isLB _ _) y.P.isLB (DVR.linComb_isLB _ x'.P.isLB _ _)
    y'.P.isLB u hu p.w p.w_gen p'.w p'.w_gen
  have heψ : eSec y'.P.A ≫ ψ = spMap f ≫ eSec y.P.A := PolBaseChange.eSec_comm hψ
  have hgy : y'.P.g = y.P.g := by rw [← hp, ← hp', hg]
  have hFe : spMap F ≫ (epsR R).hom = (epsR R').hom ≫ spMap f := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext hF₁
  refine ⟨ψ, heψ, W, hgy, F, hψ, (isGen_iff W).2 hW, ?_, appLE_eq_of_stalk W y.th y'.th fun z b b' hb hb' => ?_,
    hF₁, hF₂, fun n => ?_⟩
  · refine (maps_iff W _ (fun _ => eSec y.P.A) _ y'.rig y.rig (spMap f) _ (rigPull_le ψ _ heψ y.P.L) (fun _ => rfl)).2 ?_
    have hx := (maps_iff w _ (fun _ => eSec x.P.A) _ x'.rig x.rig (spMap f) _ (rigPull_le φ _ he x.P.L)
      (fun _ => rfl)).1 hr
    intro Z r z b b' hb hb'
    obtain ⟨c, hcx⟩ := exists_chart x.P.isLB (φ (eSec x'.P.A (r z)))
    obtain ⟨c', hcx'⟩ := exists_chart x'.P.isLB (eSec x'.P.A (r z))
    have hc₁ : eSec x.P.A ((r ≫ spMap f) z) ∈ x.P.L.U c := (congrArg (fun q => q (r z) ∈ x.P.L.U c) he).mp hcx
    have hb₁ : eSec y.P.A ((r ≫ spMap f) z) ∈ y.P.L.U (b PUnit.unit) :=
      (congrArg (fun q => q (r z) ∈ y.P.L.U (b PUnit.unit)) heψ).mp (hb PUnit.unit)
    have m₁ : eSec y.P.A ((r ≫ spMap f) z) ∈ (Out.boxLB x.P.L p.pr).U (fun _ => c) := mem_wchart_iff.2 fun i =>
      (congrArg (fun q => q ((r ≫ spMap f) z) ∈ x.P.L.U c) (eSec_pr p.toIsPowGrp i)).mpr hc₁
    have m₂ : eSec y'.P.A (r z) ∈ (Out.boxLB x'.P.L p'.pr).U (fun _ => c') := mem_wchart_iff.2 fun i =>
      (congrArg (fun q => q (r z) ∈ x'.P.L.U c') (eSec_pr p'.toIsPowGrp i)).mpr hcx'
    have m₃ : ψ ((r ≫ eSec y'.P.A) z) ∈ (Out.boxLB x.P.L p.pr).U (fun _ => c) :=
      (congrArg (fun q => q (r z) ∈ (Out.boxLB x.P.L p.pr).U (fun _ => c)) heψ).mpr m₁
    have e₁ := (gm_boxRig p.toIsPowGrp x.P.L x.rig (r ≫ spMap f) z c hc₁).symm.trans
      (gm_maps_pt pr (r ≫ spMap f) z (fun _ => c) (b PUnit.unit) m₁ hb₁)
    have e₂ := (gm_boxRig p'.toIsPowGrp x'.P.L x'.rig r z c' hcx').symm.trans
      (gm_maps_pt pr' r z (fun _ => c') (b' PUnit.unit) m₂ (hb' PUnit.unit))
    have e₃ := hx Z r z (fun _ => c) (fun _ => c') (fun _ => hcx) (fun _ => hcx')
    have e₄ := hW' Z (r ≫ eSec y'.P.A) z (fun _ => c) (fun _ => c') (b PUnit.unit) (b' PUnit.unit) m₃ m₂
      (hb PUnit.unit) (hb' PUnit.unit)
    rw [hu' Z (r ≫ eSec y'.P.A) z _ _ m₃ m₂, Category.assoc, heψ, ← Category.assoc] at e₄
    simp only [Category.assoc, eSec_pr p'.toIsPowGrp] at e₄
    rw [Fintype.prod_unique, zpow_one] at e₃ ⊢
    rw [e₃, Finset.prod_mul_distrib, e₂, ← _root_.mul_assoc, Category.assoc] at e₁
    exact (mul_left_cancel (e₁.symm.trans ((congrArg (· * _) e₄.symm).trans (_root_.mul_assoc _ _ _))))
  · choose c hcx using fun i => exists_chart x.P.isLB (φ ((p'.pr i).left z))
    choose c' hcx' using fun i => exists_chart x'.P.isLB ((p'.pr i).left z)
    have m₁ : ψ z ∈ LB.wchart x.P.L (fun i => (p.pr i).left) c := mem_wchart_iff.2 fun i =>
      (congrArg (fun q => q z ∈ x.P.L.U (c i)) (hc i)).mp (hcx i)
    have m₂ : z ∈ LB.wchart x'.P.L (fun i => (p'.pr i).left) c' := mem_wchart_iff.2 hcx'
    have e₁ := gs_box_of_appLE p.w x.th y.th pth (𝟙 _ ≫ ψ) z c b m₁ hb
    have e₂ := gs_box_of_appLE p'.w x'.th y'.th pth' (𝟙 _) z c' b' m₂ hb'
    have e₃ := fun i => gs_pull_of_appLE w x.th x'.th hth (𝟙 _ ≫ (p'.pr i).left) z (c i) (c' i) (hcx i) (hcx' i)
    have e₄ := hW' _ (𝟙 _) z c c' b b' m₁ m₂ hb hb'
    rw [hu' _ (𝟙 _) z c c' m₁ m₂] at e₄
    have e₅ : ∀ i, (𝟙 _ ≫ ψ) ≫ (p.pr i).left = (𝟙 _ ≫ (p'.pr i).left) ≫ φ := fun i => by
      rw [Category.assoc, Category.assoc, hc]
    simp only [e₅, e₃] at e₁
    rw [Finset.prod_mul_distrib, e₂, ← Units.coe_prod, ← _root_.mul_assoc, ← Units.val_mul, ← e₄, Units.val_mul,
      _root_.mul_assoc] at e₁
    exact ((Units.mul_right_inj _).1 e₁).symm
  · obtain ⟨⟨i, k⟩, rfl⟩ : ∃ q : Fin j × Fin x'.P.g, (finProdFinEquiv q).cast hp' = n :=
      ⟨finProdFinEquiv.symm (n.cast hp'.symm), by rw [Equiv.apply_symm_apply]; rfl⟩
    have hn : ((finProdFinEquiv (i, k)).cast hp').cast hgy = (finProdFinEquiv (i, k.cast hg)).cast hp :=
      Fin.ext (by simp only [Fin.val_cast, finProdFinEquiv_apply_val, hg])
    rw [hn]
    refine pow_left_ext p.toIsPowGrp ?_ fun i' => ?_
    · rw [Category.assoc, hψ.1.w, ← Category.assoc, Over.w, Category.assoc, Over.w, hFe]
    · rw [Category.assoc, ← hc, ← Category.assoc, Category.assoc (spMap F), ← Over.comp_left, ← Over.comp_left, pv, pv']
      split_ifs
      · exact hv k
      · show ((epsR R').hom ≫ eSec x'.P.A) ≫ φ = spMap F ≫ (epsR R).hom ≫ eSec x.P.A
        rw [Category.assoc, he, ← Category.assoc, ← hFe, Category.assoc]
end GlobalTheory.KeyPow
