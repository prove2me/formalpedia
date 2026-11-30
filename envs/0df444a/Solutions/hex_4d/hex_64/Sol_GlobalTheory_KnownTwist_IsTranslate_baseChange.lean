-- Prove2me | solution 1 for GlobalTheory.KnownTwist.IsTranslate.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:33:29.592104+00:00
-- url     : https://prove2.me/submissions/75edaa91-4d79-4345-924d-7115f19ff1d8

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_a1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyNormalFormDetRatioTwoTorsionTranslateStatement
import Definitions.hex_66.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfPolarizedPullbackStatement
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedIsoPullbackMulByM
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOrigin
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslate
import Theorems.hex_aa.hex_dc.Thm_GlobalTheory_KnownTwist_pmaps_val
import Theorems.hex_72.hex_5f.Thm_GlobalTheory_KnownTwist_exists_square
import Theorems.hex_6a.hex_16.Thm_GlobalTheory_KnownTwist_eSec_trl
import Theorems.hex_c9.hex_89.Thm_GlobalTheory_KnownTwist_comp_sq
import Theorems.hex_05.hex_05.Thm_GlobalTheory_KnownTwist_eSec_sq
import Theorems.hex_3e.hex_b0.Thm_GlobalTheory_KnownTwist_sq_comm
import Theorems.hex_55.hex_b4.Thm_GlobalTheory_KnownTwist_trl_comm
import Theorems.hex_69.hex_40.Thm_GlobalTheory_KnownTwist_exists_pt
import Theorems.hex_02.hex_93.Thm_GlobalTheory_KnownTwist_gm_spMap_unitOn
import Theorems.hex_c6.hex_92.Thm_GlobalTheory_KeyCancel_appLE_eq_iff_stalk
import Theorems.hex_1f.hex_0c.Thm_GlobalTheory_KeyCancel_dualNumber_ringHom_ext
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_0b.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_gen_move
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.KnownTwist
open GlobalTheory.KeyEq (trl IsTrl)
namespace GlobalTheory.KnownTwist
namespace IsTranslate
theorem _root_.solution {K : Type} [CommRing K] {y' y : KeyIn K} {t : 𝟙_ (Over (Sp K)) ⟶ y.P.A} {ν : Kˣ}
    (H : IsTranslate y' y t ν) {f : K →+* ℂ} {x' x : KeyIn ℂ} (h' : KeyPB x' y' f) (h : KeyPB x y f) :
    ∃ p, IsTrl x' x p (Units.map f.toMonoidHom ν) := by
  obtain ⟨e, hg₀, w₀, mu₀, rp₀, ht, he, hw₀, hmu₀, hrp₀, hv₀, hs₀, hr₀, m₀, m₁⟩ := H
  obtain ⟨φ, hφe, v, hg, F, hc, hv, hr, hs, hF, hFe, hb⟩ := h
  obtain ⟨φ', hφe', v', hg', F', hc', hv', hr', hs', hF', hFe', hb'⟩ := h'
  obtain rfl : F = F' := KeyCancel.dualNumber_ringHom_ext (fun a => (hF a).trans (hF' a).symm) (hFe.trans hFe'.symm)
  change eSec x.P.A ≫ φ = baseMap f ≫ eSec y.P.A at hφe
  change eSec x'.P.A ≫ φ' = baseMap f ≫ eSec y'.P.A at hφe'
  replace hv := (isGen_iff v).1 hv
  replace hv' := (isGen_iff v').1 hv'
  replace hr := (maps_iff v _ (fun _ => eSec y.P.A) _ x.rig y.rig (baseMap f) _ (rigPull_le φ (baseMap f) hφe y.P.L)
    (fun _ => rfl)).1 hr
  replace hr' := (maps_iff v' _ (fun _ => eSec y'.P.A) _ x'.rig y'.rig (baseMap f) _
    (rigPull_le φ' (baseMap f) hφe' y'.P.L) (fun _ => rfl)).1 hr'
  replace hs := (KeyCancel.appLE_eq_iff_stalk v y.th x.th).1 hs
  replace hs' := (KeyCancel.appLE_eq_iff_stalk v' y'.th x'.th).1 hs'
  obtain ⟨ε, hε, hεφ⟩ := grpPullback_iso ((hc'.comp (isGrpPullback_of_iso e)).congr (Category.comp_id _) rfl) hc
  obtain ⟨p, hp, hp2⟩ := exists_pt hc t ht
  change p.left ≫ φ = baseMap f ≫ t.left at hp
  have hsq : φ' ≫ (e.hom ≫ trl y.P.A t).left = (ε.hom ≫ trl x.P.A p).left ≫ φ := by
    rw [Over.comp_left, Over.comp_left, Category.assoc, trl_comm hc hp, ← Category.assoc, ← hεφ, Category.assoc]
  obtain ⟨w, hw, Q⟩ := exists_square y.P.isLB y'.P.isLB x.P.isLB x'.P.isLB hsq hw₀ hv hv'
  have c₁ : ∀ k : Fin 2, ![((𝟙 x.P.A) ^ 2).left, 𝟙 x.P.A.left] k ≫ φ =
      φ ≫ ![((𝟙 y.P.A) ^ 2).left, 𝟙 y.P.A.left] k := fun k => by
    fin_cases k
    · exact sq_comm hc
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  obtain ⟨mu, hmu, pm⟩ := H1.exists_gen_move y.P.isLB x.P.isLB v hv _ _ _ φ c₁ mu₀ hmu₀
  obtain ⟨rp, hrp, pr⟩ := H1.exists_gen_move y.P.isLB x.P.isLB v hv (K := PUnit) (fun _ => t.left) (fun _ => p.left)
    (fun _ => 1) (baseMap f) (fun _ => hp) rp₀ hrp₀
  have good : ∀ q : (𝟙_ (Over (Sp ℂ))).left, ∃ I, Good y.P.L q I := fun q => by
    choose I hI using fun ψ : (𝟙_ (Over (Sp ℂ))).left ⟶ y.P.A.left => exists_chart y.P.isLB (ψ q)
    exact ⟨I, hI⟩
  refine ⟨p, ε, hg'.trans (hg₀.trans hg.symm), w, mu, rp, hp2, hε, (isGen_iff w).2 hw, hmu, hrp, fun i => ?_,
    fun z j k hj hk => ?_, fun q J J' hJ hJ' => ?_, fun q J hJ => ?_, fun q J hJ => ?_⟩
  · refine Over.OverMorphism.ext (hc.1.hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
    rw [Over.comp_left, Category.assoc, hεφ, ← Category.assoc, hb', hb, Category.assoc, ← Over.comp_left, hv₀]
    rfl
  · obtain ⟨a, ha⟩ := exists_chart y.P.isLB (φ ((ε.hom ≫ trl x.P.A p).left z))
    obtain ⟨b, hb⟩ := exists_chart y'.P.isLB (φ' z)
    have ha' : (e.hom ≫ trl y.P.A t).left (φ' z) ∈ y.P.L.U a := (congrArg (fun g => g z ∈ y.P.L.U a) hsq).mpr ha
    have e₁ := hs _ (𝟙 _ ≫ (ε.hom ≫ trl x.P.A p).left) z a j ha hj
    have e₂ := hs₀ _ (𝟙 _ ≫ φ') z a b ha' hb
    have e₃ := hs' _ (𝟙 _) z b k hb hk
    have e₄ := Q _ (𝟙 _) z a j b k ha hj hb hk
    rw [Category.assoc, hsq, ← Category.assoc, e₁, e₃, ← _root_.mul_assoc, ← Units.val_mul, ← e₄, Units.val_mul,
      _root_.mul_assoc, Units.mul_right_inj, Category.id_comp] at e₂
    exact e₂
  · obtain ⟨I, hI⟩ := good q
    obtain ⟨b, hb⟩ := exists_chart y'.P.isLB (φ' (eSec x'.P.A q))
    have E := eSec_trl ε.hom p
    have E₀ := eSec_trl e.hom t
    have a₁ : φ (p.left q) ∈ y.P.L.U (I (p.left ≫ φ)) := hI _
    have a₂ : p.left q ∈ x.P.L.U (J (𝟙 _ ≫ p.left)) := hJ (𝟙 _ ≫ p.left)
    have a₃ : eSec x'.P.A q ∈ x'.P.L.U (J' (𝟙 _ ≫ eSec x'.P.A)) := hJ' (𝟙 _ ≫ eSec x'.P.A)
    have b₁ : eSec y'.P.A (baseMap f q) ∈ y'.P.L.U b := (congrArg (fun g => g q ∈ y'.P.L.U b) hφe').mp hb
    have b₂ : (e.hom ≫ trl y.P.A t).left (eSec y'.P.A (baseMap f q)) ∈ y.P.L.U (I (p.left ≫ φ)) :=
      (congrArg (fun g => g q ∈ y.P.L.U (I (p.left ≫ φ))) (hp.trans (congrArg (baseMap f ≫ ·) E₀.symm))).mp a₁
    have e₁ := pr _ (𝟙 _) q (fun _ => I (p.left ≫ φ)) (fun _ => J (𝟙 _ ≫ p.left)) (fun _ => a₁) (fun _ => a₂)
    have e₂ := hr₀ _ (𝟙 _ ≫ baseMap f) q (fun _ => I (p.left ≫ φ)) (fun _ => b) (fun _ => b₂) (fun _ => b₁)
    have e₃ := hr' _ (𝟙 _) q (fun _ => b) (fun _ => J' (𝟙 _ ≫ eSec x'.P.A)) (fun _ => hb) (fun _ => a₃)
    have e₄ := Q _ (eSec x'.P.A) q (I (p.left ≫ φ)) (J (𝟙 _ ≫ p.left)) b (J' (𝟙 _ ≫ eSec x'.P.A))
      ((congrArg (fun g => φ (g q) ∈ y.P.L.U (I (p.left ≫ φ))) E).mpr a₁)
      ((congrArg (fun g => g q ∈ x.P.L.U (J (𝟙 _ ≫ p.left))) E).mpr a₂) hb a₃
    rw [E, hφe'] at e₄
    simp only [Fintype.prod_unique, zpow_one] at e₁ e₂ e₃
    have e₅ : gm (𝟙 _ ≫ baseMap f) q _ (rp₀.s (fun _ => I (p.left ≫ φ))) =
      gm ((𝟙 _ ≫ baseMap f) ≫ 𝟙 _) q _ (rp₀.s (fun _ => I (p.left ≫ φ))) := by erw [Category.comp_id]
    have e₆ := e₁.symm.trans (e₅.trans (e₂.trans (congrArg _ e₃)))
    have i₁ : gw v (𝟙 _ ≫ p.left) q (I (p.left ≫ φ)) (J (𝟙 _ ≫ p.left)) =
      gw v p.left q (I (p.left ≫ φ)) (J (𝟙 _ ≫ p.left)) := congrArg (gw v · q _ _) (Category.id_comp _)
    have i₂ : gw w₀ ((𝟙 _ ≫ baseMap f) ≫ eSec y'.P.A) q (I (p.left ≫ φ)) b =
      gw w₀ (baseMap f ≫ eSec y'.P.A) q (I (p.left ≫ φ)) b :=
        congrArg (fun g => gw w₀ (g ≫ eSec y'.P.A) q _ _) (Category.id_comp _)
    have i₃ : gw v' (𝟙 _ ≫ eSec x'.P.A) q b (J' (𝟙 _ ≫ eSec x'.P.A)) =
      gw v' (eSec x'.P.A) q b (J' (𝟙 _ ≫ eSec x'.P.A)) := congrArg (gw v' · q _ _) (Category.id_comp _)
    have e₇ := (congrArg (· * _) i₁.symm).trans (e₆.trans ((congrArg₂ (fun a b => a * (b * _)) i₂ i₃).trans
      ((_root_.mul_assoc _ _ _).symm.trans ((congrArg (· * _) e₄.symm).trans (_root_.mul_assoc _ _ _)))))
    exact mul_left_cancel e₇
  · obtain ⟨I, hI⟩ := good q
    have e₁ := pmaps_val pm c₁ (eSec x.P.A) q hI hJ
    have e₂ := pmaps_val hr (fun _ => hφe) (𝟙 _) q hI hJ
    have e₃ := m₀ _ (𝟙 _ ≫ baseMap f) q I hI
    have e₄ : (𝟙 _ ≫ baseMap f : (𝟙_ (Over (Sp ℂ))).left ⟶ (𝟙_ (Over (Sp K))).left) ≫ eSec y.P.A = eSec x.P.A ≫ φ :=
      (congrArg (· ≫ eSec y.P.A) (Category.id_comp _)).trans hφe.symm
    have e₅ := e₁.symm.trans ((congrArg (val mu₀ · q I) e₄.symm).trans (e₃.trans (congrArg (· ^ (-3 : ℤ)) e₂)))
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eSec_sq, Category.comp_id,
      Fintype.prod_unique, zpow_one] at e₅
    rw [Category.id_comp] at e₅
    generalize gw v (eSec x.P.A) q _ _ = a at e₅
    rw [eq_inv_mul_of_mul_eq e₅]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
    module
  · obtain ⟨I, hI⟩ := good q
    have e₁ := pmaps_val pm c₁ p.left q hI hJ
    have e₂ := pmaps_val hr (fun _ => hφe) (𝟙 _) q hI hJ
    have e₂' := pmaps_val pr (fun _ => hp) (𝟙 _) q hI hJ
    have e₃ := m₁ _ (𝟙 _ ≫ baseMap f) q I hI
    have e₄ : (𝟙 _ ≫ baseMap f : (𝟙_ (Over (Sp ℂ))).left ⟶ (𝟙_ (Over (Sp K))).left) ≫ t.left = p.left ≫ φ :=
      (congrArg (· ≫ t.left) (Category.id_comp _)).trans hp.symm
    have e₅ := e₁.symm.trans ((congrArg (val mu₀ · q I) e₄.symm).trans (e₃.trans (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (gm_spMap_unitOn f q ν) e₂) (congrArg (· ^ (-4 : ℤ)) e₂'))))
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, comp_sq p hp2, Category.comp_id,
      Fintype.prod_unique, zpow_one] at e₅
    rw [Category.id_comp, Category.id_comp] at e₅
    generalize gw v (eSec x.P.A) q _ _ = a at e₅
    generalize gw v p.left q _ _ = b at e₅
    rw [eq_inv_mul_of_mul_eq e₅]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
    module
end IsTranslate
end GlobalTheory.KnownTwist
