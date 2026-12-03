-- Prove2me | solution 1 for PositivityTheory.HtPt.Mk.res_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:35:59.60718+00:00
-- url     : https://prove2.me/submissions/4290e61d-ec7d-405e-b74e-c2bb047e187a

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_8a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderComapHomStatement
import Definitions.hex_38.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseChangePointsCompatStatement
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_60.hex_51.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopf
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Definitions.hex_77.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcPull
import Definitions.hex_6b.hex_c3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ResFiniteOpenBtOrder
import Theorems.hex_d9.hex_3c.Thm_PositivityTheory_HtPt_Mk_res_fin_core
import Theorems.hex_e1.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_BT_OrderApi_comp_mem_extOrder
import Theorems.hex_23.hex_0b.Thm_GlobalTheory_T_base_change_points_compat
import Theorems.hex_d7.hex_5e.Thm_GlobalTheory_T_btOrder_comap_hom
import Theorems.hex_98.hex_dc.Thm_GlobalTheory_T_exists_base_change_group
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_45.hex_40.Thm_PositivityTheory_HtPt_Htat_ValuationInjectivePi_exists_kappa
import Theorems.hex_0a.hex_9b.Thm_PositivityTheory_HtPt_Htat_ValuationInjectivePi_flat_inj
import Theorems.hex_bc.hex_ed.Thm_PositivityTheory_HtPt_Htat_bt_flat_bc
import Theorems.hex_1d.hex_35.Thm_PositivityTheory_HtPt_Htat_ext_span
import Theorems.hex_57.hex_e9.Thm_PositivityTheory_HtPt_Htat_hens_normal
import Theorems.hex_19.hex_9d.Thm_PositivityTheory_HtPt_Htat_mem_descent
import Theorems.hex_35.hex_57.Thm_PositivityTheory_HtPt_Twhopf_finite_part
import Theorems.hex_94.hex_3d.Thm_PositivityTheory_HtPt_Twhopf_finite_sub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mk
variable (hE : type_of% @GlobalTheory.T.exists_base_change_group)
include hE
namespace PositivityTheory.HtPt.Mk
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {T : Type} [CommGroup T] [Finite T]
    (Γ : QFGroup R T) {H : Type} [CommGroup H] [Finite H] (Γ₁ : QFGroup R H) (a : Γ₁.G ⟶ Γ.G)
    (hmul : ∀ (S : Over (Spec (CommRingCat.of R))) (x y : S ⟶ Γ₁.G), (x * y) ≫ a = (x ≫ a) * (y ≫ a))
    (α : H →* T) (hα : ∀ h, Γ₁.pt h ≫ a = Γ.pt (α h)) (hcl : IsClosedImmersion a.left) :
    resOrder α (Γ.btOrder ⊤) = Γ₁.btOrder ⊤ := by
  refine le_antisymm ?_ fun g hg => ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact GlobalTheory.T.btOrder_comap_hom R H Γ₁ T Γ a α hα f hf
  refine Htat.mem_descent R H (Subalgebra.toSubmodule (resOrder α (Γ.btOrder ⊤))) g fun P hP => ?_
  obtain ⟨R', _, _, _, _, hN, hflat, hP'⟩ := Htat.hens_normal R P
  have hinj : Function.Injective (algebraMap R R') := Htat.ValuationInjectivePi.flat_inj
  obtain ⟨κ, hκ⟩ := Htat.ValuationInjectivePi.exists_kappa hinj
  obtain ⟨Γ', F, hF⟩ := hE R T Γ R' (algebraMap R R') hinj
  obtain ⟨Γ₁', F₁, hF₁⟩ := hE R H Γ₁ R' (algebraMap R R') hinj
  have w : (F₁ ≫ a.left) ≫ Γ.G.hom = Γ₁'.G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
    rw [Category.assoc, Over.w a, hF₁.cart.w]
  let a' : Γ₁'.G ⟶ Γ'.G := Over.homMk (hF.cart.lift _ _ w) (hF.cart.lift_snd _ _ w)
  have ha' : a'.left ≫ F = F₁ ≫ a.left := hF.cart.lift_fst _ _ w
  have hext : ∀ {S : Over (Spec (CommRingCat.of R'))} (x y : S ⟶ Γ'.G), x.left ≫ F = y.left ≫ F → x = y :=
    fun x y e => Over.OverMorphism.ext (hF.cart.hom_ext e (by rw [Over.w, Over.w]))
  have hpb : IsPullback F₁ a'.left a.left F := by
    refine IsPullback.of_bot ?_ ha'.symm hF.cart
    rw [Over.w a', Over.w a]
    exact hF₁.cart
  have hcl' : IsClosedImmersion a'.left := MorphismProperty.of_isPullback hpb hcl
  have hmul' : ∀ (S : Over (Spec (CommRingCat.of R'))) (x y : S ⟶ Γ₁'.G),
      (x * y) ≫ a' = (x ≫ a') * (y ≫ a') := by
    intro S x y
    let l : (S ⟶ Γ₁'.G) → (Over.mk (S.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) ⟶ Γ₁.G) := fun z =>
      Over.homMk (z.left ≫ F₁) (by
        change (z.left ≫ F₁) ≫ _ = S.hom ≫ _
        rw [Category.assoc, hF₁.cart.w, ← Category.assoc, Over.w])
    have hl : ∀ z, (l z).left = z.left ≫ F₁ := fun _ => rfl
    have hla : ∀ z, (l z ≫ a).left = (z ≫ a').left ≫ F := fun z => by
      rw [Over.comp_left, Over.comp_left, hl, Category.assoc, Category.assoc, ha']
    apply hext
    rw [← hF.mul S _ _ _ _ (hla x) (hla y), ← hmul, Over.comp_left, Over.comp_left,
      hF₁.mul S _ _ _ _ (hl x) (hl y), Category.assoc, Category.assoc, ha']
  have hα' : ∀ h, Γ₁'.pt h ≫ a' = Γ'.pt (α h) := by
    intro h
    apply hext
    rw [Over.comp_left, Category.assoc, ha', ← Category.assoc, GlobalTheory.T.base_change_points_compat R H Γ₁ R' Γ₁' F₁ hF₁ κ hκ h,
      GlobalTheory.T.base_change_points_compat R T Γ R' Γ' F hF κ hκ, Category.assoc, ← Over.comp_left, hα]
  haveI := Γ'.quasiFinite
  haveI := Γ'.separated
  haveI := Γ'.quasiCompact
  haveI := Γ'.finPres
  obtain ⟨U, hUfin, hUcl⟩ := Twhopf.finite_part R' Γ'.G.left Γ'.G.hom
  have hU : Γ'.IsFinOpenSub U := Twhopf.finite_sub R' T Γ' U hUfin hUcl
  have hres := (res_fin_core hE Γ' Γ₁' a' hmul' α hα' hcl' U hU).2
  refine ⟨R', inferInstance, inferInstance, inferInstance, hflat, hP', ?_⟩
  have h1 := OrderApi.comp_mem_extOrder (algebraMap R R') hg
  rw [← Htat.bt_flat_bc R H Γ₁ R' Γ₁' F₁ hF₁ hflat, ← hres, Htat.bt_flat_bc R T Γ R' Γ' F hF hflat] at h1
  obtain ⟨f', hf', e⟩ := h1
  rw [← e]
  have hf'' := (Htat.ext_span R T R' _ _ f').1 hf'
  clear e hf'
  induction hf'' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact Submodule.subset_span ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx
end PositivityTheory.HtPt.Mk
