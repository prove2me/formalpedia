-- Prove2me | solution 1 for PositivityTheory.HtPt.Gi.exists_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:43.54052+00:00
-- url     : https://prove2.me/submissions/70a9c69c-0dfa-40eb-8fa2-ef4bfad5da27

import Definitions.hex_96.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResGeo
import Definitions.hex_15.hex_42.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResAlg
import Definitions.hex_56.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twpdiv
import Definitions.hex_b8.hex_a4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsIncl
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_29.hex_ac.Thm_PositivityTheory_HtPt_Twhopf_liftHom_left
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.BT.SubOrder PositivityTheory.HtPt.Twhopf
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gi
namespace PositivityTheory.HtPt.Gi
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {T T' : Type} [CommGroup T] [CommGroup T']
    {Γ : QFGroup R T} {Γ' : QFGroup R T'} {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {x : Spec (CommRingCat.of R) ⟶ S} {N m : ℕ} {i : Γ.G.left ⟶ G.left} {i' : Γ'.G.left ⟶ G.left}
    (ht : Γ.IsTorsionAlong G x N i) (ht' : Γ'.IsTorsionAlong G x (N * m) i') :
    ∃ j : Γ.G ⟶ Γ'.G, j.left ≫ i' = i ∧ (∀ (Y) (y y' : Y ⟶ Γ.G), y ≫ j = y' ≫ j → y = y') ∧
      ∀ (Y) (z : Y ⟶ Γ'.G), z ^ N = 1 ↔ ∃ y, y ≫ j = z := by
  have e1 : ∀ Y (y : Y ⟶ Γ.G), liftHom ht Y y ^ N = 1 := fun Y y => (ht.kernel Y _).2 ⟨y, rfl⟩
  obtain ⟨j, hj⟩ := (ht'.kernel Γ.G (liftHom ht _ (𝟙 _))).1 (by rw [pow_mul, e1, one_pow])
  replace hj : j.left ≫ i' = i := hj.trans (Category.id_comp _)
  have hc : ∀ Y (y : Y ⟶ Γ.G), (y ≫ j).left ≫ i' = y.left ≫ i := fun Y y => by
    rw [Over.comp_left, Category.assoc, hj]
  refine ⟨j, hj, fun Y y y' h => ht.inj _ _ _ (by rw [← hc, ← hc, h]), fun Y z => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ := (ht.kernel Y (liftHom ht' Y z)).1 (by rw [← map_pow, h, map_one])
    exact ⟨y, ht'.inj _ _ _ ((hc Y y).trans hy)⟩
  · rintro ⟨y, rfl⟩
    have e2 : liftHom ht' Y (y ≫ j) = liftHom ht Y y := Over.OverMorphism.ext (hc Y y)
    refine ht'.inj _ _ _ ?_
    rw [← liftHom_left ht', ← liftHom_left ht', map_pow, e2, e1, map_one]
end PositivityTheory.HtPt.Gi
