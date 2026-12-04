-- Prove2me | solution 1 for GlobalTheory.UniformizationSetting.triv_vals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:10:47.295742+00:00
-- url     : https://prove2.me/submissions/e8d32c04-1edc-474e-80e8-3682ee83a0ff

import Mathlib
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_AlgebraLevelSetting
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianAndTqOfIsGt
import Definitions.hex_f6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MumfordTowerRepWtMulAdd
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Theorems.hex_09.hex_55.Thm_GlobalTheory_UniformizationSetting_triv_comp
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_CubTransport_val_pmaps
import Theorems.hex_db.hex_22.Thm_GlobalTheory_CubTrivTorus_prod_cubTriv
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
variable {S S' : Scheme.{0}} {G : Over S} {G' H : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  [GrpObj H] {P : CP G} {P' : CP G'} {f : S' ⟶ S} {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ f}
  {w : LB.Iso P'.L.L (P.L.L.pull F)} {i : H ⟶ G'}
namespace GlobalTheory.UniformizationSetting
theorem _root_.solution (h : IsCPMap P' P f F hw w) (hj : (i.left ≫ F) ≫ G.hom = H.hom ≫ f)
    {s : LB.Gen (LB.LinComb P.L.L (K := Fin 2) ![i.left ≫ F, H.hom ≫ f ≫ eSec G] ![1, -1])}
    {a : LB.Gen (LB.LinComb P'.L.L (K := Fin 2) ![i.left, (1 : H ⟶ G').left] ![1, -1])}
    (Hs : PMaps w _ _ _ a s (𝟙 _)) {T : Over S'} {z : T.left} {J J'} (hJ : Good P.L.L z J) (hJ' : Good P'.L.L z J') :
    ∃ W : (T ⟶ G') → (T.left.presheaf.stalk z)ˣ,
      (∀ x : T ⟶ H, val s x.left z J = W (x ≫ i) * (W 1)⁻¹ * val a x.left z J') ∧
      (∀ x : T ⟶ H, val P.sym (x.left ≫ i.left ≫ F) z J * W (x ≫ i) = W (x ≫ i)⁻¹ * val P'.sym (x ≫ i).left z J') ∧
      ∀ x y u : T ⟶ H, @id (T.left.presheaf.stalk z)ˣ
          (cubV P.c (T := Over.mk (T.hom ≫ f)) z J (toBase hj x) (toBase hj y) (toBase hj u)) *
          W ((x ≫ i) * (y ≫ i)) * W ((x ≫ i) * (u ≫ i)) * W ((y ≫ i) * (u ≫ i)) * W 1 =
        W ((x ≫ i) * (y ≫ i) * (u ≫ i)) * W (x ≫ i) * W (y ≫ i) * W (u ≫ i) *
          cubV P'.c z J' (x ≫ i) (y ≫ i) (u ≫ i) := by
  obtain ⟨-, a₂, a₃⟩ := h.vals T z J' J hJ' hJ _ fun _ => rfl
  have e : ∀ x : T ⟶ H, toBase hj x = toBase hw (x ≫ i) := fun x =>
    Over.OverMorphism.ext (Category.assoc _ _ _).symm
  refine ⟨fun x => gw w x.left z (J (x.left ≫ F)) (J' x.left), fun x => ?_, fun x => ?_, fun x y u => ?_⟩
  · have := CubTransport.val_pmaps (triv_comp h i) Hs x.left hJ hJ'
    rw [Category.comp_id] at this
    exact this.trans (congrArg₂ (· * ·)
      (CubTrivTorus.prod_cubTriv i x (fun q => gw w q z (J (q ≫ F)) (J' q))) rfl)
  · rw [← Category.assoc]; exact a₂ (x ≫ i)
  · rw [e, e, e]; exact a₃ _ _ _
end GlobalTheory.UniformizationSetting
