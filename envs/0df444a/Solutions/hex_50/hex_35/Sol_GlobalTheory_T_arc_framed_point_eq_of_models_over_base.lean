-- Prove2me | solution 1 for GlobalTheory.T.arc_framed_point_eq_of_models_over_base
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:32:21.080537+00:00
-- url     : https://prove2.me/submissions/ae21e115-2ac7-432a-af5f-786eb95d5512

import Mathlib
import Definitions.hex_9e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointEqOfModelsOverBase
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFramedPointEqOfModelsOverBaseStatement
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_f3.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubeSymmetricSwapFirst
import Theorems.hex_dc.hex_74.Thm_GlobalTheory_ArcObj_exists_sabMap_of_iso
import Theorems.hex_7a.hex_09.Thm_GlobalTheory_ArcObj_exists_sab_fac
import Theorems.hex_15.hex_8a.Thm_GlobalTheory_ArcObj_objMap_eq
import Theorems.hex_4c.hex_5e.Thm_GlobalTheory_ArcQ_FrAgree_cast_rig
import Theorems.hex_3a.hex_c6.Thm_GlobalTheory_ArcQ_FrAgree_exists_factor
import Theorems.hex_f3.hex_59.Thm_GlobalTheory_ArcQ_FrAgree_exists_local
import Theorems.hex_41.hex_8c.Thm_GlobalTheory_ArcQ_FrAgree_gm_comp
import Theorems.hex_d7.hex_ca.Thm_GlobalTheory_ArcQ_FrAgree_isoMaps_iff
import Theorems.hex_74.hex_c6.Thm_GlobalTheory_ArcQ_FrAgree_lieImg_move
import Theorems.hex_47.hex_3a.Thm_GlobalTheory_ArcQ_FrAgree_pmaps_of_genRelR
import Theorems.hex_6e.hex_14.Thm_GlobalTheory_ArcQ_FrAgree_stU_injective
import Theorems.hex_93.hex_3a.Thm_GlobalTheory_ArcQ_FrAgree_zeroTerm_iff
import Theorems.hex_a8.hex_22.Thm_GlobalTheory_ArcQ_exists_generic_lift
import Theorems.hex_25.hex_4d.Thm_GlobalTheory_ArcQ_isArcFr_unique_baseChange
import Theorems.hex_ec.hex_81.Thm_GlobalTheory_ArcRigidity_exists_generic
import Theorems.hex_f2.hex_b8.Thm_GlobalTheory_ObjComp_objMap_comp
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_Reg_LiftUnique_cube_rig_comp
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_SecPull_existsUnique_secPull
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_T_existsUnique_thetaOf_alt
import Theorems.hex_e7.hex_6b.Thm_GlobalTheory_T_exists_iso_uniformisations_of_iso_degeneration_data
import Theorems.hex_dd.hex_43.Thm_GlobalTheory_T_uniformisedArc_iso_matches_levelPoints
import Theorems.hex_e2.hex_b2.Thm_GlobalTheory_ThetaShiftProofs_mono_j
import Theorems.hex_0c.hex_0f.Thm_GlobalTheory_act_comm_of_isPullUnif_id
import Theorems.hex_dd.hex_1e.Thm_GlobalTheory_arcWit_agree_of_isPullUnif
import Theorems.hex_85.hex_8a.Thm_GlobalTheory_arcWit_data_iso
import Theorems.hex_2b.hex_41.Thm_GlobalTheory_expandsAt_transport
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_c9.hex_82.Thm_P2M_GlobalTheory_ArcQ_FrAgree_O__eq_b5637ce6b8b5
import Theorems.hex_3c.hex_2c.Thm_P2M_GlobalTheory_ArcQ_FrAgree_fam_B_hom_4e7e4d2705b0
import Theorems.hex_21.hex_a2.Thm_P2M_GlobalTheory_ArcQ_FrAgree_fam_B_one_a3059f35ce88
import Theorems.hex_a5.hex_67.Thm_P2M_GlobalTheory_ArcQ_FrAgree_fam_B_two_6e8b0af7609e
import Theorems.hex_2a.hex_a0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull__6a8fb3a1b1a4
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_15.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_cancel
import Theorems.hex_b6.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_admissibleBase_powerSeries
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_ad.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mono_spMap_subtype
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
section Fam
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀]
theorem famφB_push {D : DegPre R₀} {D' : DegPre R} {f : Sp R ⟶ Sp R₀} {Φ : D'.P.A.left ⟶ D.P.A.left}
    (gp : IsGrpPullback D'.P.A D.P.A f Φ) {x : D'.X} {x₀ : D.X} (hc : (D'.c x).left ≫ Φ = f ≫ (D.c x₀).left)
    (κ : Fin 4) : D'.famφB x κ ≫ Φ = Φ ≫ D.famφB x₀ κ := by
  let P := pushHom gp D'.P.A
  have h1 : (P (𝟙 _)).left = Φ := Category.id_comp _
  have h2 : P (cP D' _ x) = cP D _ x₀ := Over.OverMorphism.ext (by
    show (D'.P.A.hom ≫ (D'.c x).left) ≫ Φ = (D'.P.A.hom ≫ f) ≫ (D.c x₀).left
    rw [Category.assoc, Category.assoc]
    exact congrArg _ hc)
  have key : ∀ (a : D'.P.A ⟶ D'.P.A) (b : D.P.A ⟶ D.P.A), P a = P (𝟙 _) ≫ b → a.left ≫ Φ = Φ ≫ b.left :=
    fun a b e => (congrArg (fun q => q.left) e).trans (congrArg (· ≫ b.left) h1)
  fin_cases κ
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine key (𝟙 _ * cP D' _ x) (𝟙 _ * cP D _ x₀) ?_
    rw [map_mul, MonObj.comp_mul, Category.comp_id, comp_cP, h2]
  · refine key (cP D' _ x) (cP D _ x₀) ?_
    rw [comp_cP, h2]
  · refine key 1 1 ?_
    rw [map_one, MonObj.comp_one]
end Fam
end GlobalTheory.ArcQ.FrAgree
end
end
section
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
section Zero
variable {R : Type} [CommRing R] [IsDomain R] {B₀ : Scheme.{0}} {M₀ : LB B₀}
theorem zeroTerm_move {D D' : DegPre R} {Φ : D.P.A.left ⟶ D'.P.A.left} {φ' : D'.P.A.left ⟶ B₀}
    {w' : LB.Iso D'.P.L (M₀.pull φ')} {w₁ : LB.Iso D.P.L (D'.P.L.pull Φ)} {w : LB.Iso D.P.L (M₀.pull (Φ ≫ φ'))}
    (T : Tri w' w₁ w) (th : M₀.Sec) {α' : D'.X} (h0 : α' = 0) (hφ : ∀ κ, D.famφB 0 κ ≫ Φ = Φ ≫ D'.famφB α' κ)
    (s : D.SecB 1 0) (s' : D'.SecB 1 α')
    (hs : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (p : Fin 4 → D'.P.L.ι) (q : Fin 4 → D.P.L.ι),
      (∀ κ, Φ (D.famφB 0 κ (r z)) ∈ D'.P.L.U (p κ)) → (∀ κ, D.famφB 0 κ (r z) ∈ D.P.L.U (q κ)) →
      gs (r ≫ Φ) z (LB.wchart D'.P.L (D'.famφB α') p) (s'.f p) =
        (∏ κ, gw w₁ (r ≫ D.famφB 0 κ) z (p κ) (q κ) ^ DegPre.famε 1 κ).val *
          gs r z (LB.wchart D.P.L (D.famφB 0) q) (s.f q))
    (H : ZeroTerm D' w' th α' s') : ZeroTerm D w th 0 s := by
  refine (zeroTerm_iff D w th 0 s).2 fun Z r z j j₀ hc h₁ h₃ h₂ => ?_
  choose J hJ using fun ψ : D'.P.A.left ⟶ D'.P.A.left => exists_chart D'.P.isLB (ψ (Φ (r z)))
  have m₁ : Φ (r z) ∈ D'.P.L.U (J (D'.famφB α' 1)) := by
    rw [famφB_one D' h0]; exact hJ (𝟙 _)
  have a := (zeroTerm_iff D' w' th α' s').1 H Z (r ≫ Φ) z (fun κ => J (D'.famφB α' κ)) j₀
    (fun a b e => congrArg J e) (Set.mem_iInter.2 fun κ => hJ _) h₃ m₁
  have b := hs Z r z (fun κ => J (D'.famφB α' κ)) j (fun κ =>
    (congrArg (fun q => q (r z) ∈ D'.P.L.U (J (D'.famφB α' κ))) (hφ κ)).mpr (hJ _)) (Set.mem_iInter.1 h₁)
  have c : ∏ κ, gw w₁ (r ≫ D.famφB 0 κ) z (J (D'.famφB α' κ)) (j κ) ^ DegPre.famε 1 κ =
      gw w₁ r z (J (D'.famφB α' 1)) (j 1) := by
    rw [Fin.prod_univ_four, famφB_one D rfl, Category.comp_id, hc 2 3 (famφB_two D rfl), famφB_two D rfl,
      famφB_two D' h0]
    show _ ^ (((1 : ℕ) : ℤ) - 1) * _ ^ (1 : ℤ) * _ ^ (-1 : ℤ) * _ ^ (1 : ℤ) = _
    simp
  rw [← Category.assoc, a, b, c, T Z r z j₀ _ _ h₃ m₁ h₂, Units.val_mul, _root_.mul_assoc]
end Zero
end GlobalTheory.ArcQ.FrAgree
end
end
section
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
section Move
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {I : Ideal R} {D D' : DegData R I}
  {A A' : PolAV (Sp (FractionRing R))} {G G' : Over (Sp R)} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
set_option maxHeartbeats 1600000
theorem theta_move (U : UnifPre I D A G) (U' : UnifPre I D' A' G') {D₀ : DegPre R₀} {f : Sp R ⟶ Sp R₀}
    {φ : D.toPre.P.A.left ⟶ D₀.P.A.left} {φ' : D'.toPre.P.A.left ⟶ D₀.P.A.left}
    (gp : IsGrpPullback D.toPre.P.A D₀.P.A f φ) (gp' : IsGrpPullback D'.toPre.P.A D₀.P.A f φ')
    (w : LB.Iso D.toPre.P.L (D₀.P.L.pull φ)) (w' : LB.Iso D'.toPre.P.L (D₀.P.L.pull φ')) (hw : w.IsGen) (hw' : w'.IsGen)
    (e : D₀.X ≃+ D.toPre.X) (e' : D₀.X ≃+ D'.toPre.X)
    (hc : ∀ y, (D.toPre.c (e y)).left ≫ φ = f ≫ (D₀.c y).left)
    (hc' : ∀ y, (D'.toPre.c (e' y)).left ≫ φ' = f ≫ (D₀.c y).left) (ψ : G ⟶ G')
    (wL : LB.Iso U.LG.L (U'.LG.L.pull ψ.left)) (hwL : wL.IsGen)
    (hlev : ∀ (n : ℕ) (ψn : (thickObj R I n G).left ⟶ (thickObj R I n G').left),
      ψn = ((Over.pullback (thick R I n)).map ψ).left →
      ((U.gt n).pG.left ≫ φ = ψn ≫ (U'.gt n).pG.left ≫ φ') ∧
      ∀ (A : Type) [CommRing A] [IsLocalRing A] (v : Sp A ⟶ (thickObj R I n G).left),
        (∀ (x : D₀.X) (pt₀ : Fin 4 → (Sp A ⟶ D₀.P.A.left)) (t₀ : LB.Gen (LB.LinComb D₀.P.L pt₀ Oinvε)),
          t₀.IsGen → GenRelR w (LB.pullGen _ _ _ ((U.gt n).t (e x)) v) t₀ →
          GenRelR w' (LB.pullGen _ _ _ ((U'.gt n).t (e' x)) (v ≫ ψn)) t₀) ∧
        ∀ (j₀ : D₀.P.L.ι) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι),
          ⊤ ≤ (v ≫ (U.gt n).pG.left) ⁻¹ᵁ (LB.div (D₀.P.L.pull φ) D.toPre.P.L).U (fun _ => j₀, jM) →
          ⊤ ≤ (v ≫ ψn ≫ (U'.gt n).pG.left) ⁻¹ᵁ (LB.div (D₀.P.L.pull φ') D'.toPre.P.L).U (fun _ => j₀, jM') →
          ⊤ ≤ (v ≫ (fstG I n G).left) ⁻¹ᵁ (LB.div (U'.LG.L.pull ψ.left) U.LG.L).U (fun _ => jL', jL) →
          valR (v ≫ (U.gt n).pG.left) _ (w.s (fun _ => j₀, jM)).val *
              valR v _ ((U.w n).s (fun _ => jM, fun _ => jL)).val =
            valR (v ≫ ψn ≫ (U'.gt n).pG.left) _ (w'.s (fun _ => j₀, jM')).val *
              valR (v ≫ ψn) _ ((U'.w n).s (fun _ => jM', fun _ => jL')).val *
              valR (v ≫ (fstG I n G).left) _ (wL.s (fun _ => jL', jL)).val)
    (th : D₀.P.L.Sec) (σ' : H0 U'.LG.L 1) (fam' : ∀ x, D'.toPre.SecB 1 x) (θ' : LB.Sec U'.LG.L)
    (hE : ∀ n, U'.ExpandsAt n 1 σ' fam') (h0 : ZeroTerm D'.toPre w' th 0 (fam' 0)) (hσ : SectionOfLineBundleOne σ' θ') :
    ∃ (σ : H0 U.LG.L 1) (fam : ∀ x, D.toPre.SecB 1 x) (θ : LB.Sec U.LG.L), (∀ n, U.ExpandsAt n 1 σ fam) ∧
      ZeroTerm D.toPre w th 0 (fam 0) ∧ SectionOfLineBundleOne σ θ ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) j k, ψ.left (r z) ∈ U'.LG.L.U j → r z ∈ U.LG.L.U k →
        gs (r ≫ ψ.left) z _ (θ'.f j) = (gw wL r z j k).val * gs r z _ (θ.f k) := by
  have hM := D.toPre.P.isLB
  have hM' := D'.toPre.P.isLB
  have hM₀ := D₀.P.isLB
  obtain ⟨Φ, rfl, hΦ⟩ : ∃ Φ : D.toPre.P.A.left ⟶ D'.toPre.P.A.left, Φ ≫ φ' = φ ∧
      Φ ≫ D'.toPre.P.A.hom = D.toPre.P.A.hom := ⟨gp'.1.lift _ _ gp.1.w, gp'.1.lift_fst _ _ _, gp'.1.lift_snd _ _ _⟩
  have pw := (isGen_iff w).1 hw
  have pw' := (isGen_iff w').1 hw'
  obtain ⟨w₁, T⟩ := exists_cancel hM₀ w' w pw' pw hM' hM
  have hw₁ := (isGen_iff w₁).2 (T.pgen_cancel hM₀ pw' pw)
  let xe : D.toPre.X ≃+ D'.toPre.X := e.symm.trans e'
  have hφ : ∀ x κ, D.toPre.famφB x κ ≫ Φ = Φ ≫ D'.toPre.famφB (xe x) κ := fun x κ => by
    obtain ⟨x₀, rfl⟩ := e.surjective x
    have ex : xe (e x₀) = e' x₀ := congrArg e' (e.symm_apply_apply x₀)
    rw [ex]
    apply gp'.1.hom_ext
    · rw [Category.assoc, Category.assoc, famφB_push gp (hc x₀), famφB_push gp' (hc' x₀), Category.assoc]
    · rw [Category.assoc, Category.assoc, famφB_hom, hΦ, famφB_hom]
  obtain ⟨σ, hσ₁, -⟩ := SecPull.existsUnique_secPull _ _ _ _ _ _ _ U'.LG.isLB U.LG.isLB wL hwL (Fin 1)
    (fun _ => 𝟙 G.left) (fun _ => 𝟙 G'.left) (fun _ => ((1 : ℕ) : ℤ)) ψ.left
    (fun _ => (Category.id_comp _).trans (Category.comp_id _).symm) σ'
  choose fam hfam using fun x => (SecPull.existsUnique_secPull _ _ _ _ _ _ _ hM' hM w₁ hw₁ (Fin 4)
    (D.toPre.famφB x) (D'.toPre.famφB (xe x)) (DegPre.famε 1) Φ (hφ x) (fam' (xe x))).exists
  obtain ⟨θ, hθ⟩ := sec_pull_down ((isGen_iff wL).1 hwL) U'.LG.isLB U.LG.isLB θ'
  refine ⟨σ, fam, θ, fun n => ?_, ?_, fun j hj => fn_ext fun y hy => ?_, hθ⟩
  · obtain ⟨h, hh⟩ : ∃ h : (thickObj R I n G).left ⟶ (thickObj R I n G').left,
        h = ((Over.pullback (thick R I n)).map ψ).left := ⟨_, rfl⟩
    obtain ⟨l₁, l₂⟩ := hlev n h hh
    have hG : h ≫ (fstG I n G').left = (fstG I n G).left ≫ ψ.left := by
      rw [hh]; exact pullback.lift_fst _ _ _
    have hq : (U.gt n).pG.left ≫ Φ = h ≫ (U'.gt n).pG.left := by
      apply gp'.1.hom_ext
      · rw [Category.assoc, Category.assoc]; exact l₁
      · rw [Category.assoc, Category.assoc, hΦ, Over.w (U.gt n).pG, Over.w (U'.gt n).pG, ← Over.w (fstG I n G'),
          ← Over.w (fstG I n G), ← Over.w ψ, ← Category.assoc, ← hG, Category.assoc]
    have hO : ∀ x κ, D.toPre.Oφ (U.gt n).pG x κ ≫ Φ = h ≫ D'.toPre.Oφ (U'.gt n).pG (xe x) κ := fun x κ => by
      rw [Oφ_eq, Oφ_eq, Category.assoc, hφ, ← Category.assoc, hq, Category.assoc]
    refine expandsAt_transport R R I I D' D A' A G' G U' U Φ w₁ xe ψ.left wL hw₁ hwL hφ n n 1 h
      ⟨hG, ⟨hq, fun x => ⟨hO x, ?_⟩⟩, ?_⟩ σ' σ fam' fam hσ₁ hfam (hE n)
    · refine pmaps_of_genRelR T pw hM hM₀ h (hO x) _ ((U.gt n).t_gen x) _ fun A _ _ v pt₀ t₀ g₀ => ?_
      obtain ⟨x₀, rfl⟩ := e.surjective x
      have ex : xe (e x₀) = e' x₀ := congrArg e' (e.symm_apply_apply x₀)
      rw [ex]
      exact (l₂ A v).1 x₀ pt₀ t₀ g₀
    · intro Z r z jM' jM jL' jL m₁ m₂ m₃ m₄
      obtain ⟨A, _, _, i, rfl, inj⟩ := exists_local Z z
      apply stU_injective i _ inj
      refine ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_comp i _ _ _ _) (gm_comp i _ _ _ _))).trans (Eq.trans ?_
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_comp i _ _ _ _) (gm_comp i _ _ _ _))).symm)
      obtain ⟨j₀, m₀⟩ := exists_chart hM₀ (φ' (Φ ((U.gt n).pG.left (r (i (cpt A))))))
      have eq : (U'.gt n).pG.left (h (r (i (cpt A)))) = Φ ((U.gt n).pG.left (r (i (cpt A)))) :=
        congrArg (fun q => q (r (i (cpt A)))) hq.symm
      have eG : (fstG I n G').left (h (r (i (cpt A)))) = ψ.left ((fstG I n G).left (r (i (cpt A)))) :=
        congrArg (fun q => q (r (i (cpt A)))) hG
      have m₁' := eq ▸ m₁
      have m₀' := eq ▸ m₀
      have m₃' := eG ▸ m₃
      have H1 := (top_le_iff_cpt ((i ≫ r) ≫ (U.gt n).pG.left)
        ((LB.div (D₀.P.L.pull (Φ ≫ φ')) D.toPre.P.L).U (fun _ => j₀, jM))).2 ⟨mem_pull₂.2 m₀, m₂⟩
      have H2 := (top_le_iff_cpt ((i ≫ r) ≫ h ≫ (U'.gt n).pG.left)
        ((LB.div (D₀.P.L.pull φ') D'.toPre.P.L).U (fun _ => j₀, jM'))).2 ⟨mem_pull.2 m₀', m₁'⟩
      have H3 := (top_le_iff_cpt ((i ≫ r) ≫ (fstG I n G).left)
        ((LB.div (U'.LG.L.pull ψ.left) U.LG.L).U (fun _ => jL', jL))).2 ⟨mem_pull.2 m₃, m₄⟩
      have H4 := (top_le_iff_cpt (i ≫ r) ((LB.div (D.toPre.P.L.pull (U.gt n).pG.left)
        (U.LG.L.pull (fstG I n G).left)).U (fun _ => jM, fun _ => jL))).2 ⟨mem_pull.2 m₂, mem_pull.2 m₄⟩
      have H5 := (top_le_iff_cpt ((i ≫ r) ≫ h) ((LB.div (D'.toPre.P.L.pull (U'.gt n).pG.left)
        (U'.LG.L.pull (fstG I n G').left)).U (fun _ => jM', fun _ => jL'))).2 ⟨mem_pull.2 m₁', mem_pull.2 m₃'⟩
      have a := congrArg (toStkA (cpt A)) ((l₂ A (i ≫ r)).2 j₀ jM jM' jL jL' H1 H2 H3)
      rw [map_mul, map_mul, map_mul, toStkA_valR _ _ _ H1, toStkA_valR _ _ _ H2, toStkA_valR _ _ _ H3,
        toStkA_valR _ _ _ H4, toStkA_valR _ _ _ H5, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul] at a
      have b := T _ ((i ≫ r) ≫ (U.gt n).pG.left) (cpt A) j₀ jM' jM m₀ m₁ m₂
      rw [Category.assoc (i ≫ r), hq] at b
      have c := (congrArg (· * _) b).symm.trans (Units.ext a)
      rw [_root_.mul_assoc, _root_.mul_assoc] at c
      have d := mul_left_cancel c
      simp only [Category.assoc] at d
      exact d
  · exact zeroTerm_move T th (map_zero xe) (hφ 0) _ _ (hfam 0)
      ((show ∀ α, α = 0 → ZeroTerm D'.toPre w' th α (fam' α) by rintro _ rfl; exact h0) _ (map_zero xe))
  · obtain ⟨p, hp⟩ := exists_chart U'.LG.isLB (ψ.left y)
    have le : LB.wchart U'.LG.L (fun _ : Fin 1 => 𝟙 G'.left) (fun _ => p) ≤ U'.LG.L.U p := LB.wchart_le _ _ _ 0
    have a := hσ₁ _ (𝟙 _) y (fun _ => p) j (fun _ => hp) (Set.mem_iInter.1 hy)
    rw [hσ _ le, gs_res (𝟙 _ ≫ ψ.left) y le (Set.mem_iInter.2 fun _ => hp), hθ _ (𝟙 _) y p (j 0) hp (hj hy), Fin.prod_univ_one,
      Category.comp_id, zpow_natCast, pow_one] at a
    exact ((Units.mul_right_inj _).1 a).symm.trans (gs_res (𝟙 _) y hj hy _).symm
end Move
end GlobalTheory.ArcQ.FrAgree
end
end
section
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
section ThetaShiftProofs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {k : Type} [Field k] {bF : c.F →+* k} {a : ArcIn Dw l (RingHom.id c.F) k bF}
  {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} {Y : Model Xo c β} {Y' : Model Xo c β'}
  {χ : Sp (PowerSeries k) ⟶ Y.X} {χ' : Sp (PowerSeries k) ⟶ Y'.X} {W : Wit Y (a.restrict β) χ}
  {W' : Wit Y' (a.restrict β') χ'} {ψ : W.t.G ≅ W'.t.G}
theorem thetaOf_move (hA : W.Agree W' ψ) (th : a.D₀.P.L.Sec) (θ' : LB.Sec W'.t.PP.L) (h : ThetaOf W' th θ') :
    ∃ (he : eSec W.t.G ≫ ψ.hom.left = 𝟙 _ ≫ eSec W'.t.G) (w : LB.Iso W.t.PP.L (W'.t.PP.L.pull ψ.hom.left))
      (θ : LB.Sec W.t.PP.L), w.IsGen ∧
      LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec W.t.G) (fun _ => 1)) W.t.PP.rig
        (rigPullOf ψ.hom.left (𝟙 _) he W'.t.PP.L W'.t.PP.rig) ∧ ThetaOf W th θ ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ W.t.G.left) (z : Z) j k, ψ.hom.left (r z) ∈ W'.t.PP.L.U j → r z ∈ W.t.PP.L.U k →
        gs (r ≫ ψ.hom.left) z _ (θ'.f j) = (gw w r z j k).val * gs r z _ (θ.f k) := by
  obtain ⟨-, -, -, he, wL, g, m, hlev⟩ := hA
  obtain ⟨σ', fam', θ₁', hE, h0, hσ, hθ⟩ := h
  obtain ⟨σ, fam, θ₁, hE₁, h0₁, hσ₁, H⟩ := theta_move W.P.U.toUnifPre W'.P.U.toUnifPre W.spec.1 W'.spec.1 W.w W'.w
    W.spec.2.1 W'.spec.2.1 W.e.toAddEquiv W'.e.toAddEquiv W.spec.2.2.2.2.1 W'.spec.2.2.2.2.1 ψ.hom wL g hlev th σ' fam'
    θ₁' hE h0 hσ
  obtain ⟨w, θ, g₂, m₂, hθ₂, H₂⟩ := cast_rig W.P.bundle W'.P.bundle he wL g m θ₁ hθ H
  exact ⟨he, w, θ, g₂, m₂, ⟨σ, fam, θ₁, hE₁, h0₁, hσ₁, hθ₂⟩, H₂⟩
end ThetaShiftProofs
end GlobalTheory.ArcQ.FrAgree
end
end
section
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
section ThetaShiftProofs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {k : Type} [Field k] {bF : c.F →+* k} {a : ArcIn Dw l (RingHom.id c.F) k bF}
  {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} {Y : Model Xo c β} {Y' : Model Xo c β'}
  {χ : Sp (PowerSeries k) ⟶ Y.X} {χ' : Sp (PowerSeries k) ⟶ Y'.X} {W : Wit Y (a.restrict β) χ}
  {W' : Wit Y' (a.restrict β') χ'} {ψ : W.t.G ≅ W'.t.G}
theorem isArcFr_move (hA : W.Agree W' ψ) (y₀ : Sp (FractionRing (PowerSeries k)) ⟶ Xo.XF c)
    (hy : y₀ ≫ Y.j = jK (PowerSeries k) ≫ χ) (hy' : y₀ ≫ Y'.j = jK (PowerSeries k) ≫ χ') (hj : Mono Y.j)
    (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → GtPt a.D₀ (epsR k)) (th : a.D₀.P.L.Sec)
    (hu : ∀ θ₁ θ₂, ThetaOf W th θ₁ → ThetaOf W th θ₂ → θ₁ = θ₂) (θ' : LB.Sec W'.t.PP.L) (hθ' : ThetaOf W' th θ')
    {S : Type} [CommRing S] [Algebra c.F S] (io : PowerSeries k →+* S) (y : FrPt Xo c S)
    (hio : IsUnit (io PowerSeries.X)) (h : IsArcFr W e th io y) : IsArcFr W' e th io y := by
  obtain ⟨z, t', m1, m2, φ, zj, zx, φb, φ1, φ2, hv, θ, w1, w2, σ, s1, θ2, hth, r1, r2, i1, i2, p2, hg⟩ := h
  obtain ⟨he, w, θ₁, g, m, hθ₁, Hθ⟩ := thetaOf_move hA th θ' hθ'
  obtain rfl : θ = θ₁ := hu _ _ hth hθ₁
  have hmon := hA.1
  obtain ⟨io', hio'⟩ := exists_factor io hio
  have zj' : z ≫ Y'.j = spMap io ≫ χ' := by
    have : z = spMap io' ≫ y₀ := by
      rw [← cancel_mono Y.j, zj, hio', Category.assoc, Category.assoc, hy]
    rw [this, hio', Category.assoc, Category.assoc, hy']
  obtain ⟨n₁, e₁⟩ : ∃ n₁ : SABMap t' Y'.oF.t z, m1.φ = n₁.φ ≫ Y'.m0.toSABMap.φ := by
    refine (show ∀ (x : Sp S ⟶ Xo.X) (m : SABMap t' Xo.univ.t x), z ≫ pullback.fst _ _ = x →
      ∃ n₁ : SABMap t' Y'.oF.t z, m.φ = n₁.φ ≫ Y'.m0.toSABMap.φ from ?_) _ m1 zx
    rintro _ m rfl
    exact sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ Y'.m0.toSABMap m
  obtain ⟨n₂, e₂⟩ : ∃ n₂ : SABMap t' Y'.t (spMap io ≫ χ'), n₂.φ = n₁.φ ≫ Y'.m.φ := by
    rw [← zj']
    exact sabComp pullCubComp E H _ _ _ _ _ _ _ _ Y'.m n₁
  obtain ⟨m2', e₃⟩ := sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ W'.m n₂
  have e₄ : m2'.φ = m2.φ ≫ ψ.hom.left := by
    apply W'.m.cart.1.hom_ext
    · rw [Category.assoc]
      exact e₃.symm.trans (e₂.trans (hA.2.2.1 _ m2.φ φ n₁.φ φ2.symm (φ1.trans e₁)
        (φb.trans n₁.cart.1.w.symm)).symm)
    · rw [Category.assoc, Over.w ψ.hom]
      exact m2'.cart.1.w.trans m2.cart.1.w.symm
  obtain ⟨w2', r2', T⟩ := GlobalTheory.Reg.LiftUnique.cube_rig_comp (CubeMap.ofHom ψ.hom) m2.cm m2'.cm e₄
    (by rw [m2'.base, m2.base]; exact (Category.comp_id _).symm) _ _ _ w w2 ⟨g, m⟩ r2
  refine ⟨z, t', m1, m2', n₁.φ, zj', zx, n₁.cart.1.w, e₁.symm, e₂.symm.trans e₃, fun τ i => ?_,
    θ', w1, w2', σ, s1, thfPull _ m2'.φ θ', hθ', r1, r2', i1, ?_, fun _ _ => rfl, hg⟩
  · obtain ⟨v, u', a₁, a₂, a₃, a₄⟩ := hv τ i
    refine ⟨v ≫ ψ.hom, u', lieImg_move hA _ v a₁, a₂, ?_, a₄⟩
    rw [e₄, ← Category.assoc, a₃, Category.assoc, Over.comp_left]
  · refine (isoMaps_iff w2' σ _).2 fun Z r z j i hj hi =>
      (gs_appLE m2'.φ _ _ _ r z (mem_pull.2 hj) _).trans ?_
    obtain ⟨q, hq⟩ := exists_chart W.t.PP.isLB (m2.φ (r z))
    have le : (W.t.PP.L.pull m2.φ).U (fun _ => q) ≤ m2.φ ⁻¹ᵁ W.t.PP.L.U q := fun _ hx => mem_pull.1 hx
    have b := (isoMaps_iff w2 σ θ2).1 i2 Z r z q i hq hi
    rw [p2 (fun _ => q) le] at b
    have b' := (gs_appLE m2.φ _ _ le r z (mem_pull.2 hq) _).symm.trans b
    have hm : ψ.hom.left ((r ≫ m2.φ) z) ∈ W'.t.PP.L.U j :=
      (congrArg (fun f => f (r z) ∈ W'.t.PP.L.U j) e₄).mp hj
    have eg : r ≫ m2'.φ = (r ≫ m2.φ) ≫ ψ.hom.left := by rw [e₄, Category.assoc]
    refine (congrArg (fun f => gs f z _ (θ'.f j)) eg).trans ?_
    rw [Hθ Z (r ≫ m2.φ) z j q hm hq, b', T Z r z j q i hj hq hi, Units.val_mul, _root_.mul_assoc]
    rfl
end ThetaShiftProofs
end GlobalTheory.ArcQ.FrAgree
end
end
section
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ArcQ
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
theorem isArcFr_of_agree : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (k : Type) [Field k] (bF : c.F →+* k) (a : ArcIn Dw l (RingHom.id c.F) k bF) (O O' : Type) [CommRing O] [CommRing O'] (β : O →+* c.F) (β' : O' →+* c.F) (Y : Model Xo c β) (Y' : Model Xo c β') (χ : Sp (PowerSeries k) ⟶ Y.X) (χ' : Sp (PowerSeries k) ⟶ Y'.X) (W : Wit Y (a.restrict β) χ) (W' : Wit Y' (a.restrict β') χ') (ψ : W.t.G ≅ W'.t.G), W.Agree W' ψ → ∀ y₀ : Sp (FractionRing (PowerSeries k)) ⟶ Xo.XF c, y₀ ≫ Y.j = Out.jK (PowerSeries k) ≫ χ → y₀ ≫ Y'.j = Out.jK (PowerSeries k) ≫ χ' → Mono Y.j → ∀ (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR k)) (th : a.D₀.P.L.Sec), ThNZ th → ∀ (S : Type) [CommRing S] [Algebra c.F S] (ι : PowerSeries k →+* S) (y : FrPt Xo c S), IsUnit (ι PowerSeries.X) → IsArcFr W e th ι y → IsArcFr W' e th ι y := by
  intro hL hL2 E _ _ _ H Dw l Xo c k _ bF a O O' _ _ β β' Y Y' χ χ' W W' ψ hA y₀ hy hy' hj e th hth S _ _ ι y hι h
  obtain ⟨θ', hθ', -⟩ := (GlobalTheory.T.existsUnique_thetaOf_alt hL hL2 E H Dw l Xo c O' β' Y' k _ (a.restrict β') χ' W' th hth).1
  exact FrAgree.isArcFr_move hA y₀ hy hy' hj e th
    (fun _ _ => (GlobalTheory.T.existsUnique_thetaOf_alt hL hL2 E H Dw l Xo c O β Y k _ (a.restrict β) χ W th hth).1.unique) θ' hθ' ι y hι h
end GlobalTheory.ArcQ
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
namespace ArcObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H}
theorem point_eq (hL : Laws) {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O']
    {β : O →+* c.F} {β' : O' →+* c.F} {Y : Model Xo c β} {Y' : Model Xo c β'} {S : Scheme.{0}} {χ : S ⟶ Y.X}
    {χ' : S ⟶ Y'.X} {t t' : SAB H S} (m : SABMap t Y.t χ) (m' : SABMap t' Y'.t χ') (ψ : t.G ≅ t'.G) [IsMonHom ψ.hom]
    (hact : ∀ x, t.act.act x ≫ ψ.hom = ψ.hom ≫ t'.act.act x) (hb : LBIso t.PP.L (t'.PP.L.pull ψ.hom.left))
    {K : Type} [Field K] (j : Sp K ⟶ S) (y y' : Sp K ⟶ Xo.XF c) (hy : y ≫ Y.j = j ≫ χ) (hy' : y' ≫ Y'.j = j ≫ χ')
    (hs : y ≫ pullback.snd _ _ = y' ≫ pullback.snd _ _)
    (hlev : ∀ (σ : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G) (σ' : 𝟙_ (Over (Xo.XF c)) ⟶ Y'.oF.t.G),
      ((∃ v, σ = Y.oF.etaA v ∧ σ' = Y'.oF.etaA v) ∨ ∃ v, σ = Y.oF.eta v ∧ σ' = Y'.oF.eta v) →
      ∀ g : Sp K ⟶ t.G.left, g ≫ t.G.hom = j → g ≫ m.φ = y ≫ σ.left ≫ Y.m.φ →
        g ≫ ψ.hom.left ≫ m'.φ = y' ≫ σ'.left ≫ Y'.m.φ) :
    y = y' ∧ ∀ (T : Scheme.{0}) (g : T ⟶ t.G.left) (g₁ : T ⟶ Y.oF.t.G.left) (g₂ : T ⟶ Y'.oF.t.G.left) (τ : T ⟶ Sp K),
      g ≫ t.G.hom = τ ≫ j → g₁ ≫ Y.oF.t.G.hom = τ ≫ y → g ≫ m.φ = g₁ ≫ Y.m.φ →
      g₁ ≫ Y.m0.toSABMap.φ = g₂ ≫ Y'.m0.toSABMap.φ → g₁ ≫ Y.oF.t.G.hom = g₂ ≫ Y'.oF.t.G.hom →
      g ≫ ψ.hom.left ≫ m'.φ = g₂ ≫ Y'.m.φ := by
  have hid : spMap (RingHom.id (KA l)) = 𝟙 _ := Spec.map_id _
  have hs' : y' ≫ pullback.fst _ _ ≫ Xo.s = y ≫ pullback.fst _ _ ≫ Xo.s := by
    rw [pullback.condition, reassoc_of% hs]
  obtain ⟨o, ⟨m₁⟩⟩ := obj_pull E H D l _ _ (baseKA l) (baseKA l) (RingHom.id _) _ _ _ (y ≫ pullback.fst _ _ ≫ Xo.s) y
    rfl rfl (by rw [hid, Category.comp_id]) Y.oF
  obtain ⟨o', ⟨m₂⟩⟩ := obj_pull E H D l _ _ (baseKA l) (baseKA l) (RingHom.id _) _ _ _ (y ≫ pullback.fst _ _ ≫ Xo.s) y'
    rfl rfl (by rw [hid, Category.comp_id, hs']) Y'.oF
  obtain ⟨k₁, e₁⟩ := ObjMaps.exists_sab_comp Y.m m₁.toSABMap
  obtain ⟨k₂, e₂⟩ := ObjMaps.exists_sab_comp Y'.m m₂.toSABMap
  obtain ⟨n, hn⟩ := exists_sab_fac m k₁ hy
  obtain ⟨n', hn'⟩ := exists_sab_fac m' k₂ hy'
  obtain ⟨ν, hν⟩ := exists_sabMap_of_iso hL.globalFns n n'
    ⟨inferInstance, o.t.semi.smooth, o.proper, o.t.semi.geomConnected⟩ ψ hact hb
  have hνw : ν.φ ≫ o'.t.G.hom = o.t.G.hom := ν.cart.1.w.trans (Category.comp_id _)
  have hψ : n.φ ≫ ψ.hom.left ≫ m'.φ = ν.φ ≫ m₂.toSABMap.φ ≫ Y'.m.φ := by
    rw [← e₂, hn', reassoc_of% hν]
  have key : ∀ (σ : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G) (σ' : 𝟙_ (Over (Xo.XF c)) ⟶ Y'.oF.t.G)
      (x : 𝟙_ (Over (Sp K)) ⟶ o.t.G) (x' : 𝟙_ (Over (Sp K)) ⟶ o'.t.G),
      ((∃ v, σ = Y.oF.etaA v ∧ σ' = Y'.oF.etaA v) ∨ ∃ v, σ = Y.oF.eta v ∧ σ' = Y'.oF.eta v) →
      x.left ≫ m₁.toSABMap.φ = y ≫ σ.left → x'.left ≫ m₂.toSABMap.φ = y' ≫ σ'.left →
      x.left ≫ ν.φ = 𝟙 _ ≫ x'.left := by
    intro σ σ' x x' h hx hx'
    have b : x.left ≫ o.t.G.hom = 𝟙 _ := Over.w x
    have b' : x'.left ≫ o'.t.G.hom = 𝟙 _ := Over.w x'
    have q := hlev σ σ' h (x.left ≫ n.φ) (by rw [Category.assoc, n.cart.1.w, reassoc_of% b])
      (by rw [Category.assoc, ← hn, e₁, reassoc_of% hx])
    rw [Category.id_comp]
    apply k₂.cart.1.hom_ext
    · show (_ ≫ _) ≫ k₂.φ = _ ≫ k₂.φ
      rw [e₂, Category.assoc, ← hψ, reassoc_of% hx', ← q, Category.assoc]
    · rw [Category.assoc, hνw, b, b']
  let ν' : ObjMap o o' (𝟙 _) :=
    ⟨ν, fun a => key _ _ _ _ (Or.inr ⟨a, rfl, rfl⟩) (m₁.eta a) (m₂.eta a),
      fun a => key _ _ _ _ (Or.inl ⟨a, rfl, rfl⟩) (m₁.etaA a) (m₂.etaA a)⟩
  obtain ⟨p₁, f₁⟩ := ObjComp.objMap_comp Y.m0 m₁
  obtain ⟨p₀, f₀⟩ := ObjComp.objMap_comp m₂ ν'
  obtain ⟨p₂, f₂⟩ := ObjComp.objMap_comp Y'.m0 p₀
  have hf := (Xo.rep _ _ inferInstance o).unique ⟨Category.assoc _ _ _, ⟨p₁⟩⟩
    ⟨by rw [Category.id_comp, Category.assoc, hs'], ⟨p₂⟩⟩
  have hp : m₁.toSABMap.φ ≫ Y.m0.toSABMap.φ = (ν.φ ≫ m₂.toSABMap.φ) ≫ Y'.m0.toSABMap.φ :=
    f₁.symm.trans ((objMap_eq hL.serre hf p₁ p₂).trans (f₂.trans (congrArg (· ≫ _) f₀)))
  rw [Category.id_comp] at hf
  obtain rfl : y = y' := pullback.hom_ext hf hs
  refine ⟨rfl, fun T g g₁ g₂ τ h₁ h₂ h₃ h₄ h₅ => ?_⟩
  obtain ⟨u, u₁, u₂⟩ : ∃ u : T ⟶ o.t.G.left, u ≫ m₁.toSABMap.φ = g₁ ∧ u ≫ o.t.G.hom = τ :=
    ⟨m₁.cart.1.lift g₁ τ h₂, m₁.cart.1.lift_fst _ _ _, m₁.cart.1.lift_snd _ _ _⟩
  have a₁ : u ≫ n.φ = g := by
    apply m.cart.1.hom_ext
    · show (_ ≫ _) ≫ m.φ = _ ≫ m.φ
      rw [Category.assoc, ← hn, e₁, reassoc_of% u₁, h₃]
    · rw [Category.assoc, n.cart.1.w, reassoc_of% u₂, h₁]
  have a₂ : u ≫ ν.φ ≫ m₂.toSABMap.φ = g₂ := by
    apply Y'.m0.cart.1.hom_ext
    · show (_ ≫ _) ≫ Y'.m0.toSABMap.φ = _ ≫ Y'.m0.toSABMap.φ
      rw [Category.assoc, ← hp, reassoc_of% u₁, h₄]
    · rw [Category.assoc, Category.assoc, m₂.cart.1.w, reassoc_of% hνw, reassoc_of% u₂, ← h₅, h₂]
  rw [← a₁, ← a₂, Category.assoc, hψ, Category.assoc, Category.assoc]
end ArcObj
end GlobalTheory
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
namespace ArcRigidity
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {k : Type} [Field k] {bF : c.F →+* k} {a : ArcIn D l (RingHom.id c.F) k bF}
  {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} {Y : Model Xo c β} {Y' : Model Xo c β'}
  {χ : Sp (PowerSeries k) ⟶ Y.X} {χ' : Sp (PowerSeries k) ⟶ Y'.X}
theorem core (hL : Laws) (hL₂ : Laws2) (hL₅ : Laws5)
    (W : ArcWit Y (a.restrict β) (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := k)) PowerSeries.X χ)
    (W' : ArcWit Y' (a.restrict β') (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := k)) PowerSeries.X χ')
    (y y' : Sp (FractionRing (PowerSeries k)) ⟶ Xo.XF c)
    (hy : y ≫ Y.j = jK (PowerSeries k) ≫ χ) (hy' : y' ≫ Y'.j = jK (PowerSeries k) ≫ χ')
    (hs : y ≫ pullback.snd _ _ = jK (PowerSeries k) ≫ spMap (PowerSeries.C (R := k)) ≫ spMap bF)
    (hs' : y' ≫ pullback.snd _ _ = jK (PowerSeries k) ≫ spMap (PowerSeries.C (R := k)) ≫ spMap bF) :
    y = y' ∧ ∃ ψ : W.t.G ≅ W'.t.G,
      (∀ (T : Scheme.{0}) (g : T ⟶ W.t.G.left) (g₁ : T ⟶ Y.oF.t.G.left) (g₂ : T ⟶ Y'.oF.t.G.left)
        (τ : T ⟶ Sp (FractionRing (PowerSeries k))),
        g ≫ W.t.G.hom = τ ≫ jK (PowerSeries k) → g₁ ≫ Y.oF.t.G.hom = τ ≫ y → g ≫ W.m.φ = g₁ ≫ Y.m.φ →
        g₁ ≫ Y.m0.toSABMap.φ = g₂ ≫ Y'.m0.toSABMap.φ → g₁ ≫ Y.oF.t.G.hom = g₂ ≫ Y'.oF.t.G.hom →
        g ≫ ψ.hom.left ≫ W'.m.φ = g₂ ≫ Y'.m.φ) ∧
      ((∀ (T : Scheme.{0}) (g : T ⟶ W.t.G.left) (g₁ : T ⟶ Y.oF.t.G.left) (g₂ : T ⟶ Y'.oF.t.G.left),
        g ≫ W.m.φ = g₁ ≫ Y.m.φ → g₁ ≫ Y.m0.toSABMap.φ = g₂ ≫ Y'.m0.toSABMap.φ →
        g₁ ≫ Y.oF.t.G.hom = g₂ ≫ Y'.oF.t.G.hom → g ≫ ψ.hom.left ≫ W'.m.φ = g₂ ≫ Y'.m.φ) → W.Agree W' ψ) := by
  letI := H.starRing
  obtain ⟨hD, hdat⟩ := arcWit_data_iso hL₅ E H D l Xo c k bF a O O' β β' Y Y' χ χ' W W'
  have hI : Ideal.span {(PowerSeries.X : PowerSeries k)} = IsLocalRing.maximalIdeal (PowerSeries k) :=
    PowerSeries.maximalIdeal_eq_span_X.symm
  obtain ⟨ψ, bc, hψ, hbc, hfst, hU⟩ := GlobalTheory.T.exists_iso_uniformisations_of_iso_degeneration_data hL hL₂ (PowerSeries k) _ (admissibleBase_powerSeries k) hI W'.P.D W.P.D W'.P.A W.P.A
    W'.t.G W.t.G W'.t.semi W.t.semi W'.P.U W.P.U hD
  have hx : ∀ (x : 𝓞 E) (z : W.P.D.toPre.X), hD.xe (x • z) = x • hD.xe z := by
    intro x z
    obtain ⟨z₀, rfl⟩ := W.e.surjective z
    rw [← W.e.map_smul, hdat.2.1, hdat.2.1]
    exact W'.e.map_smul x z₀
  have hB : ∀ x, (W.P.oD.onB.act x).left ≫
        (hD.e.hom.left ≫ pullback.fst W'.P.D.toPre.P.A.hom (specOf (RingHom.id (PowerSeries k)))) =
      (hD.e.hom.left ≫ pullback.fst W'.P.D.toPre.P.A.hom (specOf (RingHom.id (PowerSeries k)))) ≫
        (W'.P.oD.onB.act x).left := by
    intro x
    apply W'.spec.1.1.hom_ext
    · have h₁ : (W.P.oD.onB.act x).left ≫ W.φ = W.φ ≫ (a.oa.onB.act x).left := W.spec.2.2.2.1 x
      have h₂ : (W'.P.oD.onB.act x).left ≫ W'.φ = W'.φ ≫ (a.oa.onB.act x).left := W'.spec.2.2.2.1 x
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hdat.1).trans h₁)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hdat.1)))).symm
    · have e : (hD.e.hom.left ≫ pullback.fst W'.P.D.toPre.P.A.hom (specOf (RingHom.id (PowerSeries k)))) ≫
          W'.P.D.toPre.P.A.hom = W.P.D.toPre.P.A.hom := by
        have w : hD.e.hom.left ≫ pullback.snd W'.P.D.toPre.P.A.hom (specOf (RingHom.id (PowerSeries k))) =
          W.P.D.toPre.P.A.hom := Over.w hD.e.hom
        rw [Category.assoc, pullback.condition, ← Category.assoc, w, specOf_id, Category.comp_id]
      rw [Category.assoc, e, Over.w, Category.assoc, Over.w, e]
  have hlin := act_comm_of_isPullUnif_id hL.globalFns (PowerSeries k) _ (admissibleBase_powerSeries k) hI W'.P.D W.P.D W'.P.A W.P.A
    W'.t.G W.t.G W'.t.semi W.t.semi W'.P.U W.P.U hD bc hbc hU (𝓞 E) W'.P.oD W.P.oD W'.P.oA W.P.oA
    W'.t.act.toRingAct W.t.act.toRingAct W'.P.lin W.P.lin hx hB
  have hact : ∀ x, W.t.act.act x ≫ ψ.hom = ψ.hom ≫ W'.t.act.act x := by
    intro x
    have q := congrArg (fun z => z.left ≫ pullback.fst W'.t.G.hom (specOf (RingHom.id (PowerSeries k)))) (hlin x)
    ext
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst] at q
    rw [hfst, ← Category.assoc, hfst] at q
    exact q
  have hlev := GlobalTheory.T.uniformisedArc_iso_matches_levelPoints hL hL₂ hL₅ E H D l Xo c k bF a O O' β β' Y Y' χ χ' W W' hD hdat ψ bc hψ hbc hfst hU hact
    y y' hy hy' hs hs'
  have hb : LBIso W.t.PP.L (W'.t.PP.L.pull ψ.hom.left) := by
    obtain ⟨w, hw, -⟩ := hU.lg
    rw [← W.P.bundle, ← W'.P.bundle, ← hfst]
    exact ⟨w, hw⟩
  obtain ⟨e, h⟩ := ArcObj.point_eq hL W.m W'.m ψ hact hb _ y y' hy hy' (hs.trans hs'.symm) hlev
  exact ⟨e, ψ, h, arcWit_agree_of_isPullUnif E H D l Xo c k bF a O O' β β' Y Y' χ χ' W W' hD hdat ψ bc hψ hbc hfst hU hact⟩
end ArcRigidity
end GlobalTheory
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
theorem rigidArc_of_mono : Laws → Laws2 → Laws5 →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (k : Type) [Field k] (bF : c.F →+* k) (a : ArcIn D l (RingHom.id c.F) k bF)
    (O O' : Type) [CommRing O] [CommRing O'] (β : O →+* c.F) (β' : O' →+* c.F) (Y : Model Xo c β) (Y' : Model Xo c β')
    (χ : Sp (PowerSeries k) ⟶ Y.X) (χ' : Sp (PowerSeries k) ⟶ Y'.X)
    (W : ArcWit Y (a.restrict β) (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := k)) PowerSeries.X χ)
    (W' : ArcWit Y' (a.restrict β') (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := k)) PowerSeries.X χ')
    (y y' : Sp (FractionRing (PowerSeries k)) ⟶ Xo.XF c),
    y ≫ Y.j = jK (PowerSeries k) ≫ χ → y' ≫ Y'.j = jK (PowerSeries k) ≫ χ' →
    y ≫ pullback.snd _ _ = jK (PowerSeries k) ≫ spMap (PowerSeries.C (R := k)) ≫ spMap bF →
    y' ≫ pullback.snd _ _ = jK (PowerSeries k) ≫ spMap (PowerSeries.C (R := k)) ≫ spMap bF →
    y = y' ∧ (Mono Y.j → ∃ ψ : W.t.G ≅ W'.t.G, W.Agree W' ψ) := by
  intro hL hL₂ hL₅ E _ _ _ H D l Xo c k _ bF a O O' _ _ β β' Y Y' χ χ' W W' y y' hy hy' hs hs'
  obtain ⟨e, ψ, h, hA⟩ := ArcRigidity.core hL hL₂ hL₅ W W' y y' hy hy' hs hs'
  refine ⟨e, fun hm => ⟨ψ, hA fun T g g₁ g₂ h₁ h₂ h₃ => ?_⟩⟩
  obtain ⟨q, τ, hτ⟩ := ArcRigidity.exists_generic W g g₁ h₁
  refine h T g g₁ g₂ τ hτ ?_ h₁ h₂ h₃
  rw [← cancel_mono Y.j, ← q, hτ, Category.assoc, Category.assoc, hy]
end GlobalTheory
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
theorem arc_rigidity_two_models_of_mono : Laws → Laws2 → Laws5 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (k : Type) [Field k] (bF : c.F →+* k) (a : ArcIn D l (RingHom.id c.F) k bF) (O O' : Type) [CommRing O] [CommRing O'] (β : O →+* c.F) (β' : O' →+* c.F) (Y : Model Xo c β) (Y' : Model Xo c β') (χ : Sp (PowerSeries k) ⟶ Y.X) (χ' : Sp (PowerSeries k) ⟶ Y'.X) (W : ArcWit Y (a.restrict β) (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := k)) PowerSeries.X χ) (W' : ArcWit Y' (a.restrict β') (Ideal.span {PowerSeries.X}) (PowerSeries.C (R := k)) PowerSeries.X χ') (y y' : Sp (FractionRing (PowerSeries k)) ⟶ Xo.XF c), y ≫ Y.j = jK (PowerSeries k) ≫ χ → y' ≫ Y'.j = jK (PowerSeries k) ≫ χ' → y ≫ pullback.snd _ _ = jK (PowerSeries k) ≫ spMap (PowerSeries.C (R := k)) ≫ spMap bF → y' ≫ pullback.snd _ _ = jK (PowerSeries k) ≫ spMap (PowerSeries.C (R := k)) ≫ spMap bF → y = y' ∧ (Mono Y.j → ∃ ψ : W.t.G ≅ W'.t.G, W.Agree W' ψ) :=
  rigidArc_of_mono
end GlobalTheory
end
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
namespace GlobalTheory.ArcQ
theorem isArcFr_eq_of_overBase : Out.Laws → Out.Laws2 → Out.Laws5 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (k : Type) [Field k] (bF : c.F →+* k) (a : ArcIn Dw l (RingHom.id c.F) k bF) (V V' : ValuationSubring ℂ) (Y : Model Xo c (c.V V).subtype) (Y' : Model Xo c (c.V V').subtype) (χ : Sp (PowerSeries k) ⟶ Y.X) (χ' : Sp (PowerSeries k) ⟶ Y'.X) (W : Wit Y (a.restrict (c.V V).subtype) χ) (W' : Wit Y' (a.restrict (c.V V').subtype) χ'), χ ≫ Y.s = spMap (PowerSeries.C (R := k)) ≫ spMap (bF.comp (c.V V).subtype) → χ' ≫ Y'.s = spMap (PowerSeries.C (R := k)) ≫ spMap (bF.comp (c.V V').subtype) → ∀ (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR k)) (th : a.D₀.P.L.Sec), ThNZ th → ∀ (S : Type) [CommRing S] [Algebra c.F S] [Nontrivial S] (ι : PowerSeries k →+* S) (y y' : FrPt Xo c S), IsUnit (ι PowerSeries.X) → IsArcFr W e th ι y → IsArcFr W' e th ι y' → y = y' := by
  intro h1 h2 h5 E _ _ _ H Dw l Xo c k _ bF a V V' Y Y' χ χ' W W' hχ hχ' e th hth S _ _ _ ι y y' hι hy hy'
  have hj : Mono Y.j := GlobalTheory.ThetaShiftProofs.mono_j Y (mono_spMap_subtype _)
  have hj' : Mono Y'.j := GlobalTheory.ThetaShiftProofs.mono_j Y' (mono_spMap_subtype _)
  obtain ⟨y₀, a₁, a₂⟩ := exists_generic_lift bF Y χ hχ ι hι hy.choose
    hy.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  obtain ⟨y₀', b₁, b₂⟩ := exists_generic_lift bF Y' χ' hχ' ι hι hy'.choose
    hy'.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  obtain ⟨rfl, hψ⟩ := GlobalTheory.arc_rigidity_two_models_of_mono h1 h2 h5 E H Dw l Xo c k bF a _ _ _ _ Y Y' χ χ' W W' y₀ y₀' a₁ b₁ a₂ b₂
  obtain ⟨ψ, hψ⟩ := hψ hj
  have hy₁ := GlobalTheory.ArcQ.isArcFr_of_agree h1 h2 E H Dw l Xo c k bF a _ _ _ _ Y Y' χ χ' W W' ψ hψ y₀ a₁ b₁ hj e th hth S ι y hι hy
  exact (GlobalTheory.ArcQ.isArcFr_unique_baseChange h1 h2 E H Dw l Xo c _ _ Y' k _ _ χ' W' e th hth S ι y' hy').1 hj' y hy₁
end GlobalTheory.ArcQ
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
set_option maxHeartbeats 1000000
theorem solution : Out.Laws → Out.Laws2 → Out.Laws5 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (k : Type) [Field k] (bF : c.F →+* k) (a : ArcIn Dw l (RingHom.id c.F) k bF) (V V' : ValuationSubring ℂ) (Y : Model Xo c (c.V V).subtype) (Y' : Model Xo c (c.V V').subtype) (χ : Sp (PowerSeries k) ⟶ Y.X) (χ' : Sp (PowerSeries k) ⟶ Y'.X) (W : Wit Y (a.restrict (c.V V).subtype) χ) (W' : Wit Y' (a.restrict (c.V V').subtype) χ'), χ ≫ Y.s = spMap (PowerSeries.C (R := k)) ≫ spMap (bF.comp (c.V V).subtype) → χ' ≫ Y'.s = spMap (PowerSeries.C (R := k)) ≫ spMap (bF.comp (c.V V').subtype) → ∀ (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR k)) (th : a.D₀.P.L.Sec), ThNZ th → ∀ (S : Type) [CommRing S] [Algebra c.F S] [Nontrivial S] (ι : PowerSeries k →+* S) (y y' : FrPt Xo c S), IsUnit (ι PowerSeries.X) → IsArcFr W e th ι y → IsArcFr W' e th ι y' → y = y' := by
  first | exact @GlobalTheory.ArcQ.isArcFr_eq_of_overBase | exact GlobalTheory.ArcQ.isArcFr_eq_of_overBase | (intros; apply GlobalTheory.ArcQ.isArcFr_eq_of_overBase <;> assumption)
