-- Prove2me | solution 2 for GlobalTheory.ArcQ.FrAgree.theta_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:21:01.865483+00:00
-- url     : https://prove2.me/submissions/46eeb1e9-ccb7-47bc-ad81-d33c2c0369a3

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_70.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOfStatement
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingThick
import Theorems.hex_f3.hex_59.Thm_GlobalTheory_ArcQ_FrAgree_exists_local
import Theorems.hex_6e.hex_14.Thm_GlobalTheory_ArcQ_FrAgree_stU_injective
import Theorems.hex_41.hex_8c.Thm_GlobalTheory_ArcQ_FrAgree_gm_comp
import Theorems.hex_47.hex_3a.Thm_GlobalTheory_ArcQ_FrAgree_pmaps_of_genRelR
import Theorems.hex_ad.hex_23.Thm_P2M_GlobalTheory_ArcQ_FrAgree_fam_B_push_f9bd82ad4788
import Theorems.hex_3c.hex_2c.Thm_P2M_GlobalTheory_ArcQ_FrAgree_fam_B_hom_4e7e4d2705b0
import Theorems.hex_c9.hex_82.Thm_P2M_GlobalTheory_ArcQ_FrAgree_O__eq_b5637ce6b8b5
import Theorems.hex_90.hex_41.Thm_GlobalTheory_ArcQ_FrAgree_zeroTerm_move
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_SecPull_existsUnique_secPull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_2b.hex_41.Thm_GlobalTheory_expandsAt_transport
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2a.hex_a0.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull__6a8fb3a1b1a4
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_15.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_cancel
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrAgree
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR hiding gw
open Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
variable {R R₀ : Type} [CommRing R] [IsDomain R] [CommRing R₀] [IsDomain R₀] {I : Ideal R} {D D' : DegData R I}
  {A A' : PolAV (Sp (FractionRing R))} {G G' : Over (Sp R)} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
set_option maxHeartbeats 1600000
namespace GlobalTheory.ArcQ.FrAgree
theorem _root_.solution (U : UnifPre I D A G) (U' : UnifPre I D' A' G') {D₀ : DegPre R₀} {f : Sp R ⟶ Sp R₀}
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
end GlobalTheory.ArcQ.FrAgree
