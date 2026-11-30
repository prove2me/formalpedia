-- Prove2me | solution 1 for GlobalTheory.FrameAdjUp.frame_adj_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:12:58.915067+00:00
-- url     : https://prove2.me/submissions/3c01ccbf-f567-494e-a256-f30504b58175

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullback
import Theorems.hex_2d.hex_ea.Thm_GlobalTheory_FrameAdjUp_pt_sub
import Theorems.hex_49.hex_d9.Thm_GlobalTheory_FrameAdjUp_pt_X
import Theorems.hex_fd.hex_61.Thm_GlobalTheory_FrameAdjUp_pe_pt
import Theorems.hex_86.hex_eb.Thm_GlobalTheory_FrameAdjUp_wl_pt
import Theorems.hex_8a.hex_90.Thm_P2M_GlobalTheory_FrameAdjUp_wl_pt__244c31cbc82b
import Theorems.hex_dd.hex_e5.Thm_GlobalTheory_FrameAdjUp_corr_up
import Theorems.hex_43.hex_db.Thm_GlobalTheory_FrameAdjUp_lift_sqMap
import Theorems.hex_a3.hex_e8.Thm_GlobalTheory_FrameAdjUp_val_ad
import Theorems.hex_93.hex_86.Thm_GlobalTheory_FrameAdjUp_psJet_zero_of
import Theorems.hex_a3.hex_fe.Thm_GlobalTheory_FrameAdjUp_aug_subst
import Theorems.hex_ba.hex_16.Thm_P2M_GlobalTheory_FrameAdjUp_pt_act__bc114f80763b
import Theorems.hex_16.hex_cb.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_wL
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_db.hex_d0.Thm_GlobalTheory_FrameSym_val_scale
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
noncomputable section
open GlobalTheory GlobalTheory.FrameAdjUp
set_option maxHeartbeats 1000000
namespace GlobalTheory.FrameAdjUp
theorem _root_.solution : Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X0 : Scheme.{0}) (t : SAB H X0) (S : Type) [CommRing S] (x0 : Sp S ⟶ X0) (t' : SAB H (Sp S)) (mp : SABMap t' t x0) (w : LB.Iso t'.PP.L (t.PP.L.pull mp.φ)), RigIso mp w → ∀ (d : ℕ) (x : ∀ m, jOG x0 d m 1 ⟶ t.G) (x' : ∀ m, jOG (𝟙 (Sp S)) d m 1 ⟶ t'.G), (∀ m, (x' m).left ≫ mp.φ = (x m).left) → IsAbelianScheme t'.G → (homAt (𝟙 (Sp S)) (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S) ≫ x' 0 = 1) → ∀ (e : ∀ m, FrTyG t x0 d x m) (e' : ∀ m, FrTyG t' (𝟙 (Sp S)) d x' m), (∀ m, (e m).IsGen) → (∀ m, (e' m).IsGen) → (∀ m, ∃ c₁ : LB.Gen (LB.LinComb t.PP.L (fun J => cφG t' ![jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2), jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2)] J ≫ mp.φ) (cε 2)), LB.Gen.Corr t.PP.L _ _ _ _ c₁ (e m) ∧ LB.Gen.Maps (LB.linCombIso w (cφG t' ![jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2), jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2)]) (cε 2)) (e' m) (flatGen t.PP.L mp.φ _ _ c₁)) → ∀ (act : 𝓞 E → Fin d → PS S 1 d) (ad : 𝓞 E → PS S 2 d) (a : 𝓞 E), (∀ m (b : 𝓞 E), x' m ≫ t'.act.act b = homAt (𝟙 (Sp S)) (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (act b p.2)) ≫ x' m) → (∀ b j, MvPowerSeries.constantCoeff (act b j) = 0) → MvPowerSeries.constantCoeff (ad a) = 1 → (∃ wL : LB.Gen (LB.LinComb t'.PP.L (Sum.elim (cφG t' ![fst t'.G t'.G, snd t'.G t'.G ≫ t'.act.act (H.bar a)]) (cφG t' ![fst t'.G t'.G ≫ t'.act.act a, snd t'.G t'.G])) (Sum.elim (cε 2) fun I => -cε 2 I)), wL.IsGen ∧ ∀ m, ∃ u : (Jet S (Fin 2 × Fin d) m)ˣ, (u : Jet S (Fin 2 × Fin d) m) = psJet m (ad a) ∧ LB.Gen.Corr t'.PP.L _ _ _ _ (LB.mulGen t'.PP.L _ _ _ _ (LB.pullGen t'.PP.L _ _ wL (lift (jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2)) (jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2))).left) (peG t' (𝟙 (Sp S)) d x' e' m ![fun j => psIn d m ![0] (act a j), fun j => X ((1 : Fin 2), j)])) (scaleGenG t' _ _ (unitΓ u) (peG t' (𝟙 (Sp S)) d x' e' m ![fun j => X ((0 : Fin 2), j), fun j => psIn d m ![1] (act (H.bar a) j)]))) → (∃ wL : LB.Gen (LB.LinComb t.PP.L (Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)]) (cφG t ![fst t.G t.G ≫ t.act.act a, snd t.G t.G])) (Sum.elim (cε 2) fun I => -cε 2 I)), wL.IsGen ∧ ∀ m, ∃ u : (Jet S (Fin 2 × Fin d) m)ˣ, (u : Jet S (Fin 2 × Fin d) m) = psJet m (ad a) ∧ LB.Gen.Corr t.PP.L _ _ _ _ (LB.mulGen t.PP.L _ _ _ _ (LB.pullGen t.PP.L _ _ wL (lift (jptG t x0 d x m (0 : Fin 2)) (jptG t x0 d x m (1 : Fin 2))).left) (peG t x0 d x e m ![fun j => psIn d m ![0] (act a j), fun j => X ((1 : Fin 2), j)])) (scaleGenG t _ _ (unitΓ u) (peG t x0 d x e m ![fun j => X ((0 : Fin 2), j), fun j => psIn d m ![1] (act (H.bar a) j)]))) := by
  intro hLaws E _ _ _ H X0 t S _ x0 t' mp w hw d x x' hx hA h0 e e' _ _ ht act ad a hact _ had ⟨v', hv', hr⟩
  obtain ⟨v, hv, hv0⟩ := GermB.exists_wL t a
  have hz : ∀ y J', Good t'.PP.L y J' → val v' (GermB.zz t').left y J' = 1 := by
    intro y J' hJ'
    obtain ⟨u, hu, hc⟩ := hr 0
    obtain rfl : u = 1 := Units.ext (hu.trans (psJet_zero_of _ had))
    let ρ : overAt (𝟙 (Sp S)) S ⟶ jOG (𝟙 (Sp S)) d 0 2 :=
      Formalism.L2.Pj.homAt (𝟙 (Sp S)) (jetAug : Jet S (Fin 2 × Fin d) 0 →ₐ[S] S)
    have hρ : ∀ φ : Fin 2 × Fin d → MvPolynomial (Fin 2 × Fin d) S,
        ρ.left ≫ (Formalism.L2.Pj.homAt (𝟙 (Sp S)) (jetSubstP 0 φ)).left = ρ.left := fun φ => by
      rw [← Over.comp_left, GermD.homAt_comp, aug_subst]
    have hj : ∀ i : Fin 2, ρ ≫ jptG t' (𝟙 (Sp S)) d x' 0 i = 1 := fun i => by
      rw [jptG, ← Category.assoc, GermD.homAt_comp, GermB.aug_copy, h0]
    have hl : ρ.left ≫ (lift (jptG t' (𝟙 (Sp S)) d x' 0 (0 : Fin 2)) (jptG t' (𝟙 (Sp S)) d x' 0 (1 : Fin 2))).left =
        (GermB.zz t').left := by
      rw [← Over.comp_left, comp_lift, hj, hj]
      refine (congrArg Over.Hom.left (comp_lift (toUnit (overAt (𝟙 (Sp S)) S)) η[t'.G] η[t'.G]).symm).trans ?_
      show (toUnit (overAt (𝟙 (Sp S)) S)).left ≫ (GermB.zz t').left = _
      have : (toUnit (overAt (𝟙 (Sp S)) S)).left = 𝟙 (Sp S) := by
        show spMap (algebraMap S S) ≫ 𝟙 _ = _
        simp [spMap]
      rw [this]; exact Category.id_comp _
    have hJ'' : Good (Z := Sp S) t'.PP.L y J' := hJ'
    have e1 := (val_mul hJ'' _ _ _).symm.trans ((val_corr hJ'' hc ρ.left).trans (GermB.val_scale t' _ _ _ _ _ y J' hJ''))
    have e2 := (congrArg₂ (· * ·) (val_pull hJ'' _ _ _) (val_pull hJ'' _ _ _)).symm.trans
      (e1.trans (congrArg₂ (· * ·) rfl (val_pull hJ'' _ _ _)))
    rw [hρ, hρ, hl, unitΓ, map_one, map_one] at e2
    exact mul_right_cancel e2
  refine ⟨v, hv, fun m => ?_⟩
  obtain ⟨u, hu, hc⟩ := hr m
  obtain ⟨c₁, hc₁, hm⟩ := ht m
  have hjx : ∀ i : Fin 2, (jptG t' (𝟙 (Sp S)) d x' m i).left ≫ mp.φ = 𝟙 _ ≫ (jptG t x0 d x m i).left := fun i => by
    rw [Category.id_comp]
    show (_ ≫ (x' m).left) ≫ _ = _ ≫ (x m).left
    rw [Category.assoc, hx]; rfl
  have hl := (lift_sqMap mp (T' := jOG (𝟙 (Sp S)) d m 2) (T := jOG x0 d m 2) (𝟙 _) _ _ _ _ (hjx 0) (hjx 1)).trans
    (Category.id_comp _)
  have hF : FormEq (Sum.elim
      (fun k => (lift (jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2)) (jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2))).left ≫ adφ t' a k)
      (fun k => (Formalism.L2.Pj.homAt (𝟙 (Sp S)) (jetSubstP m fun p : Fin 2 × Fin d =>
        (![fun j => psIn d m ![0] (act a j), fun j => X ((1 : Fin 2), j)] :
          Fin 2 → Fin d → MvPolynomial (Fin 2 × Fin d) S) p.1 p.2)).left ≫
        cφG t' ![jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2), jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2)] k)) (Sum.elim adε (cε 2))
      (fun k => (Formalism.L2.Pj.homAt (𝟙 (Sp S)) (jetSubstP m fun p : Fin 2 × Fin d =>
        (![fun j => X ((0 : Fin 2), j), fun j => psIn d m ![1] (act (H.bar a) j)] :
          Fin 2 → Fin d → MvPolynomial (Fin 2 × Fin d) S) p.1 p.2)).left ≫
        cφG t' ![jptG t' (𝟙 (Sp S)) d x' m (0 : Fin 2), jptG t' (𝟙 (Sp S)) d x' m (1 : Fin 2)] k) (cε 2) := by
    intro U _ h
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, wl_pt, wl_pt', pe_pt, pt_sub,
      Matrix.cons_val_zero, Matrix.cons_val_one, pt_X, pt_act' hact, zpow_neg, Finset.prod_inv_distrib]
    simp only [inv_mul_cancel_right]
  refine ⟨u, hu, corr_up t.PP.isLB t'.PP.isLB w _ (cε 2) (e' m) c₁ hm
    (cφG t ![jptG t x0 d x m (0 : Fin 2), jptG t x0 d x m (1 : Fin 2)]) (cε 2) (e m) hc₁ (adφ t' a) (adφ t a) adε v' v
    _ _ (fun y J J' hJ hJ' => ?_) _ _ hF (unitΓ u) hc⟩
  exact (congrArg (fun r => val v r y J) hl).symm.trans
      (val_ad mp hLaws.globalFns hA w hw.1 a v' hv' hz v hv hv0 _ y J J' hJ hJ')
end GlobalTheory.FrameAdjUp
