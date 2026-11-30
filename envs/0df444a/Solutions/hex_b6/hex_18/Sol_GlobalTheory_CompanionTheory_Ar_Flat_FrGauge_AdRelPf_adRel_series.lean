-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf.adRel_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:14:58.113406+00:00
-- url     : https://prove2.me/submissions/835cc9b0-17da-46d6-9dcc-3d6387ad5c4d

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_74.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermSubstitutionStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Definitions.hex_2b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeRelation
import Theorems.hex_19.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_left_shift_double_substitution
import Theorems.hex_6a.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_right_shift_double_substitution
import Theorems.hex_b5.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_psJet_subQ
import Theorems.hex_90.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_alg
import Theorems.hex_e5.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_jr_sq
import Theorems.hex_3c.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_jr_right
import Theorems.hex_31.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_jr_left
import Theorems.hex_0d.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_jr_qq
import Theorems.hex_19.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_val_pull1
import Theorems.hex_36.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psJet_mul
import Theorems.hex_53.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrRatio_gm_map
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_9b.hex_8f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_psJet_inj
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_chart
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_4a.hex_cd.Thm_GlobalTheory_FrameTwistCompare_jetSubstP_left
import Theorems.hex_93.hex_53.Thm_GlobalTheory_FrameTwistCompare_jetSubstP_right
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_T_abelian_quotient_germ_substitution
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_99.hex_cb.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_to__injective_2d1b9ff55e5a
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
set_option maxHeartbeats 4000000
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (X : Scheme.{0}) (t : SAB H X) (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (x : Sp k ⟶ X) (Q : AbQuot t x) (d d' : ℕ) (g : GermAt t x d) (gB : GermAt Q.tB (𝟙 (Sp k)) d'), ∀ (w : LB.Iso (t.PP.L.pull (pullback.fst t.G.hom x)) (Q.tB.PP.L.pull Q.q.left)), w.IsGen → ∀ Qs : Fin d' → PS k 1 d, (∀ i, MvPowerSeries.constantCoeff (Qs i) = 0) → (∀ m, fibPt t x (g.x m) ≫ Q.q = homAt (𝟙 (Sp k)) (sub1 Qs m) ≫ gB.x m) → ∀ lam : PS k 2 d, (∀ m, ∃ U : (Jet k (Fin 2 × Fin d) m)ˣ, (U : Jet k (Fin 2 × Fin d) m) = psJet m lam ∧ Tr w (cubeF t x ![jptG t x d g.x m (0 : Fin 2), jptG t x d g.x m (1 : Fin 2)]) (cφG t ![jptG t x d g.x m (0 : Fin 2), jptG t x d g.x m (1 : Fin 2)]) (fun I => (homAt (𝟙 (Sp k)) (sub2 Qs m)).left ≫ cφG Q.tB ![jptG Q.tB (𝟙 (Sp k)) d' gB.x m (0 : Fin 2), jptG Q.tB (𝟙 (Sp k)) d' gB.x m (1 : Fin 2)] I) (cε 2) (g.e m) (LB.pullGen Q.tB.PP.L (cφG Q.tB ![jptG Q.tB (𝟙 (Sp k)) d' gB.x m (0 : Fin 2), jptG Q.tB (𝟙 (Sp k)) d' gB.x m (1 : Fin 2)]) (cε 2) (gB.e m) (homAt (𝟙 (Sp k)) (sub2 Qs m)).left) (unitΓ U⁻¹)) → ∀ (a : 𝓞 E) (wL : AdTy t a) (wB : AdTy Q.tB a), wL.IsGen → wB.IsGen → AdRel t x d g.x g.B.A.act g.B.ad g.e a wL → AdRel Q.tB (𝟙 (Sp k)) d' gB.x gB.B.A.act gB.B.ad gB.e a wB → Tr w (adF t x a) (fun i => sqMap t x ≫ Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)]) (cφG t ![fst t.G t.G ≫ t.act.act a, snd t.G t.G]) i) (fun i => qq Q ≫ Sum.elim (cφG Q.tB ![fst Q.tB.G Q.tB.G, snd Q.tB.G Q.tB.G ≫ Q.tB.act.act (H.bar a)]) (cφG Q.tB ![fst Q.tB.G Q.tB.G ≫ Q.tB.act.act a, snd Q.tB.G Q.tB.G]) i) (Sum.elim (cε 2) fun I => -cε 2 I) (LB.pullGen t.PP.L _ _ wL (sqMap t x)) (LB.pullGen Q.tB.PP.L _ _ wB (qq Q)) 1 → subQ Qs (gB.B.ad a) * ev (n := 2) ![pt k d 0, comp1 (g.B.A.act (H.bar a)) (pt k d 1)] lam = ev (n := 2) ![comp1 (g.B.A.act a) (pt k d 0), pt k d 1] lam * g.B.ad a := by
  intro E _ _ _ H _ hstar X t k _ _ p _ _ x Q d d' g gB w hw Qs hQ hq lam hlam a wL wB hwL hwB hAd hAdB h4
  refine GermFun.psJet_inj fun m => ?_
  obtain ⟨U, hUl, hTr⟩ := hlam m
  obtain ⟨u, hu, hc⟩ := hAd m
  obtain ⟨uB, huB, hcB⟩ := hAdB m
  have hL := t.PP.isLB
  have hM := Q.tB.PP.isLB
  have hC := GlobalTheory.T.abelian_quotient_germ_substitution E H hstar X t k p x Q d d' g gB Qs hQ hq m
  rw [FBIdJet.psJet_mul, FBIdJet.psJet_mul, psJet_subQ Qs hQ,
    ← GlobalTheory.FrameTwistCompare.jetSubstP_right m (g.B.A.const (H.bar a)) lam,
    ← GlobalTheory.FrameTwistCompare.jetSubstP_left m (g.B.A.const a) lam, ← hUl, ← hu, ← huB]
  have hσ2 := left_shift_double_substitution (fA := g.B.A.act a) (fB := gB.B.A.act a) (Qs := Qs) (m := m) (hC a)
  have hτ2 := right_shift_double_substitution (fA := g.B.A.act (H.bar a)) (fB := gB.B.A.act (H.bar a)) (Qs := Qs) (m := m) (hC (H.bar a))
  have hcσ : (homAt x (sgL (g.B.A.act a) m)).left ≫ (homAt (𝟙 (Sp k)) (sub2 Qs m)).left =
      (homAt (𝟙 (Sp k)) (sub2 Qs m)).left ≫ (homAt (𝟙 (Sp k)) (sgL (gB.B.A.act a) m)).left :=
    congrArg (fun f => f.left) ((homAt_comp (𝟙 (Sp k)) (sub2 Qs m) (sgL (g.B.A.act a) m)).trans
      ((congrArg (homAt (𝟙 (Sp k))) hσ2).trans (homAt_comp (𝟙 (Sp k)) _ _).symm))
  have hcτ : (homAt x (sgR (g.B.A.act (H.bar a)) m)).left ≫ (homAt (𝟙 (Sp k)) (sub2 Qs m)).left =
      (homAt (𝟙 (Sp k)) (sub2 Qs m)).left ≫ (homAt (𝟙 (Sp k)) (sgR (gB.B.A.act (H.bar a)) m)).left :=
    congrArg (fun f => f.left) ((homAt_comp (𝟙 (Sp k)) (sub2 Qs m) (sgR (g.B.A.act (H.bar a)) m)).trans
      ((congrArg (homAt (𝟙 (Sp k))) hτ2).trans (homAt_comp (𝟙 (Sp k)) _ _).symm))
  have hkey : unitΓ (Units.map (sub2 Qs m : _ →* _) uB) *
        unitΓ (Units.map (sgR (g.B.A.act (H.bar a)) m : _ →* _) U) =
      unitΓ (Units.map (sgL (g.B.A.act a) m : _ →* _) U) * unitΓ u := by
    refine unit_ext (V := ⊤) fun y _ => ?_
    rw [map_mul, map_mul]
    choose JL hJL using fun χ : Sp (Jet k (Fin 2 × Fin d) m) ⟶ t.G.left => exists_chart hL (χ y)
    choose JM hJM using fun χ : Sp (Jet k (Fin 2 × Fin d) m) ⟶ Q.tB.G.left => exists_chart hM (χ y)
    have gInv : ∀ σ' : Jet k (Fin 2 × Fin d) m →ₐ[k] Jet k (Fin 2 × Fin d) m,
        gm (homAt x σ').left y ⊤ (unitΓ U⁻¹) = (gm (𝟙 _) y ⊤ (unitΓ (Units.map (σ' : _ →* _) U)))⁻¹ := fun σ' => by
      rw [show unitΓ U⁻¹ = (unitΓ U)⁻¹ from map_inv _ U, map_inv]
      exact congrArg _ (FrRatio.gm_map σ' U y)
    have E1 := (val_corr hJL hc (𝟙 _)).trans (GermB.val_scale t _ _ _ _ _ y JL hJL)
    rw [val_mul hJL] at E1
    have h1 : val (Z := Sp (Jet k (Fin 2 × Fin d) m)) wL (lift (jptG t x d g.x m (0 : Fin 2)) (jptG t x d g.x m (1 : Fin 2))).left y JL *
        val (Z := Sp (Jet k (Fin 2 × Fin d) m)) (g.e m) (homAt x (sgL (g.B.A.act a) m)).left y JL =
        gm (𝟙 (Sp (Jet k (Fin 2 × Fin d) m))) y ⊤ (unitΓ u) *
          val (Z := Sp (Jet k (Fin 2 × Fin d) m)) (g.e m) (homAt x (sgR (g.B.A.act (H.bar a)) m)).left y JL :=
      (congrArg₂ (· * ·) (val_pull1 hJL _ _) (val_pull1 hJL _ _)).symm.trans
        (E1.trans (congrArg₂ (· * ·) rfl (val_pull1 hJL _ _)))
    have E2 := (val_corr hJM hcB (homAt (𝟙 (Sp k)) (sub2 Qs m)).left).trans
      (GermB.val_scale Q.tB _ _ _ _ _ y JM hJM)
    rw [val_mul hJM] at E2
    have h2 : val (Z := Sp (Jet k (Fin 2 × Fin d) m)) wB ((homAt (𝟙 (Sp k)) (sub2 Qs m)).left ≫ (lift (jptG Q.tB (𝟙 (Sp k)) d' gB.x m (0 : Fin 2))
          (jptG Q.tB (𝟙 (Sp k)) d' gB.x m (1 : Fin 2))).left) y JM *
        val (Z := Sp (Jet k (Fin 2 × Fin d) m)) (gB.e m) ((homAt x (sgL (g.B.A.act a) m)).left ≫ (homAt (𝟙 (Sp k)) (sub2 Qs m)).left) y JM =
        gm (𝟙 (Sp (Jet k (Fin 2 × Fin d) m))) y ⊤ (unitΓ (Units.map (sub2 Qs m : _ →* _) uB)) *
        val (Z := Sp (Jet k (Fin 2 × Fin d) m)) (gB.e m) ((homAt x (sgR (g.B.A.act (H.bar a)) m)).left ≫ (homAt (𝟙 (Sp k)) (sub2 Qs m)).left) y JM :=
      (congrArg₂ (· * ·) (val_pull hJM wB _ _) ((val_pull hJM (gB.e m) _ _).trans
        (congrArg (fun r => val (gB.e m) r y JM) hcσ.symm))).symm.trans
        (E2.trans (congrArg₂ (· * ·) (FrRatio.gm_map (sub2 Qs m) uB y) ((val_pull hJM (gB.e m) _ _).trans
          (congrArg (fun r => val (gB.e m) r y JM) hcτ.symm))))
    have h3 := (hTr _ (homAt x (sgL (g.B.A.act a) m)).left y JL JM hJL hJM).trans
      (congrArg₂ (· * ·) (gInv (sgL (g.B.A.act a) m)) (val_pull hJM (gB.e m) _ _))
    have h3' := (hTr _ (homAt x (sgR (g.B.A.act (H.bar a)) m)).left y JL JM hJL hJM).trans
      (congrArg₂ (· * ·) (gInv (sgR (g.B.A.act (H.bar a)) m)) (val_pull hJM (gB.e m) _ _))
    have E4 := h4 _ (jr t x g.x m).left y JL JM hJL hJM
    have hl : ∀ I, (jr t x g.x m).left ≫ adF t x a (Sum.inl I) = (homAt x (sgR (g.B.A.act (H.bar a)) m)).left ≫
        cubeF t x ![jptG t x d g.x m (0 : Fin 2), jptG t x d g.x m (1 : Fin 2)] I := fun I =>
      congrArg (fun f => f.left) (jr_right t x g.x (g.chart.act m (H.bar a)) I.down)
    have hr : ∀ I, (jr t x g.x m).left ≫ adF t x a (Sum.inr I) = (homAt x (sgL (g.B.A.act a) m)).left ≫
        cubeF t x ![jptG t x d g.x m (0 : Fin 2), jptG t x d g.x m (1 : Fin 2)] I := fun I =>
      congrArg (fun f => f.left) (jr_left t x g.x (g.chart.act m a) I.down)
    rw [Fintype.prod_sum_type, val_pull hJL, jr_sq, val_pull hJM, jr_qq Q g.x gB.x Qs hq] at E4
    simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib, map_one, _root_.one_mul] at E4
    refine alg _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h3' (Eq.trans ?_ E4)
    refine congrArg (fun z => _ * z) (congrArg₂ (fun A B => A * B⁻¹) ?_ ?_)
    · exact Finset.prod_congr rfl fun I _ =>
        congrArg (fun ψ : Sp (Jet k (Fin 2 × Fin d) m) ⟶ (GF t x).left => wv w ψ y JL JM ^ cε 2 I) (hl I).symm
    · exact Finset.prod_congr rfl fun I _ =>
        congrArg (fun ψ : Sp (Jet k (Fin 2 × Fin d) m) ⟶ (GF t x).left => wv w ψ y JL JM ^ cε 2 I) (hr I).symm
  exact Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun.toΓ_injective _ ((map_mul _ _ _).trans
    ((congrArg Units.val hkey).trans (map_mul _ _ _).symm))
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
