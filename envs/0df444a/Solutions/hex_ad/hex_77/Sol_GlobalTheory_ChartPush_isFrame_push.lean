-- Prove2me | solution 1 for GlobalTheory.ChartPush.isFrame_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:26.561593+00:00
-- url     : https://prove2.me/submissions/dd096b35-ef45-43cd-a3db-c69cab5903fb

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Theorems.hex_d7.hex_89.Thm_GlobalTheory_ChartPush_lam_comm
import Theorems.hex_cf.hex_19.Thm_GlobalTheory_ChartPush_prod_lam
import Theorems.hex_82.hex_ed.Thm_GlobalTheory_ChartPush_cub_val
import Theorems.hex_92.hex_a5.Thm_GlobalTheory_ChartPush_ad_val
import Theorems.hex_df.hex_74.Thm_GlobalTheory_ChartPush_jpt_push
import Theorems.hex_e5.hex_11.Thm_GlobalTheory_ChartPush_val_pe
import Theorems.hex_03.hex_b1.Thm_GlobalTheory_ChartPush_val_scale
import Theorems.hex_ec.hex_5e.Thm_GlobalTheory_ChartPush_val_three
import Theorems.hex_c6.hex_5c.Thm_GlobalTheory_ChartPush_psJet_zero_of
import Theorems.hex_b5.hex_87.Thm_GlobalTheory_ChartPush_ad_zero
import Theorems.hex_0f.hex_cc.Thm_GlobalTheory_ChartPush_alg_three
import Theorems.hex_94.hex_04.Thm_GlobalTheory_ChartPush_alg_one
import Theorems.hex_99.hex_46.Thm_GlobalTheory_ChartPush_alg_two
import Theorems.hex_17.hex_ec.Thm_P2M_GlobalTheory_ChartPush_corr_of_val__0547eb0d86c0
import Theorems.hex_16.hex_cb.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_wL
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_21.hex_50.Thm_GlobalTheory_FrameAdjSeries_pt_X
import Theorems.hex_28.hex_66.Thm_GlobalTheory_FrameAdjSeries_pt_act
import Theorems.hex_56.hex_aa.Thm_GlobalTheory_FrameAdjSeries_pt_law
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
open GlobalTheory.FrameAdjSeries
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X} {x0' : Sp S ⟶ X'}
variable {d : ℕ} {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t'.G.left)} {uvec : κ → Fin d → S}
  {x' : ∀ m, jOG x0' d m 1 ⟶ t'.G} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable {e' : ∀ m, FrTyG t' x0' d x' m} {e : ∀ m, FrTyG t x0 d x m}
set_option maxHeartbeats 800000
namespace GlobalTheory.ChartPush
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme t'.G) (hw : w.IsGen)
    (hcub : LB.Gen.Maps (LB.linCombIso w (thφ t'.G (x3 t'.G)) thε) t'.cub.t (ν.cm.thetaPull t.PP.L t.cub.t))
    (hc : IsChartG t' x0' d F act tg uvec x') (hx : ∀ m, (x' m).left ≫ ν.φ = (x m).left) (he : FrRel w e' e)
    (hg : ∀ m, (e m).IsGen) {ph1 ph2 : MvPowerSeries (Fin 3 × Fin d) S} {sy : MvPowerSeries (Fin 2 × Fin d) S}
    {ad : 𝓞 E → MvPowerSeries (Fin 2 × Fin d) S} (had : ∀ c, MvPowerSeries.constantCoeff (ad c) = 1)
    (hf : IsFrameG t' x0' d x' F act ph1 ph2 sy ad e') : IsFrameG t x0 d x F act ph1 ph2 sy ad e := by
  refine ⟨hg, fun m => ?_, fun m => ?_, fun m => ?_, fun c => ?_⟩
  · obtain ⟨u, hu, hr⟩ := hf.ph1 m
    refine ⟨u, hu, corr_of_val₂ t' fun Z r z J J' hJ hJ' => ?_⟩
    have k := (val_pull hJ' _ _ _).symm.trans ((val_corr hJ' hr r).trans (val_three hJ' _ _ _ _ _))
    have k₀ := cub_val hJ hJ' hcub (jpt_push hx m (0 : Fin 3)) (jpt_push hx m (1 : Fin 3)) (jpt_push hx m (2 : Fin 3)) r
    have k₁ := val_pe he hJ hJ' (fun j => psIn d m ![0, 1] (F j)) (fun j => MvPolynomial.X ((2 : Fin 3), j)) r
      (a := jptG t' x0' d x' m (0 : Fin 3) * jptG t' x0' d x' m (1 : Fin 3)) (pt_law hc m ![0, 1]) (pt_X m _)
    have k₂ := val_pe he hJ hJ' (fun j => MvPolynomial.X ((0 : Fin 3), j)) (fun j => MvPolynomial.X ((2 : Fin 3), j)) r (pt_X m _) (pt_X m _)
    have k₃ := val_pe he hJ hJ' (fun j => MvPolynomial.X ((1 : Fin 3), j)) (fun j => MvPolynomial.X ((2 : Fin 3), j)) r (pt_X m _) (pt_X m _)
    exact (val_pull hJ _ _ _).trans ((alg_three k₀ k k₁ k₂ k₃).trans (val_three hJ _ _ _ _ _).symm)
  · obtain ⟨u, hu, hr⟩ := hf.ph2 m
    refine ⟨u, hu, corr_of_val₂ t' fun Z r z J J' hJ hJ' => ?_⟩
    have k := (val_pull hJ' _ _ _).symm.trans ((val_corr hJ' hr r).trans (val_three hJ' _ _ _ _ _))
    have k₀ := cub_val hJ hJ' hcub (jpt_push hx m (1 : Fin 3)) (jpt_push hx m (2 : Fin 3)) (jpt_push hx m (0 : Fin 3)) r
    have k₁ := val_pe he hJ hJ' (fun j => MvPolynomial.X ((0 : Fin 3), j)) (fun j => psIn d m ![1, 2] (F j)) r
      (b := jptG t' x0' d x' m (1 : Fin 3) * jptG t' x0' d x' m (2 : Fin 3)) (pt_X m _) (pt_law hc m ![1, 2])
    have k₂ := val_pe he hJ hJ' (fun j => MvPolynomial.X ((0 : Fin 3), j)) (fun j => MvPolynomial.X ((1 : Fin 3), j)) r (pt_X m _) (pt_X m _)
    have k₃ := val_pe he hJ hJ' (fun j => MvPolynomial.X ((0 : Fin 3), j)) (fun j => MvPolynomial.X ((2 : Fin 3), j)) r (pt_X m _) (pt_X m _)
    rw [lam_comm] at k₁ k₂ k₃
    exact (val_pull hJ _ _ _).trans ((alg_three k₀ k k₁ k₂ k₃).trans (val_three hJ _ _ _ _ _).symm)
  · obtain ⟨u, hu, hr⟩ := hf.sy m
    refine ⟨u, hu, corr_of_val₂ t' fun Z r z J J' hJ hJ' => ?_⟩
    have k := (val_corr hJ' hr r).trans (val_scale hJ' _ _ _)
    have k₀ := he m _ r z J J' hJ hJ'
    have p := prod_lam (𝟙 (jOG x0' d m 2)) (jptG t' x0' d x' m (0 : Fin 2)) (jptG t' x0' d x' m (1 : Fin 2))
      (fun q => om w z J J' (r ≫ q))
    have k₁ := val_pe he hJ hJ' (fun j => MvPolynomial.X ((1 : Fin 2), j)) (fun j => MvPolynomial.X ((0 : Fin 2), j)) r (pt_X m _) (pt_X m _)
    rw [lam_comm] at k₁
    simp only [Over.id_left, Category.id_comp] at p
    exact (alg_one k₀ p k k₁).trans (val_scale hJ _ _ _).symm
  · obtain ⟨wL', hw', hall⟩ := hf.ad c
    obtain ⟨wL, hwL, hn⟩ := GermB.exists_wL t c
    refine ⟨wL, hwL, fun m => ?_⟩
    obtain ⟨u, hu, hr⟩ := hall m
    obtain ⟨u₀, hu₀, hr₀⟩ := hall 0
    have hu₁ : u₀ = 1 := Units.ext (hu₀.trans (psJet_zero_of _ (had c)))
    refine ⟨u, hu, corr_of_val₂ t' fun Z r z J J' hJ hJ' => ?_⟩
    have k' := (val_mul hJ' _ _ _).symm.trans ((val_corr hJ' hr r).trans (val_scale hJ' _ _ _))
    rw [val_pull hJ'] at k'
    have z₀ := ad_zero hc hu₁ hr₀ hJ' (m := m) r
    have k₀ := ad_val hJ hJ' hG hA hw hwL hw' (fun r => hn _ r z J hJ) (jpt_push hx m (0 : Fin 2))
      (jpt_push hx m (1 : Fin 2)) r z₀
    have k₁ := val_pe he hJ hJ' (fun j => psIn d m ![0] (act c j)) (fun j => MvPolynomial.X ((1 : Fin 2), j)) r
      (a := jptG t' x0' d x' m (0 : Fin 2) ≫ t'.act.act c) (pt_act hc m ![0] c) (pt_X m _)
    have k₂ := val_pe he hJ hJ' (fun j => MvPolynomial.X ((0 : Fin 2), j)) (fun j => psIn d m ![1] (act (H.bar c) j)) r
      (b := jptG t' x0' d x' m (1 : Fin 2) ≫ t'.act.act (H.bar c)) (pt_X m _) (pt_act hc m ![1] (H.bar c))
    refine (val_mul hJ _ _ _).trans (Eq.trans ?_ (val_scale hJ _ _ _).symm)
    rw [val_pull hJ]
    exact alg_two k₀ k' k₁ k₂
end GlobalTheory.ChartPush
