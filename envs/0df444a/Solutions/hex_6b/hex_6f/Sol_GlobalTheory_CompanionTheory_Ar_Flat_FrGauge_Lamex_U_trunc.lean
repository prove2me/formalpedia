-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex.U_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:57:45.873136+00:00
-- url     : https://prove2.me/submissions/3ea15824-6adc-4eb8-ab75-27aeb4c521ec

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_41.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeneratorRatioUnitExistsStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_e9.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeTransform
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_double_substitution_truncation
import Theorems.hex_e6.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_cubeF_pre
import Theorems.hex_d9.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_tr_compare
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_val_corr_pull
import Theorems.hex_dc.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_of_gm
import Theorems.hex_53.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrRatio_gm_map
import Theorems.hex_fa.hex_db.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrRatio_jpt_tr
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_chart
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FrRatio
open ReciprocityTheory.ChartRestriction.G.DVR (pullGen_isGen)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X : Scheme.{0}}
  {t : SAB H X} {k : Type} [Field k] {x : Sp k ⟶ X} {Q : AbQuot t x} {d d' : ℕ}
  (g : GermAt t x d) (gB : GermAt Q.tB (𝟙 (Sp k)) d')
  (w : LB.Iso (t.PP.L.pull (pullback.fst t.G.hom x)) (Q.tB.PP.L.pull Q.q.left)) (Qs : Fin d' → PS k 1 d)
variable {g gB Qs}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
theorem _root_.solution (m : ℕ) (U : (Jet k (Fin 2 × Fin d) m)ˣ) (U' : (Jet k (Fin 2 × Fin d) (m + 1))ˣ)
    (h₀ : TrG g gB w Qs m (unitΓ U⁻¹)) (h₁ : TrG g gB w Qs (m + 1) (unitΓ U'⁻¹)) :
    (jetTrunc : Jet k (Fin 2 × Fin d) (m + 1) →ₐ[k] Jet k (Fin 2 × Fin d) m) (U' : Jet k (Fin 2 × Fin d) (m + 1)) = U := by
  have hL := t.PP.isLB
  have hM := Q.tB.PP.isLB
  let σ : Jet k (Fin 2 × Fin d) (m + 1) →ₐ[k] Jet k (Fin 2 × Fin d) m := jetTrunc
  have key : Units.map (σ : Jet k (Fin 2 × Fin d) (m + 1) →* Jet k (Fin 2 × Fin d) m) U'⁻¹ = U⁻¹ := by
    refine of_gm _ _ fun y => ?_
    refine (gm_map (x0 := x) σ U'⁻¹ y).symm.trans ?_
    choose JL hJL using fun χ : (Sp (Jet k (Fin 2 × Fin d) m) ⟶ t.G.left) => exists_chart hL (χ y)
    choose JM hJM using fun χ : (Sp (Jet k (Fin 2 × Fin d) m) ⟶ Q.tB.G.left) => exists_chart hM (χ y)
    refine tr_compare w h₀ h₁ (homAt x σ).left (fun I => ?_) y JL JM hJL hJM ?_ ?_
    · exact (cubeF_pre t x σ _ I).trans (congrArg (fun z => cubeF t x z I)
        (funext (Fin.forall_fin_two.2 ⟨jpt_tr g.chart m 0, jpt_tr g.chart m 1⟩)))
    · have := val_corr_pull hJL (g.trunc m) (𝟙 _)
      rw [Category.id_comp] at this
      exact this
    · have hs : (homAt x σ).left ≫ (homAt (𝟙 (Sp k)) (sub2 Qs (m + 1))).left =
          (homAt (𝟙 (Sp k)) (sub2 Qs m)).left ≫ (homAt (𝟙 (Sp k)) (jetTrunc : Jet k (Fin 2 × Fin d') (m + 1) →ₐ[k] _)).left := by
        show (homAt (𝟙 (Sp k)) σ).left ≫ _ = _
        simp only [← Over.comp_left, homAt_comp]
        rw [show σ = jetTrunc from rfl, double_substitution_truncation]
      have e1 : val (bG gB Qs (m + 1)) (homAt x σ).left y JM =
          val (gB.e (m + 1)) ((homAt x σ).left ≫ (homAt (𝟙 (Sp k)) (sub2 Qs (m + 1))).left) y JM := val_pull hJM _ _ _
      have e2 : val (bG gB Qs m) (𝟙 _) y JM =
          val (gB.e m) (𝟙 _ ≫ (homAt (𝟙 (Sp k)) (sub2 Qs m)).left) y JM := val_pull hJM _ _ _
      rw [e1, e2, hs, Category.id_comp]
      exact val_corr_pull hJM (gB.trunc m) _
  have h2 : (Units.map (σ : Jet k (Fin 2 × Fin d) (m + 1) →* Jet k (Fin 2 × Fin d) m) U')⁻¹ = U⁻¹ := by
    rw [← map_inv, key]
  exact congrArg Units.val (inv_injective h2)
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
