-- Prove2me | solution 1 for GlobalTheory.ChartPush.ad_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:14.051272+00:00
-- url     : https://prove2.me/submissions/b233cd31-9b41-4da2-b0d2-df114b23c090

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
import Theorems.hex_03.hex_b1.Thm_GlobalTheory_ChartPush_val_scale
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_47.hex_06.Thm_GlobalTheory_FrameAdjSeries_frame_origin_jet_one
import Theorems.hex_a2.hex_42.Thm_GlobalTheory_FrameAdjSeries_jetSubstP_zero_eq
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
namespace GlobalTheory.ChartPush
theorem _root_.solution (hc : IsChartG t' x0' d F act tg uvec x') {c : 𝓞 E} {wL : AdT t' c} {u : (Jet S (Fin 2 × Fin d) 0)ˣ}
    (hu : u = 1) (hr : LB.Gen.Corr t'.PP.L _ _ _ _
        (LB.mulGen t'.PP.L _ _ _ _
          (LB.pullGen t'.PP.L _ _ wL (lift (jptG t' x0' d x' 0 (0 : Fin 2)) (jptG t' x0' d x' 0 (1 : Fin 2))).left)
          (peG t' x0' d x' e' 0 ![fun j => psIn d 0 ![0] (act c j), fun j => MvPolynomial.X ((1 : Fin 2), j)]))
        (scaleGenG t' _ _ (unitΓ u)
          (peG t' x0' d x' e' 0 ![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn d 0 ![1] (act (H.bar c) j)])))
    {Z : Scheme.{0}} {z : Z} {J'} (hJ' : Good t'.PP.L z J') {m : ℕ} (r : Z ⟶ Sp (Jet S (Fin 2 × Fin d) m)) :
    val wL (r ≫ (lift (1 : jOG x0' d m 2 ⟶ t'.G) (1 : jOG x0' d m 2 ⟶ t'.G)).left) z J' = 1 := by
  let σ : jOG x0' d m 2 ⟶ jOG x0' d 0 2 := homAt x0' ((Algebra.ofId S _).comp jetAug)
  have j₀ : ∀ i : Fin 2, jptG t' x0' d x' 0 i = 1 := fun i => by rw [jptG, frame_origin_jet_one hc, MonObj.comp_one]
  have hι : σ ≫ lift (jptG t' x0' d x' 0 (0 : Fin 2)) (jptG t' x0' d x' 0 (1 : Fin 2)) =
      lift (1 : jOG x0' d m 2 ⟶ t'.G) (1 : jOG x0' d m 2 ⟶ t'.G) := by
    rw [j₀, j₀, comp_lift, MonObj.comp_one]
  have h1 := val_corr hJ' hr (r ≫ σ.left)
  rw [val_mul hJ', val_pull hJ', val_scale hJ', hu, show unitΓ (1 : (Jet S (Fin 2 × Fin d) 0)ˣ) = 1 from map_one _,
    map_one, _root_.one_mul] at h1
  have hpe : val (peG t' x0' d x' e' 0 ![fun j => psIn d 0 ![0] (act c j), fun j => MvPolynomial.X ((1 : Fin 2), j)])
      (r ≫ σ.left) z J' =
      val (peG t' x0' d x' e' 0 ![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn d 0 ![1] (act (H.bar c) j)])
        (r ≫ σ.left) z J' := by
    refine (val_pull hJ' _ _ _).trans (Eq.trans ?_ (val_pull hJ' _ _ _).symm)
    rw [jetSubstP_zero_eq]
  rw [hpe, mul_eq_right, Category.assoc, ← Over.comp_left, hι] at h1
  exact h1
end GlobalTheory.ChartPush
