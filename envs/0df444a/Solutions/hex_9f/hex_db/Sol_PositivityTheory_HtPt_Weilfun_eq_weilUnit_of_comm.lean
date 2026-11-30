-- Prove2me | solution 1 for PositivityTheory.HtPt.Weilfun.eq_weilUnit_of_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:14:40.925131+00:00
-- url     : https://prove2.me/submissions/2356d22f-6bfb-4362-9686-9771556414bb

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Theorems.hex_23.hex_2a.Thm_PositivityTheory_HtPt_Weilfun_gm_id_weilUnit
import Theorems.hex_df.hex_41.Thm_PositivityTheory_HtPt_Weilfun_exists_good_at
import Theorems.hex_83.hex_82.Thm_PositivityTheory_HtPt_Weilfun_exists_theta
import Theorems.hex_3e.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_N_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_cd.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_H1_val_constGen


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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Weilfun
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
namespace PositivityTheory.HtPt.Weilfun
theorem _root_.solution (c : CubicalStr G L) (N : ℕ) {T : Over S} [Subsingleton T.left] {x y : T ⟶ G}
    (hx : x ^ N = 1) (hy : y ^ N = 1) (a : Γ(T.left, ⊤)ˣ)
    (h : ∀ θx θy : ThetaGrp G L.L N T, θx.pt = x → θy.pt = y → CommIsOf G L.L N θx θy a) :
    weilUnit c N T x y hx hy = a := by
  refine unit_ext fun z _ => ?_
  obtain ⟨J, hJ⟩ := exists_good_at L z
  obtain ⟨θx, rfl, vx⟩ := exists_theta c N z x hx
  obtain ⟨θy, rfl, vy⟩ := exists_theta c N z y hy
  obtain ⟨κx, vx⟩ := vx J hJ
  obtain ⟨κy, vy⟩ := vy J hJ
  have e := val_corr hJ (h θx θy rfl rfl) (lift (𝟙 T) (1 : T ⟶ G)).left
  have tr : ∀ w : T ⟶ G, (lift (𝟙 T) (1 : T ⟶ G)).left ≫ (translT G w).left = (lift (𝟙 T) w).left := fun w => by
    rw [← Over.comp_left, lift_transl, Category.id_comp, _root_.mul_one]
  have vc : val (constGen G L.L a) (lift (𝟙 T) (1 : T ⟶ G)).left z J = gm (𝟙 T.left) z ⊤ a := by
    rw [H1.val_constGen, ← Over.comp_left, lift_fst]; rfl
  have e' := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (vx 1) (((val_pull hJ _ _ _).trans
    (congrArg (val _ · z J) (tr _))).trans (vy _)))).symm.trans (e.trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
      ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (vy 1) (((val_pull hJ _ _ _).trans
        (congrArg (val _ · z J) (tr _))).trans (vx _)))) vc)))
  rw [(isCub_cubV c hJ).N_one, (isCub_cubV c hJ).N_one] at e'
  rw [gm_id_weilUnit c N hx hy z hJ, wq]
  apply Additive.ofMul.injective
  have b := congrArg Additive.ofMul e'
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at b ⊢
  linear_combination (norm := abel) b
end PositivityTheory.HtPt.Weilfun
