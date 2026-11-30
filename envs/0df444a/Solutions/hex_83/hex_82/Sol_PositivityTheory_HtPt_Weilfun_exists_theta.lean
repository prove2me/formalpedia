-- Prove2me | solution 1 for PositivityTheory.HtPt.Weilfun.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:51:07.130726+00:00
-- url     : https://prove2.me/submissions/f2ffbc9d-fe98-4bc8-b607-c329bc885d93

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Theorems.hex_94.hex_36.Thm_PositivityTheory_HtPt_Weilfun_exists_gen_of_subsingleton
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cubN
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_d7.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_two
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq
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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Weilfun
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
namespace PositivityTheory.HtPt.Weilfun
theorem _root_.solution (c : CubicalStr G L) (N : ℕ) {T : Over S} [Subsingleton T.left] (z : T.left) (x : T ⟶ G)
    (hx : x ^ N = 1) : ∃ θ : ThetaGrp G L.L N T, θ.pt = x ∧ ∀ J, Good L.L z J → ∃ κ, ∀ y : T ⟶ G,
      val (L := L.L) (φ := ![(snd T G).left, (translPt G θ.pt).left]) (ε := ![(N : ℤ), -(N : ℤ)]) θ.φ
        (lift (𝟙 T) y).left z J = κ * cubN (cubV c z J) N 1 x y := by
  obtain ⟨u, hu⟩ := exists_gen_of_subsingleton L.isLB (K := Fin 2) ![x.left, (1 : T ⟶ G).left] ![-(N : ℤ), (N : ℤ)] z
  obtain ⟨t₁, ht₁, hv₁⟩ := exists_cubN c (1 : T ⊗ G ⟶ G) (fst T G ≫ x) (snd T G) N
  have hm : (fst T G ≫ x) ^ N = 1 := (map_pow (preHom (fst T G)) x N).symm.trans
    ((congrArg (preHom (fst T G)) hx).trans (map_one _))
  have h1 : fst T G ≫ (1 : T ⟶ G) = 1 := map_one (preHom (fst T G))
  obtain ⟨t, ht, hv⟩ := exists_gen L.isLB (φ' := ![(snd T G).left, (translPt G x).left]) (ε' := ![(N : ℤ), -(N : ℤ)])
    (fun U _ h => by
      refine (Fintype.prod_sum_type _).trans ((congrArg₂ (· * ·) (prod_two (fst T G) x 1 _ _ h) rfl).trans ?_)
      simp only [Sum.elim_inr, hm, h1, _root_.one_mul, translPt_eq]
      apply Additive.ofMul.injective
      simp [Fin.prod_univ_succ, ofMul_mul, ofMul_inv, ofMul_pow]
      module)
    (LB.mulGen L.L _ _ _ _ (LB.pullGen L.L _ _ u (fst T G).left) t₁)
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hu _) ht₁)
  refine ⟨⟨x, t, ht⟩, rfl, fun J hJ => ⟨val u (𝟙 T : T ⟶ T).left z J, fun y => ?_⟩⟩
  refine (hv _ _ z J hJ).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_pull hJ _ _ _).trans ?_)
    ((hv₁ T (lift (𝟙 T) y) z J hJ).trans ?_)))
  · rw [← Over.comp_left, lift_fst]
  · rw [lift_fst_assoc, lift_snd, Category.id_comp, show lift (𝟙 T) y ≫ (1 : T ⊗ G ⟶ G) = 1 from map_one (preHom _)]
end PositivityTheory.HtPt.Weilfun
