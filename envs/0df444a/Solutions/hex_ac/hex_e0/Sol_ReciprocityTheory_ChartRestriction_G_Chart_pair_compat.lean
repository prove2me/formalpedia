-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Chart.pair_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:37.631221+00:00
-- url     : https://prove2.me/submissions/604a8a88-a488-48d1-ba8a-c14f42802cf3

import Definitions.hex_0b.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ScalePowMono
import Definitions.hex_df.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PairCompat
import Theorems.hex_5a.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_Chart_away_ext
import Theorems.hex_50.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_Chart_away_unit
import Theorems.hex_a6.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_res
import Theorems.hex_6a.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Chart_res_scale
import Theorems.hex_f9.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_away_uniq
import Theorems.hex_3c.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_restrict
import Theorems.hex_97.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_Chart_unit_of_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Type} [CommRing S] {G : Over (Spec (CommRingCat.of S))} [GrpObj G] [∀ s : S, Smooth (Gs G s).hom]
set_option maxHeartbeats 800000
namespace ReciprocityTheory.ChartRestriction.G.Chart
theorem _root_.solution (a b t : S) (C : Chart (Gs G a)) {y₀ : sp (R₀ := S) (DualNumber (Localization.Away t)) ⟶ G}
    {za : sp (R₀ := S) (DualNumber (Localization.Away a)) ⟶ G} {zb : sp (R₀ := S) (DualNumber (Localization.Away b)) ⟶ G}
    (ha : TanS za) (hb : TanS zb) (N₁ : ℕ)
    (har : spMap (dualMapS (qL a t)) ≫ za =
      spMap (scaleS (S := S) (algebraMap S (Qv a t) t ^ N₁)) ≫ spMap (dualMapS (qR a t)) ≫ y₀)
    (hbr : spMap (dualMapS (qL b t)) ≫ zb =
      spMap (scaleS (S := S) (algebraMap S (Qv b t) t ^ N₁)) ≫ spMap (dualMapS (qR b t)) ≫ y₀) :
    ∃ M : ℕ, spMap (scaleS (S := S) (algebraMap S (Qv a b) t ^ M)) ≫ spMap (dualMapS (qL a b)) ≫ za =
      spMap (scaleS (S := S) (algebraMap S (Qv a b) t ^ M)) ≫ spMap (dualMapS (qR a b)) ≫ zb := by
  have ut : IsUnit (algebraMap S (Rv a b t) t) := by
    rw [IsScalarTower.algebraMap_apply S (Qv a b) (Rv a b t)]
    exact IsLocalization.Away.algebraMap_isUnit _
  have ua : IsUnit (algebraMap S (Rv a b t) a) :=
    unit_of_map (B := Qv a b) (unit_of_map (B := Localization.Away a) (away_unit a))
  have ub : IsUnit (algebraMap S (Rv a b t) b) := unit_of_map (B := Qv a b) (isUnit_qv a b)
  obtain ⟨ρa, -⟩ : ∃ f : Qv a t →ₐ[S] Rv a b t, True := ⟨qHom a t _ ua ut, trivial⟩
  obtain ⟨ρb, -⟩ : ∃ f : Qv b t →ₐ[S] Rv a b t, True := ⟨qHom b t _ ub ut, trivial⟩
  apply tanS_away_uniq C (A := Qv a b) t (tanS_restrict _ ha) (tanS_restrict _ hb)
  have e1 : spMap (dualMapS (IsScalarTower.toAlgHom S (Qv a b) (Rv a b t))) ≫ spMap (dualMapS (qL a b)) ≫ za =
      spMap (scaleS (S := S) (algebraMap S (Rv a b t) t ^ N₁)) ≫ spMap (dualMapS (ρa.comp (qR a t))) ≫ y₀ := by
    rw [res_res, show (IsScalarTower.toAlgHom S (Qv a b) (Rv a b t)).comp (qL a b) = ρa.comp (qL a t) from away_ext _ _ _,
      ← res_res, har, res_scale, map_pow, AlgHom.commutes, res_res]
  have e2 : spMap (dualMapS (IsScalarTower.toAlgHom S (Qv a b) (Rv a b t))) ≫ spMap (dualMapS (qR a b)) ≫ zb =
      spMap (scaleS (S := S) (algebraMap S (Rv a b t) t ^ N₁)) ≫ spMap (dualMapS (ρb.comp (qR b t))) ≫ y₀ := by
    rw [res_res, show (IsScalarTower.toAlgHom S (Qv a b) (Rv a b t)).comp (qR a b) = ρb.comp (qL b t) from away_ext _ _ _,
      ← res_res, hbr, res_scale, map_pow, AlgHom.commutes, res_res]
  rw [e1, e2, show ρa.comp (qR a t) = ρb.comp (qR b t) from away_ext _ _ _]
end ReciprocityTheory.ChartRestriction.G.Chart
