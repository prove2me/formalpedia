-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_iso_linComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:59:36.927845+00:00
-- url     : https://prove2.me/submissions/5f59df50-075b-4bab-b96c-c0d731441e62

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
  IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hL : L.IsLB) {K : Type} [Fintype K] (φ : K → (X' ⟶ X)) (ε : K → ℤ)
    (h : FormEq φ ε (fun _ : PUnit => F) (fun _ => 1)) : LBIso (LB.LinComb L φ ε) (L.pull F) := by
  obtain ⟨t, ht, -⟩ := exists_gen hL (φ' := Sum.elim (fun _ : PUnit => F) φ) (ε' := Sum.elim (fun _ => 1) (fun k => -ε k))
    (fun U _ k => (Fintype.prod_empty _).trans (Eq.symm ((prod_sum₂ (K := PUnit) (K' := K) (U := U) _ (h U k).symm
      (prod_neg _ _ rfl)).trans (mul_inv_cancel _)))) (LB.oneGen L (Y := X'))
    (fun i j => (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm)
  have le : ∀ p : (PUnit → L.ι) × (K → L.ι), LB.wchart L (fun _ : PUnit => F) p.1 ⊓ LB.wchart L φ p.2 ≤
      LB.wchart L (Sum.elim (fun _ : PUnit => F) φ) (Sum.elim p.1 p.2) := fun p y hy => Set.mem_iInter.2 fun k => by
    rcases k with k | k
    exacts [Set.mem_iInter.1 hy.1 k, Set.mem_iInter.1 hy.2 k]
  refine ⟨⟨fun p => res (le p) (t.s (Sum.elim p.1 p.2))⟩, fun p q => unit_ext fun y hy => ?_⟩
  refine ((gm_res _ y _ hy _).trans ((gm_res _ y _ hy.1 _).trans (gen_trans ht (𝟙 X') y (le p hy.1) (le q hy.2)))).trans
    (Eq.symm ((map_mul _ _ _).trans (congrArg₂ (· * ·) ((gm_div _ _ (𝟙 X') y p q hy).trans ?_)
      ((gm_res _ y _ hy _).trans (gm_res _ y _ hy.2 _)))))
  exact (congrArg₂ (fun a b => a * b⁻¹) (gm_linComb L _ _ (𝟙 X') y p.1 q.1 hy.1.1 hy.2.1)
    (gm_linComb L φ ε (𝟙 X') y p.2 q.2 hy.1.2 hy.2.2)).trans
    (Eq.symm ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) rfl (prod_neg _ ε rfl))))
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
