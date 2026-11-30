-- Prove2me | solution 1 for GlobalTheory.EquivDesc.av_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:08:32.086931+00:00
-- url     : https://prove2.me/submissions/14b41aa1-ef0b-462e-a783-1567ade43eb3

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsStalkHom
import Theorems.hex_2d.hex_99.Thm_P2M_GlobalTheory_EquivDesc_lift_act__zero_b11de49948e9
import Theorems.hex_b8.hex_07.Thm_P2M_GlobalTheory_EquivDesc_lift_act__one_76b398679955
import Theorems.hex_45.hex_db.Thm_GlobalTheory_EquivDesc_mem_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU TopologicalSpace
noncomputable section
open GlobalTheory GlobalTheory.EquivDesc
variable {S : Scheme.{0}}
variable {G H : Over S} [GrpObj G] [GrpObj H] {i : H ⟶ G} {L : LB G.left}
variable {a : LB.Gen (LB.LinComb L (actφ i) ![1, -1])}
namespace GlobalTheory.EquivDesc
theorem _root_.solution (ha : a.IsGen) {T : Over S} (t : T ⟶ H) (x : T ⟶ G) (z : T.left) {k₁ k₂ l₁ l₂ : L.ι}
    (h₁ : ((t ≫ i) * x).left z ∈ L.U k₁) (h₂ : x.left z ∈ L.U k₂)
    (g₁ : ((t ≫ i) * x).left z ∈ L.U l₁) (g₂ : x.left z ∈ L.U l₂) :
    av a t x z k₁ k₂ = gm ((t ≫ i) * x).left z _ (L.g k₁ l₁) * (gm x.left z _ (L.g k₂ l₂))⁻¹ * av a t x z l₁ l₂ := by
  refine (gen_trans ha _ z (mem_chart t x z h₁ h₂) (mem_chart t x z g₁ g₂)).trans (congrArg (· * _) ?_)
  rw [trF, Fin.prod_univ_two, lift_actφ_zero, lift_actφ_one]
  change gm _ z _ (L.g k₁ l₁) ^ (1 : ℤ) * gm _ z _ (L.g k₂ l₂) ^ (-1 : ℤ) = _
  rw [zpow_neg, zpow_one, zpow_one]
end GlobalTheory.EquivDesc
