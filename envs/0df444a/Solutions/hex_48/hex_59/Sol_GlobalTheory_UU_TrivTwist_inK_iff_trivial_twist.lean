-- Prove2me | solution 1 for GlobalTheory.UU.TrivTwist.inK_iff_trivial_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:16:34.620514+00:00
-- url     : https://prove2.me/submissions/f73b889c-e703-4069-9d6c-32a0e44cc833

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Theorems.hex_80.hex_8c.Thm_GlobalTheory_UU_TrivTwist_triv_pull_div_iff
import Theorems.hex_72.hex_a2.Thm_GlobalTheory_UU_TrivTwist_linComb_pw_zero_g
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.TrivTwist
variable {X Y : Scheme.{0}}
namespace GlobalTheory.UU.TrivTwist
theorem _root_.solution : ∀ (S : Scheme.{0}) (B : Over S) [GrpObj B] (L : LB B.left), L.IsLB → (pw L 0).IsLB ∧ (∃ u : LB.Gen (abelian₂ B (pw L 0)), u.IsGen) ∧ ∀ (O : LB B.left), O = pw L 0 → ∀ (T : Over S) (x : T ⟶ B), InK B L x ↔ (∀ p : (T).left, ∃ U : (T).left.Opens, p ∈ U ∧ Triv ((LB.div (translDiff B L x) (O.pull (snd (T) B).left)).pull ((fst (T) B).left ⁻¹ᵁ U).ι)) := by
  intro S B _ L hL
  refine ⟨isLB_pw hL 0, ⟨⟨fun _ => 1⟩, fun i j => ?_⟩, ?_⟩
  · exact (map_one _).trans
      ((congrArg₂ (· * ·) (linComb_pw_zero_g L _ _ i j) (map_one _)).trans (_root_.one_mul _)).symm
  · rintro O rfl T x
    refine forall_congr' fun p => exists_congr fun U => and_congr Iff.rfl ?_
    refine triv_pull_div_iff _ _ (fun y => ?_) (fun i j => linComb_pw_zero_g L _ _ i j) _
    obtain ⟨k, hk⟩ := exists_chart (isLB_pw hL 0) ((snd T B).left y)
    exact ⟨fun _ => k, mem_pull.2 hk⟩
end GlobalTheory.UU.TrivTwist
