-- Prove2me | solution 1 for GlobalTheory.UU.TrivTwist.triv_pull_div_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:07:21.540509+00:00
-- url     : https://prove2.me/submissions/51186367-9138-4e8f-8c31-3f0168ba5907

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Theorems.hex_dc.hex_9d.Thm_GlobalTheory_UU_TrivTwist_isGen_pull_iff
import Theorems.hex_8e.hex_4c.Thm_GlobalTheory_UU_TrivTwist_gm_div_g_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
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
theorem _root_.solution (M N : LB X) (hc : ∀ x : X, ∃ k, x ∈ N.U k) (hN : ∀ i j, N.g i j = 1) (f : Y ⟶ X) :
    Triv (M.pull f) ↔ Triv ((LB.div M N).pull f) := by
  have hle : ∀ p : M.ι × N.ι, ((LB.div M N).pull f).U (fun _ => p) ≤ (M.pull f).U (fun _ => p.1) :=
    fun p y hy => mem_pull.2 (mem_pull.1 hy).1
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨⟨fun P => res (hle (P PUnit.unit)) (t.s (fun _ => (P PUnit.unit).1))⟩, (isGen_pull_iff _ f _).2 ?_⟩
    intro p q y hp hq
    rw [gm_div_g_one M N hN f y p q hp hq]
    exact (gm_res (𝟙 Y) y (hle p) (mem_pull.2 hp) _).trans (((isGen_pull_iff M f t).1 ht p.1 q.1 y hp.1 hq.1).trans
      (congrArg _ (gm_res (𝟙 Y) y (hle q) (mem_pull.2 hq) _).symm))
  · rintro ⟨c, hc'⟩
    have H : ∀ (p q : M.ι × N.ι) (y : Y), f y ∈ (LB.div M N).U p → f y ∈ (LB.div M N).U q →
        gm (𝟙 Y) y (((LB.div M N).pull f).U (fun _ => p)) (c.s (fun _ => p)) =
          gm f y (M.U p.1 ⊓ M.U q.1) (M.g p.1 q.1) *
            gm (𝟙 Y) y (((LB.div M N).pull f).U (fun _ => q)) (c.s (fun _ => q)) := fun p q y hp hq => by
      rw [← gm_div_g_one M N hN f y p q hp hq]
      exact (isGen_pull_iff _ f c).1 hc' p q y hp hq
    have glue : ∀ i : M.ι, ∃ s : Γ(Y, (M.pull f).U (fun _ => i))ˣ, ∀ k : N.ι,
        res (hle (i, k)) s = c.s (fun _ => (i, k)) := fun i =>
      glue_unit _ (fun k => ((LB.div M N).pull f).U (fun _ => (i, k))) (fun k => hle (i, k))
        (fun y hy => by
          obtain ⟨k, hk⟩ := hc (f y)
          exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, mem_pull.2 ⟨mem_pull.1 hy, hk⟩⟩)
        (fun k => c.s (fun _ => (i, k))) (fun k k' y hy => by
          have h₁ := mem_pull.1 hy.1
          have h₂ := mem_pull.1 hy.2
          have e := mul_eq_right.1 (H (i, k) (i, k) y h₁ h₁).symm
          have e' := H (i, k) (i, k') y h₁ h₂
          exact e'.trans ((congrArg (· * _) e).trans (_root_.one_mul _)))
    choose s hs using glue
    refine ⟨⟨fun I => s (I PUnit.unit)⟩, (isGen_pull_iff M f _).2 fun i j y hi hj => ?_⟩
    obtain ⟨k, hk⟩ := hc (f y)
    have v : ∀ a, f y ∈ M.U a → gm (𝟙 Y) y ((M.pull f).U (fun _ => a)) (s a) =
        gm (𝟙 Y) y (((LB.div M N).pull f).U (fun _ => (a, k))) (c.s (fun _ => (a, k))) := fun a ha =>
      (gm_res (𝟙 Y) y (hle (a, k)) (mem_pull.2 ⟨ha, hk⟩) _).symm.trans (congrArg _ (hs a k))
    exact (v i hi).trans ((H (i, k) (j, k) y ⟨hi, hk⟩ ⟨hj, hk⟩).trans (congrArg _ (v j hj).symm))
end GlobalTheory.UU.TrivTwist
