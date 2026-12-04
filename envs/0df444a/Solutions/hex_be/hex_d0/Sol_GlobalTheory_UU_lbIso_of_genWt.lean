-- Prove2me | solution 1 for GlobalTheory.UU.lbIso_of_genWt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:21.870142+00:00
-- url     : https://prove2.me/submissions/f5afce3d-2211-4927-9b72-d50ffb5dc346

import Mathlib
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitOfIsWtZero
import Theorems.hex_08.hex_45.Thm_GlobalTheory_UU_unit_ext_of_flat
import Theorems.hex_8b.hex_f4.Thm_GlobalTheory_UU_TQ_exists_unit_of_isWt_zero
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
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
open GlobalTheory GlobalTheory.UU
namespace GlobalTheory.UU
theorem _root_.solution : ∀ (S : Scheme.{0}) (X : Type) [AddCommGroup X] (G : Over S) [GrpObj G] (Q : TQ G X) (N N' : LB Q.B.left) (u : LB.Gen (N.pull Q.q.left)) (u' : LB.Gen (N'.pull Q.q.left)) (χ : X), N.IsLB → N'.IsLB → Q.GenWt N u χ → Q.GenWt N' u' χ → LBIso N N' := by
  intro S X _ G _ Q N N' u u' χ _ _ hu hu'
  have := Q.q_flat
  have := Q.q_surj
  have key : ∀ (k : N'.ι) (j : N.ι), ∃ a : Γ(Q.B.left, N'.U k ⊓ N.U j)ˣ, ∀ y, Q.q.left y ∈ N'.U k ⊓ N.U j →
      gm Q.q.left y _ a = gm (𝟙 _) y _ (u'.s fun _ => k) * (gm (𝟙 _) y _ (u.s fun _ => j))⁻¹ := by
    intro k j
    have l₁ : Q.q.left ⁻¹ᵁ (N'.U k ⊓ N.U j) ≤ (N'.pull Q.q.left).U fun _ => k := fun _ hx => mem_pull.2 hx.1
    have l₂ : Q.q.left ⁻¹ᵁ (N'.U k ⊓ N.U j) ≤ (N.pull Q.q.left).U fun _ => j := fun _ hx => mem_pull.2 hx.2
    have w := ((hu'.2 fun _ => k).res l₁).mul ((hu.2 fun _ => j).inv.res l₂)
    rw [add_neg_cancel] at w
    obtain ⟨a, ha⟩ := Q.exists_unit_of_isWt_zero _ (res l₁ (u'.s _) * res l₂ (u.s _)⁻¹) w
    refine ⟨a, fun y hy => ?_⟩
    have e := gm_pull (𝟙 _) Q.q.left y _ hy a
    rw [Category.id_comp] at e
    rw [← e, ha, map_mul, gm_res (𝟙 _) y l₁ hy, gm_res (𝟙 _) y l₂ hy, map_inv]
  choose a ha using key
  have tr : ∀ (M : LB Q.B.left) (t : LB.Gen (M.pull Q.q.left)), t.IsGen → ∀ (i i' : M.ι) (y : G.left),
      Q.q.left y ∈ M.U i → Q.q.left y ∈ M.U i' →
      gm (𝟙 _) y _ (t.s fun _ => i) = gm Q.q.left y _ (M.g i i') * gm (𝟙 _) y _ (t.s fun _ => i') := by
    intro M t ht i i' y hi hi'
    have hm : y ∈ (M.pull Q.q.left).U (fun _ => i) ⊓ (M.pull Q.q.left).U (fun _ => i') :=
      ⟨mem_pull.2 hi, mem_pull.2 hi'⟩
    have e := congrArg (gm (𝟙 _) y _) (ht (fun _ => i) (fun _ => i'))
    rw [map_mul, gm_res _ y _ hm, gm_res _ y _ hm, gm_pull_g M Q.q.left (𝟙 _) y _ _ hm.1 hm.2, Category.id_comp] at e
    exact e
  refine ⟨⟨fun p => a p.1 p.2⟩, fun p p' => unit_ext_of_flat Q.q.left fun y hy => ?_⟩
  have e₁ := (gm_res Q.q.left y inf_le_left hy (a p.1 p.2)).trans (ha _ _ y hy.1)
  have e₂ := (gm_res Q.q.left y inf_le_right hy (a p'.1 p'.2)).trans (ha _ _ y hy.2)
  have e₃ : gm Q.q.left y _ ((LB.div N' N).g p p') =
      gm Q.q.left y _ (N'.g p.1 p'.1) * (gm Q.q.left y _ (N.g p.2 p'.2))⁻¹ :=
    (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res _ y _ hy _) ((map_inv _ _).trans (congrArg _ (gm_res _ y _ hy _))))
  refine e₁.trans (Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·) e₃ e₂)).symm)
  rw [tr N' u' hu'.1 p.1 p'.1 y hy.1.1 hy.2.1, tr N u hu.1 p.2 p'.2 y hy.1.2 hy.2.2,
    mul_inv, _root_.mul_mul_mul_comm]
end GlobalTheory.UU
