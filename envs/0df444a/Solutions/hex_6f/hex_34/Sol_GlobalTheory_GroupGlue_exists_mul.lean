-- Prove2me | solution 1 for GlobalTheory.GroupGlue.exists_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:57:15.168915+00:00
-- url     : https://prove2.me/submissions/e43f0634-d76e-4187-8ee3-88a51a9796e9

import Mathlib
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_e1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfCharts
import Theorems.hex_98.hex_29.Thm_GlobalTheory_GroupGlue_ext_small
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_GroupGlue_exists_glue
import Theorems.hex_e5.hex_34.Thm_GlobalTheory_GroupGlue_exists_lift
import Theorems.hex_7f.hex_48.Thm_GlobalTheory_GroupGlue_base_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.GroupGlue
variable {X : Scheme.{0}} (𝒰 : X.OpenCover.{0})
variable {𝒰} {G : Over X} {H : ∀ i, Over (𝒰.X i)} {ψ : ∀ i, (H i).left ⟶ G.left}
variable [∀ i, GrpObj (H i)]
namespace GlobalTheory.GroupGlue
theorem _root_.solution (hm : MulCompat ψ) (hψ : ∀ i, IsPullback (ψ i) (H i).hom G.hom (𝒰.f i)) :
    ∃ m : G ⊗ G ⟶ G, ∀ (i : 𝒰.I₀) (S : Scheme.{0}) (u : S ⟶ 𝒰.X i) (a b : Over.mk u ⟶ H i) (T : Over X)
      (x y : T ⟶ G) (g : S ⟶ T.left), a.left ≫ ψ i = g ≫ x.left → b.left ≫ ψ i = g ≫ y.left →
        (a * b).left ≫ ψ i = g ≫ (lift x y ≫ m).left := by
  obtain ⟨z, hz⟩ := exists_glue 𝒰 (G ⊗ G).hom
    (fun S g w => ∃ (i : 𝒰.I₀) (u : S ⟶ 𝒰.X i) (a b : Over.mk u ⟶ H i), a.left ≫ ψ i = g ≫ (fst G G).left ∧
      b.left ≫ ψ i = g ≫ (snd G G).left ∧ (a * b).left ≫ ψ i = w)
    (fun i S g u hu => by
      obtain ⟨a, ha⟩ := exists_lift hψ i u (g ≫ (fst G G).left) (by simp [hu, pullback.condition])
      obtain ⟨b, hb⟩ := exists_lift hψ i u (g ≫ (snd G G).left) (by simp [hu, pullback.condition])
      exact ⟨_, i, u, a, b, ha, hb, rfl⟩)
    (fun S S' k g _ ⟨i, u, a, b, ha, hb, hw⟩ => ⟨i, k ≫ u, res k u ≫ a, res k u ≫ b, by simp [res, ha],
      by simp [res, hb], by rw [← MonObj.comp_mul]; simp [res, ← hw]⟩)
    (fun S g w w' ⟨i, u, a, b, ha, hb, hw⟩ ⟨j, v, a', b', ha', hb', hw'⟩ => by
      rw [← hw, ← hw']
      exact hm i j S u v a b a' b' (ha.trans ha'.symm) (hb.trans hb'.symm))
  have hzG : z ≫ G.hom = (G ⊗ G).hom := by
    refine ext_small 𝒰 (G ⊗ G).hom fun i S g u hu => ?_
    obtain ⟨a, ha⟩ := exists_lift hψ i u (g ≫ (fst G G).left) (by simp [hu, pullback.condition])
    obtain ⟨b, hb⟩ := exists_lift hψ i u (g ≫ (snd G G).left) (by simp [hu, pullback.condition])
    rw [← Category.assoc, hz S g _ ⟨i, u, a, b, ha, hb, rfl⟩, ← base_eq hψ (a * b)]
    exact hu
  refine ⟨Over.homMk z hzG, fun i S u a b T x y g ha hb => ?_⟩
  have e1 := hz S (g ≫ (lift x y).left) _ ⟨i, u, a, b,
    by rw [Category.assoc, ← Over.comp_left, lift_fst]; exact ha,
    by rw [Category.assoc, ← Over.comp_left, lift_snd]; exact hb, rfl⟩
  rw [← e1]
  simp
end GlobalTheory.GroupGlue
