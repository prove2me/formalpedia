-- Prove2me | solution 1 for GlobalTheory.ActSpread.exists_universal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:54:00.232583+00:00
-- url     : https://prove2.me/submissions/6daa1b4c-31ba-4ab9-901d-dfba247b8c2b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OActSpreadFromDenseFibresAbelianScheme
import Theorems.hex_6f.hex_62.Thm_GlobalTheory_ActSpread_act_zero
import Theorems.hex_95.hex_cb.Thm_GlobalTheory_ActSpread_act_neg
import Theorems.hex_ae.hex_ef.Thm_GlobalTheory_ActSpread_compat_one
import Theorems.hex_84.hex_6a.Thm_GlobalTheory_ActSpread_compat_mul
import Theorems.hex_92.hex_74.Thm_GlobalTheory_ActSpread_compat_inv
import Theorems.hex_65.hex_1d.Thm_GlobalTheory_ActSpread_compat_comp
import Theorems.hex_b6.hex_e8.Thm_GlobalTheory_ActSpread_compat_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ActSpread
variable {O : Type} [CommRing O] {S : Scheme.{0}} {A : Over S} [GrpObj A]
namespace GlobalTheory.ActSpread
theorem _root_.solution [IsCommMonObj A] {J : Type} (a : J → O) (act₀ : J → (A ⟶ A))
    (hcl : Subring.closure (Set.range a) = ⊤) (hh : ∀ j, IsMonHom (act₀ j)) (c : O) :
    ∃ f : A ⟶ A, IsMonHom f ∧ ∀ (T : Scheme.{0}) (x : T ⟶ S) (G : Over T) [GrpObj G] (φ : G.left ⟶ A.left)
      (act : OAct O G), IsGrpPullback G A x φ → (∀ j, (act.act (a j)).left ≫ φ = φ ≫ (act₀ j).left) →
      (act.act c).left ≫ φ = φ ≫ f.left := by
  have m1 : IsMonHom (1 : A ⟶ A) := by
    rw [Hom.one_def]; infer_instance
  have m2 : ∀ f g : A ⟶ A, IsMonHom f → IsMonHom g → IsMonHom (f * g) := fun f g _ _ => by
    rw [Hom.mul_def]; infer_instance
  have hc : c ∈ Subring.closure (Set.range a) := hcl ▸ Subring.mem_top c
  induction hc using Subring.closure_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨act₀ j, hh j, fun _ _ _ _ _ _ _ h => h j⟩
  | zero =>
    refine ⟨1, m1, fun _ _ _ _ _ act hG _ => ?_⟩
    rw [act_zero]
    exact compat_one hG
  | one =>
    refine ⟨𝟙 A, inferInstance, fun _ _ _ _ _ act _ _ => ?_⟩
    rw [act.one]
    exact compat_id
  | add y z _ _ hy hz =>
    obtain ⟨f, hf, Hf⟩ := hy
    obtain ⟨g, hg, Hg⟩ := hz
    refine ⟨f * g, m2 f g hf hg, fun T x G _ φ act hG h => ?_⟩
    rw [act.add]
    exact compat_mul hG (Hf T x G φ act hG h) (Hg T x G φ act hG h)
  | neg y _ hy =>
    obtain ⟨f, hf, Hf⟩ := hy
    refine ⟨f⁻¹, inferInstance, fun T x G _ φ act hG h => ?_⟩
    rw [act_neg]
    exact compat_inv hG (Hf T x G φ act hG h)
  | mul y z _ _ hy hz =>
    obtain ⟨f, hf, Hf⟩ := hy
    obtain ⟨g, hg, Hg⟩ := hz
    refine ⟨f ≫ g, inferInstance, fun T x G _ φ act hG h => ?_⟩
    rw [act.mul]
    exact compat_comp (Hf T x G φ act hG h) (Hg T x G φ act hG h)
end GlobalTheory.ActSpread
