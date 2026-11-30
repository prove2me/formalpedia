-- Prove2me | solution 1 for GlobalTheory.oAct_spread_of_dense_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:11:25.503042+00:00
-- url     : https://prove2.me/submissions/aa4dc656-e7c0-4490-85d8-4f550e1b9cad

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
import Theorems.hex_84.hex_6a.Thm_GlobalTheory_ActSpread_compat_mul
import Theorems.hex_65.hex_1d.Thm_GlobalTheory_ActSpread_compat_comp
import Theorems.hex_b6.hex_e8.Thm_GlobalTheory_ActSpread_compat_id
import Theorems.hex_87.hex_32.Thm_GlobalTheory_ActSpread_exists_universal
import Theorems.hex_ba.hex_f2.Thm_GlobalTheory_ActSpread_ext_of_dense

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
open GlobalTheory
open ActSpread
namespace GlobalTheory
theorem _root_.solution : ∀ (O : Type) [CommRing O] (J : Type) (a : J → O) (S : Scheme.{0}) [IsReduced S] (A : Over S) [GrpObj A] (act₀ : J → (A ⟶ A)), Subring.closure (Set.range a) = ⊤ → IsAbelianScheme A → (∀ j, IsMonHom (act₀ j)) → Dense {p : S | ∃ (K : Type) (_ : Field K) (x : Sp K ⟶ S) (G : Over (Sp K)) (_ : GrpObj G) (φ : G.left ⟶ A.left) (act : OAct O G), p ∈ Set.range x ∧ IsGrpPullback G A x φ ∧ ∀ j, (act.act (a j)).left ≫ φ = φ ≫ (act₀ j).left} → ∃ r : OAct O A, (∀ j, r.act (a j) = act₀ j) ∧ ∀ (T : Scheme.{0}) (x : T ⟶ S) (G : Over T) [GrpObj G] (φ : G.left ⟶ A.left) (act : OAct O G), IsGrpPullback G A x φ → (∀ j, (act.act (a j)).left ≫ φ = φ ≫ (act₀ j).left) → ∀ c, (act.act c).left ≫ φ = φ ≫ (r.act c).left := by
  intro O _ J a S _ A _ act₀ hcl hab hh hD
  obtain ⟨hcomm, hsm, hpr, -⟩ := hab
  choose F hF HF using fun c => ActSpread.exists_universal a act₀ hcl hh c
  have ext : ∀ f g : A ⟶ A, (∀ (K : Type) [Field K] (x : Sp K ⟶ S) (G : Over (Sp K)) [GrpObj G]
      (φ : G.left ⟶ A.left) (act : OAct O G), IsGrpPullback G A x φ →
      (∀ j, (act.act (a j)).left ≫ φ = φ ≫ (act₀ j).left) → φ ≫ f.left = φ ≫ g.left) → f = g := by
    intro f g H
    refine ActSpread.ext_of_dense f g _ hD ?_
    rintro p ⟨K, _, x, G, _, φ, act, hp, hG, hc⟩
    exact ⟨Sp K, G.left, x, G.hom, φ, hp, hG.1, H K x G φ act hG hc⟩
  refine ⟨⟨F, hF, ?_, ?_, ?_⟩, ?_, fun T x G _ φ act hG hc c => HF c T x G φ act hG hc⟩
  · refine ext _ _ fun K _ x G _ φ act hG hc => ?_
    rw [← HF 1 _ x G φ act hG hc, act.one]
    exact ActSpread.compat_id
  · intro b c
    refine ext _ _ fun K _ x G _ φ act hG hc => ?_
    rw [← HF (b * c) _ x G φ act hG hc, act.mul]
    exact ActSpread.compat_comp (HF b _ x G φ act hG hc) (HF c _ x G φ act hG hc)
  · intro b c
    refine ext _ _ fun K _ x G _ φ act hG hc => ?_
    rw [← HF (b + c) _ x G φ act hG hc, act.add]
    exact ActSpread.compat_mul hG (HF b _ x G φ act hG hc) (HF c _ x G φ act hG hc)
  · intro j
    refine ext _ _ fun K _ x G _ φ act hG hc => ?_
    rw [← HF (a j) _ x G φ act hG hc]
    exact hc j
end GlobalTheory
