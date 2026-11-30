-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__c97ce8e4212a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:04:22.115606+00:00
-- url     : https://prove2.me/submissions/32249067-7ee6-4a4f-ae7b-d35af39b7b01

import Mathlib
import Definitions.hex_b3.hex_fe.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ExistsGeneratingSectionsTwist
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Theorems.hex_ed.hex_6f.Thm_GroundTheory_Arith_SchemeCoh_H_map_zero_injective
import Theorems.hex_23.hex_01.Thm_GroundTheory_Arith_SchemeCoh_finite_of_exact_noetherian
import Theorems.hex_46.hex_a5.Thm_GroundTheory_Arith_SchemeCoh_shortExact_abSC
import Theorems.hex_57.hex_02.Thm_P2M_GroundTheory_Arith_SchemeCoh_H_exact__02328f27094f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits Abelian
universe w' u
noncomputable section
variable {X : Scheme.{u}} [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  (A : Type*) [CommRing A] [Algebra A Γ(X, ⊤)]
variable {A}
variable [IsNoetherianRing A]
namespace GroundTheory.Arith.SchemeCoh
namespace FiniteH
theorem _root_.solution {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₂ : FiniteH.{w'} A S.X₂) (h₃ : FiniteH.{w'} A S.X₃) : FiniteH.{w'} A S.X₁ := by
  intro p
  have := h₂ p
  have hS' := shortExact_abSC hS
  cases p with
  | zero =>
    have : Mono (abSC S).f := hS'.mono_f
    refine finite_of_exact_noetherian (0 : (Fin 0 → A) →ₗ[A] _) (H.linearMap A S.f 0) ?_
    intro y hy
    refine ⟨0, ?_⟩
    rw [LinearMap.zero_apply]
    exact (H.map_zero_injective.{w'} (abSC S).f (hy.trans (map_zero _).symm)).symm
  | succ p =>
    have := h₃ p
    exact finite_of_exact_noetherian (H.δLinear A hS' p) (H.linearMap A S.f (p + 1))
      fun x hx => H.exact₁ hS' rfl x hx
end FiniteH
end GroundTheory.Arith.SchemeCoh
