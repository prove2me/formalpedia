-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__98b1547eec5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:04:21.095175+00:00
-- url     : https://prove2.me/submissions/9ed3ba17-cef2-479f-8620-e5dc64a58abf

import Mathlib
import Definitions.hex_b3.hex_fe.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ExistsGeneratingSectionsTwist
import Definitions.hex_d7.hex_a6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CohFinite
import Theorems.hex_23.hex_01.Thm_GroundTheory_Arith_SchemeCoh_finite_of_exact_noetherian
import Theorems.hex_46.hex_a5.Thm_GroundTheory_Arith_SchemeCoh_shortExact_abSC
import Theorems.hex_55.hex_ee.Thm_P2M_GroundTheory_Arith_SchemeCoh_H_exact__8bc15c0024ca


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
    (h₁ : FiniteH.{w'} A S.X₁) (h₃ : FiniteH.{w'} A S.X₃) : FiniteH.{w'} A S.X₂ := fun p =>
  have := h₁ p
  have := h₃ p
  finite_of_exact_noetherian (H.linearMap A S.f p) (H.linearMap A S.g p)
    fun y hy => H.exact₂ (shortExact_abSC hS) y hy
end FiniteH
end GroundTheory.Arith.SchemeCoh
