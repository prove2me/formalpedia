-- Prove2me | solution 1 for PositivityTheory.HtPt.Gc.test_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:08:17.687544+00:00
-- url     : https://prove2.me/submissions/083c3106-b080-4435-ae86-060a1b70f11d

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_00.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PLatticesAgree
import Definitions.hex_33.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PHeightOneIntersection
import Definitions.hex_71.hex_9d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcIncl
import Theorems.hex_f1.hex_91.Thm_PositivityTheory_HtPt_Gc_smul_of_height_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gc
namespace PositivityTheory.HtPt.Gc
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (M : Submodule A Ω) (x : Ω) (a b : A), M.FG → Module.Projective A M → x ∈ M → a ≠ 0 → (∀ 𝔮 : Ideal A, 𝔮.IsPrime → a ∈ 𝔮 → b ∈ 𝔮) → (∀ 𝔮 : Ideal A, 𝔮.IsPrime → 𝔮.height = 1 → b ∈ 𝔮 → ∃ s : A, s ∉ 𝔮 ∧ ∃ y ∈ M, s • x = a • y) → ∃ y ∈ M, x = a • y := by
  intro A K _ _ _ _ _ _ _ Ω _ _ _ _ M x a b _ hproj hx ha hab hloc
  have hloc' : ∀ q : Ideal A, q.IsPrime → q.height = 1 →
      ∃ s : A, s ∉ q ∧ ∃ y : M, s • (⟨x, hx⟩ : M) = a • y := by
    intro q hq hh
    by_cases hb : b ∈ q
    · obtain ⟨s, hs, y, hy, hsy⟩ := hloc q hq hh hb
      exact ⟨s, hs, ⟨y, hy⟩, Subtype.ext hsy⟩
    · exact ⟨a, fun haq => hb (hab q hq haq), ⟨x, hx⟩, rfl⟩
  obtain ⟨y, hy⟩ := smul_of_height_one ha (⟨x, hx⟩ : M) hloc'
  exact ⟨y, y.2, congrArg Subtype.val hy⟩
end PositivityTheory.HtPt.Gc
