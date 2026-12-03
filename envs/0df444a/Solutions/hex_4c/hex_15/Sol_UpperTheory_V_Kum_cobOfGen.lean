-- Prove2me | solution 1 for UpperTheory.V.Kum.cobOfGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T20:06:50.730477+00:00
-- url     : https://prove2.me/submissions/7c2e9d57-ffab-45a4-a7c0-27edba7b8da1

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryOfGenerator
import Definitions.hex_86.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_CobOfGen
import Theorems.hex_29.hex_05.Thm_UpperTheory_Reformulated_B_CoboundaryOfGenerator_cobOfGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
namespace UpperTheory.V.Kum
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] (χ : Γ →* ℤ_[l]ˣ) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R Γ M) (γ : Γ),
    Continuous χ → ContAction ρ → (∀ g, χ g = 1 → ∀ m, ρ g m = m) → (∀ g, χ g ∈ (Subgroup.zpowers (χ γ)).topologicalClosure) → (Function.Surjective fun m => ρ γ m - m) →
    ∀ z ∈ Z1 ρ, (∀ g, χ g = 1 → z g = 0) → z ∈ B1 ρ :=
  _root_.UpperTheory.Reformulated.B.CoboundaryOfGenerator.cobOfGen
end UpperTheory.V.Kum
