-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Lattice.exists_basis_span_eq_of_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:08.973182+00:00
-- url     : https://prove2.me/submissions/87be96e9-9fcc-4813-9f51-2bdbbe4424e4

import Mathlib
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestTer
import Definitions.hex_08.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBasisSubsetOfSaturatedSubmodule
import Theorems.hex_d0.hex_b2.Thm_UpperTheory_Reformulated_B_Yha6_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lattice
namespace GlobalTheory.CompanionTheory.Ar.Lattice
theorem _root_.solution (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (N : Submodule ℤ Λ)
    (hN : ∀ (v : Λ) (n : ℤ), n ≠ 0 → n • v ∈ N → v ∈ N) :
    ∃ (k n : ℕ) (b : Module.Basis (Fin n) ℤ Λ) (f : Fin k → Fin n),
      Function.Injective f ∧ Submodule.span ℤ (Set.range fun i => b (f i)) = N :=
  _root_.UpperTheory.Reformulated.B.Yha6.main Λ N hN
end GlobalTheory.CompanionTheory.Ar.Lattice
