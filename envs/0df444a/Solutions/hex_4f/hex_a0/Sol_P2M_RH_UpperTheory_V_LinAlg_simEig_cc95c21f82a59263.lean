-- Prove2me | solution 1 for P2M_RH_UpperTheory_V_LinAlg_simEig_cc95c21f82a59263
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:57:39.231814+00:00
-- url     : https://prove2.me/submissions/dce9b00d-dc0f-40eb-ab19-d5a0d2819a8b

import Mathlib
import Definitions.hex_bb.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SimultaneousEigenvectors
import Definitions.hex_bf.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SimultaneousEigenvectors_SimEig
import Theorems.hex_83.hex_cb.Thm_UpperTheory_Reformulated_B_SimultaneousEigenvectorInvariantSubspace_simEig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.LinAlg
theorem _root_.solution :
    ∀ {K M : Type} [Field K] [IsAlgClosed K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
        {J : Type} (T : J → Module.End K M), (∀ i j : J, T i * T j = T j * T i) →
        ∀ (d : ℕ) (U : Submodule K M), Module.finrank K U = d → U ≠ ⊥ → (∀ j : J, ∀ x ∈ U, T j x ∈ U) →
        ∃ v ∈ U, v ≠ 0 ∧ ∀ j : J, ∃ c : K, T j v = c • v :=
  _root_.UpperTheory.Reformulated.B.SimultaneousEigenvectorInvariantSubspace.simEig
end UpperTheory.V.LinAlg
