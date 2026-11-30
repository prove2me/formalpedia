-- Prove2me | solution 1 for UpperTheory.finite_translates_matrix_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:38:01.810588+00:00
-- url     : https://prove2.me/submissions/0a1fe0de-5af2-42d7-8960-122e34b6be94

import Mathlib
import Definitions.hex_c3.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ShiftMap
import Definitions.hex_83.hex_bc.Def_Development_AutomorphicArithmetic_WhittakerHecke_FiniteTranslatesMatrixCoefficient
import Theorems.hex_2a.hex_89.Thm_UpperTheory_Reformulated_B_ShiftMap_finite_translates_matrix_coefficient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory
theorem _root_.solution :
    ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
          (p : G →* H), Continuous p → ∀ f : H → ℂ, Continuous f →
          FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : G => fun z : H => f ((p k)⁻¹ * z))) →
          ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ), Continuous ρ ∧
            ∀ x : G →₀ ℂ, (x.sum fun k c => c • ρ k) = 0 → ∀ z, (x.sum fun k c => c * f ((p k)⁻¹ * z)) = 0 :=
  _root_.UpperTheory.Reformulated.B.ShiftMap.finite_translates_matrix_coefficient
end UpperTheory
