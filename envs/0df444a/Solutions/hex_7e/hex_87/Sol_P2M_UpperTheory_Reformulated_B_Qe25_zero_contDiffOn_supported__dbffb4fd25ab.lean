-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_Qe25_zero_contDiffOn_supported__dbffb4fd25ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:45:34.882704+00:00
-- url     : https://prove2.me/submissions/02067d18-39b3-4ae9-9ea8-cf1dc1b1ad65

import Mathlib
import Definitions.hex_6d.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlgebraSmulCommClassComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qe25.zero_contDiffOn_supported
theorem _root_.solution.{u_1} :
    ∀ (m : ℕ) (E : Type u_1) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E],
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (0 : (Fin m → ℂ) → E) (UpperTheory.Reformulated.B.Qe25.OmX m) ∧
        ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, (0 : (Fin m → ℂ) → E) x = (0 : E) := by
  intro m E _ _
  exact ⟨contDiffOn_const, fun _ _ ↦ rfl⟩
end UpperTheory.Reformulated.B.Qe25.zero_contDiffOn_supported
