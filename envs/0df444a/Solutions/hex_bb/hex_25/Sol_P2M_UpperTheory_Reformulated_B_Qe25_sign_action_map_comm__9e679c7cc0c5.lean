-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_Qe25_sign_action_map_comm__9e679c7cc0c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:47:02.69714+00:00
-- url     : https://prove2.me/submissions/6b1b7484-205f-4a25-bda2-341e7c18b95e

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

namespace UpperTheory.Reformulated.B.Qe25.sign_action_map_comm
theorem _root_.solution.{u_1} :
    ∀ (m : ℕ) (E : Type u_1) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] (a : ℂ) {f : (Fin m → ℂ) → E},
      f ∈
          {f : (Fin m → ℂ) → E |
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, f x = (0 : E)} →
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (a • f) (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, (a • f) x = (0 : E) := by
  intro m E _ _ a f hf
  exact ⟨hf.1.const_smul a, fun x hx ↦ by simp [hf.2 x hx]⟩
end UpperTheory.Reformulated.B.Qe25.sign_action_map_comm
