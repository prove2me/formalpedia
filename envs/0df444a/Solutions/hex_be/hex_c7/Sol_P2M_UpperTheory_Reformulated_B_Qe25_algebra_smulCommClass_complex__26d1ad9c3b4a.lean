-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_Qe25_algebra_smulCommClass_complex__26d1ad9c3b4a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:52:11.929961+00:00
-- url     : https://prove2.me/submissions/f5b8237a-a173-4943-934d-a756cd933665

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

namespace UpperTheory.Reformulated.B.Qe25.algebra_smulCommClass_complex
theorem _root_.solution.{u_1} :
    ∀ (m : ℕ) (E : Type u_1) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {f g : (Fin m → ℂ) → E},
      f ∈
          {f : (Fin m → ℂ) → E |
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, f x = (0 : E)} →
        g ∈
            {f : (Fin m → ℂ) → E |
              ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, f x = (0 : E)} →
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f + g) (UpperTheory.Reformulated.B.Qe25.OmX m) ∧
            ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, (f + g) x = (0 : E) := by
  intro m E _ _ f g hf hg
  exact ⟨hf.1.add hg.1, fun x hx ↦ by simp [hf.2 x hx, hg.2 x hx]⟩
end UpperTheory.Reformulated.B.Qe25.algebra_smulCommClass_complex
