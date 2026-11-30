-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.good_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:30:10.151003+00:00
-- url     : https://prove2.me/submissions/c0796e45-6371-413a-abad-35376b8772cc

import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Definitions.hex_fe.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_SmoothClassInFiniteOrder
import Theorems.hex_da.hex_cd.Thm_PI_ComplexConjugateDerivative_D_add
import Theorems.hex_30.hex_b7.Thm_PI_ComplexConjugateDerivative_D_congr
import Theorems.hex_0e.hex_62.Thm_PI_ComplexConjugateDerivative_D_smul
import Theorems.hex_86.hex_6d.Thm_PI_ComplexConjugateDerivative_ss_D


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PI.ComplexConjugateDerivative
theorem _root_.solution {Φ : (B.Mat k r → E) → (B.Mat k r → E)} (hΦ : Good Φ) {b : Bool} {X : B.Mat k r}
    (hX : B.inLie k r X) : Good (fun f => Φ (D b X f)) := by
  refine ⟨fun f₁ f₂ h g hg => hΦ.1 _ _ (fun y hy => D_congr h hy hX) g hg, fun f₁ f₂ h₁ h₂ g hg => ?_,
    fun c f hf g hg => ?_⟩
  · show Φ (D b X (f₁ + f₂)) g = Φ (D b X f₁) g + Φ (D b X f₂) g
    rw [hΦ.1 _ (D b X f₁ + D b X f₂) (fun y hy => D_add h₁ h₂ hy hX) g hg]
    exact hΦ.2.1 _ _ (ss_D h₁ hX) (ss_D h₂ hX) g hg
  · show Φ (D b X (c • f)) g = c • Φ (D b X f) g
    rw [hΦ.1 _ (c • D b X f) (fun y hy => D_smul c hf hy hX) g hg]
    exact hΦ.2.2 c _ (ss_D hf hX) g hg
end PI.ComplexConjugateDerivative
