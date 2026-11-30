-- Prove2me | solution 1 for GlobalTheory.SW.KernSym.apolar_norm_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:01:35.606703+00:00
-- url     : https://prove2.me/submissions/a5738724-8aeb-41ee-a8cd-d4b17e95dbe4

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
variable {σ W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.SW.KernSym
theorem _root_.solution [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P ≠ 0) {t : σ → ℝ}
    (ht : ∀ s, 0 < t s) :
    0 < ∑ m ∈ P.support, ((∏ s, (m s).factorial : ℕ) : ℝ) * (∏ s, t s ^ m s) *
        Complex.normSq (P.coeff m) := by
  refine Finset.sum_pos (fun m hm => ?_) (MvPolynomial.support_nonempty.2 hP)
  refine mul_pos (mul_pos ?_ (Finset.prod_pos fun s _ => pow_pos (ht s) _))
    (Complex.normSq_pos.2 (MvPolynomial.mem_support_iff.1 hm))
  exact_mod_cast Finset.prod_pos fun s _ => Nat.factorial_pos _
end GlobalTheory.SW.KernSym
