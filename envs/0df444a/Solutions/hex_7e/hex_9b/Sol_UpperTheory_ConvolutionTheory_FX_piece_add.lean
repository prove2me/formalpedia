-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.FX.piece_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:23:39.523211+00:00
-- url     : https://prove2.me/submissions/912eac7c-5f9f-4cd9-8726-93b137977918

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_9f.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PieceAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology PositivityTheory.Rg.Fx
namespace UpperTheory.ConvolutionTheory.FX
theorem _root_.solution :
    ∀ (ι : Type) [Fintype ι] (k : ℕ), (∀ f g : EP ι, piece k (f + g) = piece k f + piece k g) ∧ piece k (0 : EP ι) = 0 ∧ ∀ (v : ι → ℝ) (p : MvPolynomial ι ℂ), piece k (AddMonoidAlgebra.single v p : EP ι) = ∑ b ∈ Finset.range (k + 1), homogeneousComponent (k - b) p * (C ((b.factorial : ℂ)⁻¹) * lin v ^ b) := by
  intro ι _ k
  refine ⟨fun f g => ?_, ?_, fun v p => ?_⟩
  · unfold piece
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro a; simp
    · intro a b c; simp [add_mul, Finset.sum_add_distrib]
  · unfold piece
    simp
  · unfold piece
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
    simp
end UpperTheory.ConvolutionTheory.FX
