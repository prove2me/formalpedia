-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.FX.gen_pieces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:44:11.464816+00:00
-- url     : https://prove2.me/submissions/0c3fe5b3-d327-4fff-ae02-7cded04594a0

import Mathlib
import Definitions.hex_60.hex_7c.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_AffineCharacterGenerators_Generators
import Definitions.hex_6e.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_CoeffL1NormNonneg
import Definitions.hex_37.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PieceHom
import Definitions.hex_16.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_IntMvPolynomialCoeffAbsSumAddLe
import Definitions.hex_3f.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_AevalSingleZero
import Definitions.hex_34.hex_ad.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_GenPieces
import Theorems.hex_7d.hex_8c.Thm_UpperTheory_ConvolutionTheory_FX_generators0
import Theorems.hex_71.hex_62.Thm_UpperTheory_ConvolutionTheory_FX_piece_hom
import Theorems.hex_ae.hex_a1.Thm_UpperTheory_ConvolutionTheory_FX_piece_ren
import Theorems.hex_b1.hex_88.Thm_UpperTheory_ConvolutionTheory_FX_piece_size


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
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (n : ℕ) (f : EP (τ × Fin n)), (∀ w : τ → Equiv.Perm (Fin n), ren (fun ti : τ × Fin n => (ti.1, w ti.1 ti.2)) f = f) → ∃ (K : ℝ) (G : ℕ → MvPolynomial (τ × Fin n) ℂ), ∀ k, aeval blockE (G k) = piece k f ∧ (G k).totalDegree ≤ k ∧ _root_.PositivityTheory.Rg.Fx.l1 (G k) ≤ K ^ (k + 1) / k.factorial := by
  intro τ _ _ n f hf
  have hgen : Generators := UpperTheory.ConvolutionTheory.FX.generators0
  obtain ⟨K₁, hK₁⟩ := hgen τ n
  obtain ⟨K₂, hK₂⟩ := UpperTheory.ConvolutionTheory.FX.piece_size (τ × Fin n) f
  have h : ∀ k, ∃ G : MvPolynomial (τ × Fin n) ℂ, aeval blockE G = piece k f ∧ G.totalDegree ≤ k ∧
      _root_.PositivityTheory.Rg.Fx.l1 G ≤ K₁ ^ (k + 1) * _root_.PositivityTheory.Rg.Fx.l1 (piece k f) := fun k =>
    hK₁ k (piece k f) (UpperTheory.ConvolutionTheory.FX.piece_hom _ f k).totalDegree_le
      (fun w => by rw [← UpperTheory.ConvolutionTheory.FX.piece_ren, hf w])
  choose G hG using h
  refine ⟨|K₁| * K₂, G, fun k => ⟨(hG k).1, (hG k).2.1, ?_⟩⟩
  have h0 : 0 ≤ _root_.PositivityTheory.Rg.Fx.l1 (piece k f) := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc _root_.PositivityTheory.Rg.Fx.l1 (G k) ≤ K₁ ^ (k + 1) * _root_.PositivityTheory.Rg.Fx.l1 (piece k f) := (hG k).2.2
    _ ≤ |K₁| ^ (k + 1) * _root_.PositivityTheory.Rg.Fx.l1 (piece k f) := by
        refine mul_le_mul_of_nonneg_right ?_ h0
        rw [← abs_pow]; exact le_abs_self _
    _ ≤ |K₁| ^ (k + 1) * (K₂ ^ (k + 1) / k.factorial) :=
        mul_le_mul_of_nonneg_left (hK₂ k) (by positivity)
    _ = (|K₁| * K₂) ^ (k + 1) / k.factorial := by rw [mul_pow]; ring
end UpperTheory.ConvolutionTheory.FX
