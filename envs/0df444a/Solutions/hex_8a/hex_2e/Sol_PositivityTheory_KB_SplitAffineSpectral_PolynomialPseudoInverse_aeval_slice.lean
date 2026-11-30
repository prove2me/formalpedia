-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse.aeval_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:45:09.142579+00:00
-- url     : https://prove2.me/submissions/e7eb8861-a15a-4b7e-a32e-dad8db628e89

import Definitions.hex_2c.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_RowExact
import Definitions.hex_4f.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreSteps
import Definitions.hex_3c.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_AevalSlice
import Theorems.hex_de.hex_3d.Thm_PositivityTheory_KB_SplitAffineSpectral_PolynomialPseudoInverse_pow_slice
import Theorems.hex_fc.hex_e4.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse
open NormTraceLemmas
variable {P Q : Type} [Group P] [Group Q]
namespace PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse
theorem _root_.solution (t : P) {a b : ℕ} (f : Polynomial ℝ) (x : Bi P Q a b) (x' : Fin a → Q) :
    (Polynomial.aeval (TcL t a b) f x) x' = Polynomial.aeval (mapOp (fun y => t⁻¹ * y * t) b) f (x x') := by
  induction f using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hp, hr]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      Pi.smul_apply, pow_slice]
end PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse
