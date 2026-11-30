-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.jS_tv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:30.58772+00:00
-- url     : https://prove2.me/submissions/50978fe8-1633-4368-9a9e-4b2e6505c96f

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_ad.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensG
import Definitions.hex_18.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensM
import Definitions.hex_0b.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_IntegralTransvectionMemSlIntegersConjugateZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap
open PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
theorem _root_.solution {i j : Fin N} (h : i ≠ j) (c : L) :
    jS L N (SpecialLinearGroup.transvection h c) = fun w => SpecialLinearGroup.transvection h (w.embedding c) := by
  funext w
  ext a b
  simp [jS, SpecialLinearGroup.transvection_coe, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp
end PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
