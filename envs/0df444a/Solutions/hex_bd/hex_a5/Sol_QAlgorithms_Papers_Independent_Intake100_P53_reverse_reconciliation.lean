-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P53.reverse_reconciliation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:45:28.115838+00:00
-- url     : https://prove2.me/submissions/95a1edd7-37cd-4705-95ea-f7103b7273b2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53
import Theorems.hex_80.hex_c1.Thm_QAlgorithms_Papers_Independent_Intake100_P53_productRR_density
import Theorems.hex_ff.hex_b8.Thm_QAlgorithms_Papers_Independent_Intake100_P53_reverse_reconciliation_core

noncomputable section

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39
open QAlgorithms.Papers.Independent.Intake100.P53

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem solution (M : BinaryProductModel) :
    (∀ j, QAlgorithms.IsDensityMatrix (productRR M j)) ∧
    (∃ U : Matrix.unitaryGroup (Bool × Bool) ℂ,
      productRR M false = (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) *
        productRR M true * (U : Matrix (Bool × Bool) (Bool × Bool) ℂ).conjTranspose) ∧
    (∀ j, (productRR M j).charpoly = Polynomial.X ^ 2 *
      ∏ k : Fin 2, (Polynomial.X - Polynomial.C (conditionalSpectrum M.p M.e k : ℂ))) ∧
    QAlgorithms.vnEntropy (productRR M false) = QAlgorithms.vnEntropy (productRR M true) ∧
    QAlgorithms.vnEntropy (productRR M false) =
      -(∑ k : Fin 2, conditionalSpectrum M.p M.e k * Real.logb 2 (conditionalSpectrum M.p M.e k)) ∧
    productHolevoRR M = QAlgorithms.vnEntropy (productMixture M) -
      QAlgorithms.vnEntropy (productRR M false) := by
  have hdensity : ∀ j, QAlgorithms.IsDensityMatrix (productRR M j) := productRR_density M
  obtain ⟨hunit, hchar, heq, hent, hholevo⟩ := reverse_reconciliation_core M
  exact ⟨hdensity, hunit, hchar, heq, hent, hholevo⟩

end
