-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AvgFree.HD.cjM_dMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:05:17.406242+00:00
-- url     : https://prove2.me/submissions/e6f423e1-1f23-430a-94b4-7904caecc339

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.HD
open PI.IwaMeasEx.MH GlobalTheory.CompanionTheory.SW
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
namespace GlobalTheory.CompanionTheory.AvgFree.HD
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (l : Fin n) (s : R ⊗[F] E)
    (y : Matrix (Fin n) (Fin n) (R ⊗[F] E)) (i j : Fin n) :
    cjM R σ (dMat R l s) y i j =
      sigR R σ (Function.update (1 : Fin n → R ⊗[F] E) l s i) * y i j *
        Function.update (1 : Fin n → R ⊗[F] E) l s j := by
  rw [cjM, dMat, Matrix.diagonal_map (map_zero _), Matrix.diagonal_transpose, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
end GlobalTheory.CompanionTheory.AvgFree.HD
