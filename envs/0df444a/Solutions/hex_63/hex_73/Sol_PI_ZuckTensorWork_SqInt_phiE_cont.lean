-- Prove2me | solution 1 for PI.ZuckTensorWork.SqInt.phiE_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T11:17:19.452608+00:00
-- url     : https://prove2.me/submissions/e6b4b7b5-e4ee-43e5-84ce-4ff4047f10c0

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_57.hex_39.Def_Formalism_PeriodIntegrals_ZuckTensor
import Definitions.hex_01.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DualDefs
import Definitions.hex_79.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DualChoice
import Definitions.hex_72.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_SquareIntegrableConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open PI PI.ZuckTensorWork
open PI.UpqRep PI.ZuckTensor
open PI.ZuckTensorWork.SqInt
variable {n : ℕ}
namespace PI.ZuckTensorWork.SqInt
theorem _root_.solution (ε : Fin n → Bool) : Continuous (phiE ε) := by
  rw [(isClosedEmbeddingMatrix n ε).1.isInducing.continuous_iff]
  show Continuous (fun g : UJ (revE ε) => (coeMatrixAlt (revE ε) g).submatrix Fin.rev Fin.rev)
  exact (continuous_coeMatrix (revE ε)).matrix_submatrix Fin.rev Fin.rev
end PI.ZuckTensorWork.SqInt
