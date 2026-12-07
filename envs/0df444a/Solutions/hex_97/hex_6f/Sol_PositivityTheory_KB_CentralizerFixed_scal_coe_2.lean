-- Prove2me | solution 2 for PositivityTheory.KB.CentralizerFixed.scal_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:34.930485+00:00
-- url     : https://prove2.me/submissions/8f8f98c4-6dd4-439e-a0ca-6da5d8774b41

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
import Definitions.hex_49.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ActLEqOfScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
omit [NumberField L]
theorem solution (s : InfinitePlace L → ℂˣ) (w : InfinitePlace L) :
    ((scal L N s w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = Matrix.scalar (Fin N) (s w : ℂ) := by 
  rfl
