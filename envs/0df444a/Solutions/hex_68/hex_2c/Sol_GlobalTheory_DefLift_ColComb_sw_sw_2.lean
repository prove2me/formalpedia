-- Prove2me | solution 2 for GlobalTheory.DefLift.ColComb.sw_sw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:43:50.328525+00:00
-- url     : https://prove2.me/submissions/ac1e5d12-7727-485d-853e-726ececfae87

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_2c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLieStatement
import Definitions.hex_b9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.ColComb
variable {ι : Type} {m n : ℕ}
theorem solution (v : ι × Fin m × Fin n) : sw ι n m (sw ι m n v) = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
