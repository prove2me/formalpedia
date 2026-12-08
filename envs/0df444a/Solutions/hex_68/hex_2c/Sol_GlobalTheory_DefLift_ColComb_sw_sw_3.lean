-- Prove2me | solution 3 for GlobalTheory.DefLift.ColComb.sw_sw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:26.875168+00:00
-- url     : https://prove2.me/submissions/ff7568b3-7fe7-4d5c-861e-a2ba1945849b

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
