-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Ux3.column_index_first_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:49:54.694491+00:00
-- url     : https://prove2.me/submissions/1b45bd21-620e-49da-9f49-91a2f45ce41c

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux3
variable {k j ρ : ℕ}
theorem solution (a : Fin j) : (eC j ρ (Sum.inl a)).val = a.val := by 
  rfl
