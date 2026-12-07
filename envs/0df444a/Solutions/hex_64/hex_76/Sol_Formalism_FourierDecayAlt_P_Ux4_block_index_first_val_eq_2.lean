-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Ux4.block_index_first_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:30.531558+00:00
-- url     : https://prove2.me/submissions/55072120-6b74-4327-91c8-d49ad3a51ff2

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.QuantumDeterminants
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux4
variable {k j ρ : ℕ}
theorem solution (a : Fin j) : ((eB k j ρ) (Sum.inl (Sum.inl a))).val = a.val := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
