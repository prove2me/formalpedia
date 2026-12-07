-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.ScalarCastIdentities.min_add_max
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:53.51569+00:00
-- url     : https://prove2.me/submissions/fcd625b5-2ab5-4ac3-8383-c2ebc783e2fb

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_b8.hex_f1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmMove
import Definitions.hex_bd.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AlgebraicQuantumDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ScalarCastIdentities
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
theorem solution {t : ℕ} (a b : Fin t) : ((min a b : Fin t) : ℕ) + ((max a b : Fin t) : ℕ) = (a : ℕ) + (b : ℕ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
