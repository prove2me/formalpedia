-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Sz6.Icc_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:16.479758+00:00
-- url     : https://prove2.me/submissions/c6d26f95-c27b-4d7c-bc88-289db42512b1

import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.Sz Finset
open Formalism.FourierDecayAlt.P.Sz6
theorem solution (n : ℕ) : Icc 1 n = Ico 1 (n + 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
