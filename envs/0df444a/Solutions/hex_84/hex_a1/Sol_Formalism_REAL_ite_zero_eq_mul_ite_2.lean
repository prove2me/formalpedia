-- Prove2me | solution 2 for Formalism.REAL.ite_zero_eq_mul_ite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:50.847288+00:00
-- url     : https://prove2.me/submissions/40fb77ef-6551-4e98-bddb-c1394bb25342

import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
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
open Formalism Formalism.REAL
theorem solution (P : Prop) [Decidable P] (x : ℂ) :
    (if P then x else 0) = x * (if P then 1 else 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
