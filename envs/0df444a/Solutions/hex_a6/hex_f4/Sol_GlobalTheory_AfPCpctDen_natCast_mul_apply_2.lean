-- Prove2me | solution 2 for GlobalTheory.AfPCpctDen.natCast_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:14:10.652621+00:00
-- url     : https://prove2.me/submissions/5c59bf29-1b8f-4ca7-bdea-65e9c0836e45

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_e4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonPosDenominatorOfIsCompactFiniteAdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GlobalTheory.LKTrip GlobalTheory.LKMid
open scoped TensorProduct Classical RestrictedProduct
open GlobalTheory GlobalTheory.AfPCpctDen
theorem solution {p : ℕ} (n : ℕ) (a : AfP p) (v : AwayP p) :
    (LevelExists.rp ((n : AfP p) * a)).1 v = (n : v.1.adicCompletion ℚ) * (LevelExists.rp a).1 v := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
