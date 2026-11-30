-- Prove2me | solution 1 for GlobalTheory.InertSign.bc_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:01:34.75943+00:00
-- url     : https://prove2.me/submissions/5ff380f9-a7db-4103-8fba-5b1a86022569

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Theorems.hex_81.hex_d8.Thm_GlobalTheory_InertSign_bc_ne_zero
import Theorems.hex_34.hex_ae.Thm_GlobalTheory_InertSign_bc_add_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.InertSign
namespace GlobalTheory.InertSign
theorem _root_.solution (D : D7) (T : Tor D) {N N' : ℕ} (x : VC D N N') : bc D T x 0 = 1 := by
  have h := bc_add_right D T x 0 0
  rw [add_zero] at h
  exact (mul_eq_left₀ (bc_ne_zero D T x 0)).1 h.symm
end GlobalTheory.InertSign
