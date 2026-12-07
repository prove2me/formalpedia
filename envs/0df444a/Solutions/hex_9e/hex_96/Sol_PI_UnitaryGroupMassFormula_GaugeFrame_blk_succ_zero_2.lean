-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.GaugeFrame.blk_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:44.134032+00:00
-- url     : https://prove2.me/submissions/81d8d9e5-0be2-476d-8e88-4ef160473d5d

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_65.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFrameIso_MulFirstColumnOfUnitColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GaugeFrame
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (τ : S →+* S)
variable {m : ℕ}
theorem solution (c : S) (A : Matrix (Fin m) (Fin m) S) (i : Fin m) :
    blk c A i.succ 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
