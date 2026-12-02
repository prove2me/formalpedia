-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.ge_l_pow_d
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T03:06:27.0974+00:00
-- url     : https://prove2.me/submissions/588ca41a-ca5b-442d-8816-2320cdb7f1f9

import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
theorem _root_.solution : V.Ge 1 ((V.l : C) ^ d)  := by
  unfold Formalism.L2.FormalSeriesBounds.VF.Ge
  rw [AddValuation.map_pow, V.v_l]
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have : ((1 : ℝ) : WithTop ℝ) ≤ ((d : ℝ) : WithTop ℝ) := by exact_mod_cast (by exact_mod_cast hd : (1 : ℝ) ≤ d)
  simpa using this

