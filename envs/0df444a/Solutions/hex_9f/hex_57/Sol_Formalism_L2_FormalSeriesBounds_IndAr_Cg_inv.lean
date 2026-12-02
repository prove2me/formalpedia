-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.Cg.inv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T03:06:15.947652+00:00
-- url     : https://prove2.me/submissions/64c4bcc2-c927-4413-bbbb-1149168474ef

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
variable {C : Type} [Field C] {V : VF C}
theorem _root_.solution {δ : ℝ} {x x' : C} (hx : V.v x = 0) (hx' : V.v x' = 0) (h : Cg V δ x x') : Cg V δ x⁻¹ x'⁻¹  := by
  unfold Formalism.L2.FormalSeriesBounds.IndAr.Cg Formalism.L2.FormalSeriesBounds.VF.Ge at h ⊢
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hx
    simp at hx
  have hx0' : x' ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hx'
    simp at hx'
  have e : x⁻¹ - x'⁻¹ = -(x - x') * (x⁻¹ * x'⁻¹) := by
    field_simp
    ring
  rw [e, AddValuation.map_mul, AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_inv,
    AddValuation.map_inv, hx, hx']
  simpa using h

