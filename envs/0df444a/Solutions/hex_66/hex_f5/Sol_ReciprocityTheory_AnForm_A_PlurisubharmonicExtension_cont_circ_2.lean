-- Prove2me | solution 2 for ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.cont_circ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:28:16.066934+00:00
-- url     : https://prove2.me/submissions/1e01529e-3a55-4776-8e95-a5c73902fed3

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology MeasureTheory
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open ReciprocityTheory.AnForm.A
variable {D : ℕ} {U : Set (Fin D → ℂ)} {S : Finset (Fin D)} {u : (Fin D → ℂ) → ℝ} {C κ : ℝ}
theorem solution (x w : Fin D → ℂ) (r : ℝ) : Continuous (fun θ : ℝ => x + circleMap 0 r θ • w) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold circleMap; first | fun_prop | continuity | measurability | simp_all | aesop)
