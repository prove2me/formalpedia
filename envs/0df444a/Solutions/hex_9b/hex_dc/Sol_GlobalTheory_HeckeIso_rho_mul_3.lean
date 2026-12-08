-- Prove2me | solution 3 for GlobalTheory.HeckeIso.rho_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:20:48.151159+00:00
-- url     : https://prove2.me/submissions/496e2643-d5d4-4969-b9e8-0db1f26bfd79

import Mathlib
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {ρ : G →* Module.End ℂ V}
theorem solution (g h : G) (x : V) : ρ (g * h) x = ρ g (ρ h x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
