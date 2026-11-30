-- Prove2me | solution 1 for nCT.C_main_ergodic_theorem_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:29:57.81753+00:00
-- url     : https://prove2.me/submissions/5dbe3240-0f0f-4cf4-ae09-148b62e21016

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Definitions.hex_cc.hex_4e.Def_LeanNct_Auto_Tao
public import Definitions.hex_3a.hex_f0.Def_LeanNct_Theorems

set_option autoImplicit true
@[expose] public section
open nCT
public section
noncomputable section
open MeasureTheory Set ENNReal Filter
open scoped SchwartzMap Topology
variable {n : ℕ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace nCT
theorem _root_.solution (n : ℕ) (r : ℝ) : C_main_ergodic_theorem n r < ∞ :=
  ENNReal.ofReal_lt_top
end nCT
