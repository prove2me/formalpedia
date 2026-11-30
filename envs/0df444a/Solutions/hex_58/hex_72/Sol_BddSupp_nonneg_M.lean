-- Prove2me | solution 1 for BddSupp.nonneg_M
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:01.557848+00:00
-- url     : https://prove2.me/submissions/71237cf6-b835-4b43-88c0-4004cc1fa884

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) : 0 ≤ M := (abs_nonneg _).trans (hf.bdd 0)
end BddSupp
