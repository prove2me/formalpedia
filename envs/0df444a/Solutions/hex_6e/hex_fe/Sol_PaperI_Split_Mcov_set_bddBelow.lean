-- Prove2me | solution 1 for PaperI.Split.Mcov_set_bddBelow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:56:03.491542+00:00
-- url     : https://prove2.me/submissions/41784d89-5e10-4476-a68a-46079b45ceb0

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution :
    BddBelow {v : ℝ | ∃ z : CliqueEdge G → ℝ, ResidualCover G z ∧
      v = ∑ e, (1 - kappa G e) * z e} := by
  refine' ⟨ ∑ e : CliqueEdge G, Min.min ( 1 - G.kappa e ) 0, fun v hv => _ ⟩;
  rcases hv with ⟨ z, hz, rfl ⟩ ; exact Finset.sum_le_sum fun e _ => by cases le_or_gt 0 ( 1 - G.kappa e ) <;> nlinarith [ hz.1 e, min_le_left ( 1 - G.kappa e ) 0, min_le_right ( 1 - G.kappa e ) 0 ] ;
end PaperI.Split
