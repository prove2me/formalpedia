-- Prove2me | solution 1 for PaperI.Split.pure_profile_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:58:22.599706+00:00
-- url     : https://prove2.me/submissions/e35285b4-fa13-47fe-801c-44ad01436517

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_06.hex_7e.Thm_PaperI_Split_weak_cover_duality
public import Theorems.hex_51.hex_7b.Thm_PaperI_Split_pure_profile_dual_cert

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
theorem _root_.solution (S : Finset (Fin G.p)) (hS : S ∈ Profiles G) :
    ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2
      ≤ McovObj G (fun e => 1 - kappaS G S e) := by
  obtain ⟨y, w, hy, hw, hdf, hval⟩ := pure_profile_dual_cert G S hS
  exact hval.trans (weak_cover_duality G (fun e => 1 - kappaS G S e) y w hy hw hdf)
end PaperI.Split
