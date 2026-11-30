-- Prove2me | solution 1 for PalomarDirichlet.main_result
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:23:32.205752+00:00
-- url     : https://prove2.me/submissions/2605721c-b443-4c28-b180-1e1fab497d20

module
public import Definitions.hex_31.hex_b4.Def_PalomarDirichlet_Main
public import Definitions.hex_ef.hex_62.Def_PalomarDirichlet_Solution
public import Theorems.hex_6f.hex_b9.Thm_strict_polya_variational


set_option autoImplicit true
@[expose] public section
public section
open PalomarDirichlet
namespace PalomarDirichlet
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace (↥Ω)) (j : ℕ) (hj : 1 ≤ j) :
    ENNReal.ofReal (4 * Real.pi * j) < MeasureTheory.volume Ω * dirichletEigenvalue Ω j := by
  exact strict_polya_variational Ω hopen hbdd hsc j hj
end PalomarDirichlet
