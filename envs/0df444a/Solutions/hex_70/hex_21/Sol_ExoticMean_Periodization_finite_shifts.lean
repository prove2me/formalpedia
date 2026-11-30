-- Prove2me | solution 1 for ExoticMean.Periodization.finite_shifts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:51.510909+00:00
-- url     : https://prove2.me/submissions/27cd61da-1f46-4a83-b8c5-87f7ef5fee23

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (f : TestFunction) (r : ℝ) :
    Function.HasFiniteSupport (fun k : ℤ => f.val (r + k)) := by
  obtain ⟨n, hn⟩ := f.supported
  apply (window n r).finite_toSet.subset
  intro k hk
  by_contra h
  exact hk (outside_window f hn r k h)
end ExoticMean.Periodization
