-- Prove2me | solution 1 for Complex.measurable_ofReal_cpow_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:51.096641+00:00
-- url     : https://prove2.me/submissions/6b15e3ee-f6b9-4730-aa28-37299668df68

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution (c : ℂ) :
    Measurable fun x : ℝ => (x : ℂ) ^ c :=
  measurable_of_continuousOn_compl_singleton (0 : ℝ) fun x hx =>
    (continuousAt_ofReal_cpow_const x c (Or.inr hx)).continuousWithinAt
end Complex
