-- Prove2me | solution 1 for DirichletTransform.IsCarlsonGammaRegular.add_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:42.269616+00:00
-- url     : https://prove2.me/submissions/a1cabbfb-14d6-4ae0-bfbc-47fb2b075c7c

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma

set_option autoImplicit true
@[expose] public section
open Finset Polynomial
open Complex
public section
noncomputable section
open DirichletTransform
namespace DirichletTransform
namespace IsCarlsonGammaRegular
theorem _root_.solution {w : ℂ} (hw : IsCarlsonGammaRegular w) (m : ℕ) :
    IsCarlsonGammaRegular (w + m) := by
  intro n h
  apply hw (n + m)
  push_cast
  linear_combination h
end IsCarlsonGammaRegular
end DirichletTransform
