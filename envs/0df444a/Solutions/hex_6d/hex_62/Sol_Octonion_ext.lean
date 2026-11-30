-- Prove2me | solution 1 for Octonion.ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:44:20.725936+00:00
-- url     : https://prove2.me/submissions/7d09ea7f-6cfa-4e1f-9f06-00d883f7216b

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution {a b : Octonion} (h : ∀ i, a.coords i = b.coords i) : a = b := by
  cases a; cases b; congr; funext i; exact h i
end Octonion
