-- Prove2me | solution 1 for BN.Xconfig_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:46:58.580054+00:00
-- url     : https://prove2.me/submissions/b11e576b-ba26-403e-ab66-f9e0af3b761a

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (a b : ConfigIdx k p) :
    Xconfig s t ρ x a b = configVec s t ρ x a ⬝ᵥ configVec s t ρ x b :=
  rfl
end BN
