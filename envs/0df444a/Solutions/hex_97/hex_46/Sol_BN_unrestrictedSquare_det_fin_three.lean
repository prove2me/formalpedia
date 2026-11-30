-- Prove2me | solution 1 for BN.unrestrictedSquare_det_fin_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:42.267135+00:00
-- url     : https://prove2.me/submissions/955f2c4f-9bec-4162-8a9e-a6c5dc21c5b2

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution (a t : Fin 3 → ℝ) :
    (unrestrictedSquare a t).det =
      2 * (a 1 - a 0) * (a 2 - a 1) * (a 2 - a 0) *
        (t 1 - t 0) * (t 2 - t 1) * (t 2 - t 0) := by
  simp [det_fin_three]
  ring
end BN
