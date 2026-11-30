-- Prove2me | solution 1 for BN.strictMono_of_monotone_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:30.137553+00:00
-- url     : https://prove2.me/submissions/1a195664-0827-4945-a189-3ffe96d32b7a

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic

set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]
namespace BN
theorem _root_.solution {α β : Type*}
    [LinearOrder α] [PartialOrder β] {f : α → β}
    (hmono : Monotone f) (hinj : Injective f) : StrictMono f :=
  hmono.strictMono_of_injective hinj
end BN
