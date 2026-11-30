-- Prove2me | solution 1 for BN.constStrictMono_bijective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:53:52.20699+00:00
-- url     : https://prove2.me/submissions/de13971e-1de3-49be-afd2-d86983eea672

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
theorem _root_.solution : Bijective constStrictMono := by
  refine ⟨fun a b h ↦ ?_, fun S ↦ ?_⟩
  · simpa [constStrictMono] using congrArg (fun t : StrictMonoFin3 1 ↦ t.1 0) h
  · refine ⟨S.1 0, Subtype.ext (funext fun i ↦ ?_)⟩
    simp [constStrictMono, Subsingleton.elim i 0]
end BN
