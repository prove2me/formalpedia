-- Prove2me | solution 1 for Formalism.L2.Col.GSDBC.Lifts.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:51:37.244889+00:00
-- url     : https://prove2.me/submissions/656e52f8-fb55-4c55-ae2a-932005125d34

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
import Theorems.hex_d7.hex_52.Thm_Formalism_L2_Col_GSDBC_lift_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
open Formalism.L2.Col.GSDBC
variable {b}
namespace Formalism.L2.Col.GSDBC
namespace Lifts
theorem _root_.solution {A' B' : Module.End L S'.EqFun} {A B : Module.End K S.EqFun} (hA : b.Lifts A' A) (hB : b.Lifts B' B) :
    b.Lifts (A' - B') (A - B) := by
  intro φ
  have hs : ∀ φ ψ : S.EqFun, b.lift (φ - ψ) = b.lift φ - b.lift ψ := fun φ ψ =>
    eq_sub_of_add_eq (by rw [← lift_add, sub_add_cancel])
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hA φ, hB φ, hs]
end Lifts
end Formalism.L2.Col.GSDBC
