-- Prove2me | solution 1 for Formalism.L2.Col.GSDBC.Lifts.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:29:18.018275+00:00
-- url     : https://prove2.me/submissions/fd506717-4abf-497f-8816-da9f96888a81

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
import Theorems.hex_fa.hex_b8.Thm_Formalism_L2_Col_GSDBC_lift_smul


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
theorem _root_.solution {A' : Module.End L S'.EqFun} {A : Module.End K S.EqFun} (hA : b.Lifts A' A) (a : K) :
    b.Lifts (ι a • A') (a • A) := by
  intro φ
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hA φ, lift_smul]
end Lifts
end Formalism.L2.Col.GSDBC
