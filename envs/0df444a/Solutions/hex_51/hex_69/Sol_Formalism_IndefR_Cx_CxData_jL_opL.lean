-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.jL_opL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:21:48.757722+00:00
-- url     : https://prove2.me/submissions/b61260e2-750e-457a-af17-4d70a1b6f720

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Theorems.hex_8c.hex_fc.Thm_Formalism_IndefR_Cx_semilin_comp_eq_constr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution (hL : X.KFormL) (j : Bs.J) (t : Bs.Tup) (i : A.OpL j t) (x : A.FL j t) :
    X.jL j t (A.opL j t i x) = X.opLC j t i (X.jL j t x) := by
  unfold opLC
  rw [dif_pos (hL j t)]
  exact semilin_comp_eq_constr _ (X.jL j t) (hL j t).1 (hL j t).2.ge (A.opL j t i) x
end Formalism.IndefR.Cx.CxData
