-- Prove2me | solution 1 for Formalism.IndefR.Cx.CxData.lin_uL_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:51:07.999287+00:00
-- url     : https://prove2.me/submissions/ff9e2b94-e3ad-4f1f-9b64-a2d84039359a

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Theorems.hex_bb.hex_af.Thm_Formalism_IndefR_Cx_CxData_gram_uL
import Theorems.hex_7f.hex_bf.Thm_Formalism_L2_DIV_metOfSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.IndefR.Cx.CxData
variable {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool)
namespace Formalism.IndefR.Cx.CxData
theorem _root_.solution (hW : (lv (fc X.zs) b).WF) (hn : 0 < X.nP b) (hI : X.IsoL cr b) (j : Bs.J) (t : Bs.Tup) :
    Function.Injective (lin (X.uL cr b j t)) := by
  apply lin_injective
  apply Matrix.linearIndependent_of_posDef_gram
  rw [X.gram_uL cr b hI j t]
  exact (metOfSpec _ _ ((hW.XT_herm j t).1 Bs.v0)).1.smul (Complex.zero_lt_real.mpr hn)
end Formalism.IndefR.Cx.CxData
