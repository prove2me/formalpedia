-- Prove2me | solution 1 for Formalism.IndefR.CxPass.hypL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:44:46.71938+00:00
-- url     : https://prove2.me/submissions/094ceed3-347a-4b78-85a5-f4d186f0b39e

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_b6.hex_15.Thm_Formalism_IndefR_CxPass_spL
import Theorems.hex_7b.hex_b8.Thm_Formalism_IndefR_Cx_CSDForm_csumForm_apply
import Theorems.hex_51.hex_69.Thm_Formalism_IndefR_Cx_CxData_jL_opL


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
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  {A : FamIn K G Pl0 T m} {X : CxData A.fam.amb}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)} {Zsc : DefSub A.fam.amb → IndefScale A.fam.base}
open LevelOperators
namespace Formalism.IndefR.CxPass
theorem _root_.solution {s : ℕ} (hok : A.fam.Ok s) (hK : X.KFormL) (cv : CrdV A.fam.amb)
    (hcv : ∀ j t (x y : A.fam.amb.FL j t), cv.hL j t x y = CSDForm.csumForm (A.fam.L j t).S x y)
    (hJ : X.JIsoL cv) {gW : ∀ j, Representation ℂ G (X.W j)} (hU : GUnitL A X gW) (hG : GEquivL A X gW)
    (j : A.fam.base.J) (t : A.fam.base.Tup) :
    Hyp A.fam.base.v0.embedding (X.jL j t) (A.fam.L j t).r (fun g => X.opLC j t (Sum.inr g)) (gW j) (X.θ' j t) where
  sp := spL hK j t
  jr g x := X.jL_opL hK j t (Sum.inr g) x
  iso g x y := by
    rw [hJ j t, hJ j t, hcv, hcv, CSDForm.csumForm_apply, CSDForm.csumForm_apply, (hok.lifts j t).act.unitary]
  eq g x := hG j t g x
  u := hU j
end Formalism.IndefR.CxPass
