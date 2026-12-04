-- Prove2me | solution 1 for Formalism.IndefR.CxPass.definite_hypotheses_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:24:30.780506+00:00
-- url     : https://prove2.me/submissions/188fe717-11f9-4a02-bbfc-fc45d72e423e

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
import Theorems.hex_c6.hex_ca.Thm_Formalism_IndefR_CxPass_definite_embeddings_span
import Theorems.hex_7b.hex_b8.Thm_Formalism_IndefR_Cx_CSDForm_csumForm_apply
import Theorems.hex_1d.hex_32.Thm_Formalism_IndefR_Cx_CxData_jR_opR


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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)} {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}
open LevelOperators
namespace Formalism.IndefR.CxPass
theorem _root_.solution {s : ℕ} (hok : A3.fam3.Ok3 s) (hK : X.KFormR) (cv : CrdV A3.fam3.amb3)
    (hcv : ∀ t (x y : A3.fam3.amb3.FR t), cv.hR t x y = CSDForm.csumForm (A3.fam3.F.R t).S x y)
    (hJ : X.JIsoR cv) {gE : Representation ℂ G X.EE} (hU : GUnit3 X gE) (hG : GEquiv3 A3 X gE)
    (t : A3.fam3.base3.Tup) :
    Hyp A3.fam3.base3.v0.embedding (X.jR t) (A3.fam3.F.R t).r (fun g => X.opC t (Sum.inr g)) gE (X.Θ t) where
  sp := definite_embeddings_span hK t
  jr g x := X.jR_opR hK t (Sum.inr g) x
  iso g x y := by
    rw [hJ t, hJ t, hcv, hcv, CSDForm.csumForm_apply, CSDForm.csumForm_apply, (hok.ok2.what₂ t).act.unitary]
  eq g x := hG t g x
  u := hU
end Formalism.IndefR.CxPass
