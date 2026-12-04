-- Prove2me | solution 1 for Formalism.IndefR.CxPass.descent_of_types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:00:53.522155+00:00
-- url     : https://prove2.me/submissions/2b040a14-941c-451e-8599-fb4afd640dcb

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
import Theorems.hex_78.hex_29.Thm_Formalism_IndefR_CxPass_definite_hypotheses_of_unitary
import Theorems.hex_1a.hex_0e.Thm_Formalism_IndefR_CxPass_descent_at_level_of_ok3_hyp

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
  {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)} {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3} {s : ℕ}
open LevelOperators
namespace Formalism.IndefR.CxPass
theorem _root_.solution (hok : A3.fam3.Ok3 s) (hK : X.KFormR) (hJ : X.JIsoR (cvOf3 A3 P0 ψ0 P1 ψ1)) (hRZ : X.RatZ)
    {gE : Representation ℂ G X.EE} (hU : GUnit3 X gE) (hG : GEquiv3 A3 X gE)
    (hG2 : PrincipalLevelBijectivity A3 X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc))
    (hL0 : LevType3 A3 X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) gE false P0 ψ0)
    (hL1 : LevType3 A3 X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) gE true P1 ψ1) (b : Bool) :
    X.DnLev (cvOf3 A3 P0 ψ0 P1 ψ1) b := by
  have Hs := fun t => definite_hypotheses_of_unitary hok hK (cvOf3 A3 P0 ψ0 P1 ψ1) (fun _ _ _ => rfl) hJ hU hG t
  cases b
  · exact descent_at_level_of_ok3_hyp hok Hs hRZ hG2 P0 ψ0 (fun _ => rfl) hL0
  · exact descent_at_level_of_ok3_hyp hok Hs hRZ hG2 P1 ψ1 (fun _ => rfl) hL1
end Formalism.IndefR.CxPass
