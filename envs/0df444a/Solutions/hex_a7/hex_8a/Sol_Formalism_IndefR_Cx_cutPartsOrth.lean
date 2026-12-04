-- Prove2me | solution 1 for Formalism.IndefR.Cx.cutPartsOrth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:03:03.23015+00:00
-- url     : https://prove2.me/submissions/11408e47-df8b-4959-9358-43701bfe4bdc

import Mathlib
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Definitions.hex_ac.hex_2c.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutPO
import Theorems.hex_4d.hex_0e.Thm_Formalism_IndefR_Cx_partsOrth_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting Formalism.IndefR.Cx.EigenprojectionMatrices
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable (A : FamIn K G Pl0 T m) (X : CxData A.fam.amb)
variable (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
  (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
  (Zsc : DefSub A.fam.amb → IndefScale A.fam.base)
namespace Formalism.IndefR.Cx
theorem _root_.solution : CutPartsOrth A X P0 ψ0 P1 ψ1 Dc Sp Zsc := by
  intro s hOk hH hst b
  cases b
  · exact fun v _ p q hpq x hx y hy => partsOrth_at A X hOk hH hst P0 ψ0 v p q hpq x hx y hy
  · exact fun v _ p q hpq x hx y hy => partsOrth_at A X hOk hH hst P1 ψ1 v p q hpq x hx y hy
end Formalism.IndefR.Cx
