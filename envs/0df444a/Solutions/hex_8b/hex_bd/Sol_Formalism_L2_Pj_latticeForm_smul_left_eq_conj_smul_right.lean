-- Prove2me | solution 1 for Formalism.L2.Pj.latticeForm_smul_left_eq_conj_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:47:20.810163+00:00
-- url     : https://prove2.me/submissions/b9f029f4-5ba1-4d7d-8432-a0ecf0f3abf1

import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAddRight
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [instance] LatB.add LatB.free LatB.fin LatB.md
open PointsOfFlagModel
variable {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {p : ℕ}
variable {T : Tower p Xo c}
namespace Formalism.L2.Pj
theorem _root_.solution (hN : N3Tower T) (hA : AddTow T) {cj : E → E} (hB : BalTow T cj) {Z : MdlC} (y : Pt T Z)
    (x x' : 𝓞 E) (hx : (x' : E) = cj (x : E)) (a b : YlatP hN y) :
    beP hN hA y (x • a) b = beP hN hA y a (x' • b) := by
  exact latticeAt_cases hN
    (fun L => ∀ (x x' : 𝓞 E), (x' : E) = cj (x : E) → ∀ a b : L.Y, L.beta (x • a) b = L.beta a (x' • b))
    (fun v C P A => hB.1 v C P A) (fun n w C P A => hB.2 n w C P A) y x x' hx a b
end Formalism.L2.Pj
