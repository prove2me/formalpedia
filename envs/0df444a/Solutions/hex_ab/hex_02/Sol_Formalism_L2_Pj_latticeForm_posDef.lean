-- Prove2me | solution 1 for Formalism.L2.Pj.latticeForm_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:47:19.699906+00:00
-- url     : https://prove2.me/submissions/9b2cfb4b-2d82-4879-a100-cc23217ecbca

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
theorem _root_.solution (hN : N3Tower T) (hA : AddTow T) (hP : PosDefTow T) {Z : MdlC} (y : Pt T Z) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℤ (YlatP hN y)),
      ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ k, x i * x k * beP hN hA y (b i) (b k) := by
  exact latticeAt_cases hN
    (fun L => ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℤ L.Y),
      ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ k, x i * x k * L.beta (b i) (b k))
    (fun v C P A => hP.1 v C P A) (fun n w C P A => hP.2 n w C P A) y
end Formalism.L2.Pj
