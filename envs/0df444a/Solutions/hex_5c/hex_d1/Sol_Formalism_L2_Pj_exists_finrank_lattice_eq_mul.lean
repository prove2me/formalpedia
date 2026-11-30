-- Prove2me | solution 1 for Formalism.L2.Pj.exists_finrank_lattice_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:53:42.701351+00:00
-- url     : https://prove2.me/submissions/6892a553-9020-475a-a5bc-b5c77ace4800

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
theorem _root_.solution (hN : N3Tower T) {r j : ℕ} (hR : RankTow T r j) {Z : MdlC} (y : Pt T Z) :
    ∃ ρ : ℕ, Module.finrank ℤ (YlatP hN y) = 2 * (Module.finrank ℚ E / 2) * ρ ∧
      (1 ≤ j → j + 1 ≤ r → ρ ≤ j ∧ ρ + j ≤ r) := by
  exact latticeAt_cases hN
    (fun L => ∃ ρ : ℕ, Module.finrank ℤ L.Y = 2 * (Module.finrank ℚ E / 2) * ρ ∧
      (1 ≤ j → j + 1 ≤ r → ρ ≤ j ∧ ρ + j ≤ r))
    (fun v C P A => hR.1 v C P A) (fun n w C P A => hR.2 n w C P A) y
end Formalism.L2.Pj
