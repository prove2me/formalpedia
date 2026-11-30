-- Prove2me | solution 1 for GlobalTheory.TrivialValuationTest.premise_fails_of_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:53.881468+00:00
-- url     : https://prove2.me/submissions/745969c9-3805-47ad-b5f4-13815198e44c

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrivialValuationTest
open Formalism.L2.Pj Formalism.L2.PjFree NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.TrivialValuationTest
theorem _root_.solution (hne : IntFrNe Xo c (algCls Xo c)) (ws : Fin 0 → Rul Xo c)
    (la : HeightOneSpectrum (𝓞 c.F)) : ¬ ∀ v ∈ valSet Xo c (algCls Xo c) la, ∃ i, v (ws i) ≠ ⊤ := by
  intro h
  obtain ⟨T, io, e, ho, y, hy⟩ := hne la
  obtain ⟨i, -⟩ := h _ ⟨PtV.mk la ho y hy () trivial, rfl⟩
  exact i.elim0
end GlobalTheory.TrivialValuationTest
