-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.hypotheses_of_self_labelling_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:31:38.876886+00:00
-- url     : https://prove2.me/submissions/2d1803db-003f-4e7f-a511-bbdef377baf4

import Definitions.hex_92.hex_7f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCharS
import Definitions.hex_cb.hex_7d.Def_Formalism_LocalToGlobal_CharacterGerms_SelfConjugateRowData
import Definitions.hex_af.hex_4b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelfU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds Formalism.L2.Pj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]
variable {Xo c}
variable {C : Type} [Field C] [CharZero C] {V : VF C}
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} {Orb : Type} {d : ℕ} [NeZero d]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hCart : CartSelfSt) (hAx : AxesSelfSt) (hG0 : GermZeroSelfConjugate) (hC : CEqSelfSt) (hR1 : IndependenceBoundSelfConjugate)
    (hR2 : RankMaximalSelfCharts Xo c) (hCH : CharacterHypothesisSelfUnramified Xo c) (hstar : ∀ a : 𝓞 E, star a = H.bar a)
    {C3 : IntChart T io y} {ι : T.Fr →+* C} (hι : EmbOK T V ι)
    (hd : ¬ ((V.l : ℤ) ∣ Algebra.discr ℤ (Module.Free.chooseBasis ℤ (𝓞 E)))) {k : ℕ}
    {Y : FBChart C V (𝓞 E) (chD C3.ch)} (hY : IsBC C3 ι k Y) {lab : LabS E C Orb d}
    (ha : LabSArith V io ι lab) (hg : LabSGeo C3 ι Y lab) (hr : lab.RankOK Dw) (o : Orb) :
    (Y.rawSelf (selfOfLab ha hg o)).Hyps V where
  charZero := inferInstance
  algClosed := Y.algClosed
  l_odd := Y.l_odd
  k_unit := Y.k_unit
  cartH := hCart C V (𝓞 E) _ Y d _ (selfOfLab ha hg o)
  rank := rankHyp_ofLabS ha hg hr o
  axes := hAx C V (𝓞 E) _ Y d _ (selfOfLab ha hg o)
  G0 := hG0 C V (𝓞 E) _ Y d _ (selfOfLab ha hg o) _
  CEq := hC C V (𝓞 E) _ Y d _ (selfOfLab ha hg o) (rankHyp_ofLabS ha hg hr o) _
  R1 := hR1 C V (𝓞 E) _ Y d _ (selfOfLab ha hg o) (rankHyp_ofLabS ha hg hr o) _
    (hR2 hstar T io y C3 C V ι hι k Y hY Orb d lab ha hg hr o _)
  R2 := hR2 hstar T io y C3 C V ι hι k Y hY Orb d lab ha hg hr o _
  CH := hCH hstar T io y C3 C V ι hι hd k Y hY Orb d lab ha hg hr o _
end Formalism.L2.FormalSeriesBounds
