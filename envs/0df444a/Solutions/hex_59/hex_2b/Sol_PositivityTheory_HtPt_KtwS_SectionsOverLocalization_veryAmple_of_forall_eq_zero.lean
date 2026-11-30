-- Prove2me | solution 1 for PositivityTheory.HtPt.KtwS.SectionsOverLocalization.veryAmple_of_forall_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:54:21.779945+00:00
-- url     : https://prove2.me/submissions/c2156917-906e-4b53-93bc-8d4815a49e93

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.KtwS PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace PositivityTheory.HtPt.KtwS.SectionsOverLocalization
theorem _root_.solution (n : ℤ) {m : ℕ} (s : Fin m → Ω) (hx : ∀ i, x i = 0) :
    IndefiniteRowSideFullHecke.Kleiman2.VeryAmple S (graphVec x s) (graphDeg n) := by
  refine ⟨0, Fin.elim0, fun j => j.elim0, fun c hc => (hc (Sum.inl ()) (hx (c (Sum.inl ())))).elim, ?_⟩
  show IndefiniteRowSideFullHecke.Kleiman2.modelPts S (graphVec x s) =
    IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (Fin.elim0 : Fin 0 → Ω))
  ext z
  constructor
  · rintro ⟨c, hc, -⟩
    exact (hc (Sum.inl ()) (hx (c (Sum.inl ())))).elim
  · rintro ⟨c, -⟩
    exact (c ()).elim0
end PositivityTheory.HtPt.KtwS.SectionsOverLocalization
