-- Prove2me | solution 1 for PositivityTheory.HtPt.KtwS.SectionsOverLocalization.modelPts_eq_of_isVeryAmpleBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:37:26.103522+00:00
-- url     : https://prove2.me/submissions/215ae1dd-6274-49e2-9f1b-16146f9f2b39

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
import Theorems.hex_5c.hex_8e.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_exists_ampleBase_locIn_eq
import Theorems.hex_dd.hex_fe.Thm_PositivityTheory_HtPt_KtwS_SectionsOverLocalization_exists_chart_locIn_eq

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
theorem _root_.solution (Q : Kleiman.LineBundle S x) {r : ℕ} {h : Fin (r + 1) → Ω}
    (hva : Kleiman.IsVeryAmpleBy Q.toSubSystem h) :
    IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) = IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) := by
  ext z
  constructor
  · rintro ⟨c, hc, p, hp, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i, c = fun _ => i := ⟨c (), funext fun _ => rfl⟩
    obtain ⟨l, hl, q, hq, heq⟩ := exists_ampleBase_locIn_eq Q hva (hc ()) p hp
    exact ⟨fun _ => l, fun _ => hl, q, hq, heq.symm⟩
  · rintro ⟨c, hc, q, hq, rfl⟩
    obtain ⟨l, rfl⟩ : ∃ l, c = fun _ => l := ⟨c (), funext fun _ => rfl⟩
    obtain ⟨i, hi, p, hp, heq⟩ := exists_chart_locIn_eq Q hva (hc ()) q hq
    exact ⟨fun _ => i, fun _ => hi, p, hp, heq.symm⟩
end PositivityTheory.HtPt.KtwS.SectionsOverLocalization
