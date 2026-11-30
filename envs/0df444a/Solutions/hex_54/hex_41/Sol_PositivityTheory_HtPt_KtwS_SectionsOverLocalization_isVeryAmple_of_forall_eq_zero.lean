-- Prove2me | solution 1 for PositivityTheory.HtPt.KtwS.SectionsOverLocalization.isVeryAmple_of_forall_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:42:27.539045+00:00
-- url     : https://prove2.me/submissions/3d5c4918-6d1d-438a-8ec9-9e26977a7f26

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
import Theorems.hex_7a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_closed_52aa7c2563e1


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
theorem _root_.solution (Q : Kleiman.LineBundle S x) (hx : ∀ i, x i = 0) :
    Kleiman.IsVeryAmple Q.toSubSystem := by
  have hno : ∀ I : Kleiman.Chart x, False := fun I => by
    obtain ⟨i, hi⟩ := I.2.1
    exact (Kleiman.mem_support x).mp (I.2.2 hi) (hx i)
  exact ⟨0, fun _ => 0,
    { mem_secs := fun _ => zero_mem _
      generates := fun I => (hno I).elim
      closed := fun _ h => (h rfl).elim
      affine := fun _ h => (h rfl).elim }⟩
end PositivityTheory.HtPt.KtwS.SectionsOverLocalization
