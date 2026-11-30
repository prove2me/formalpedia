-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_joinRing_le_0ad79c30e8f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:40:26.63762+00:00
-- url     : https://prove2.me/submissions/5522b01a-2b95-48e9-a8dd-73ff27515b72

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (s : Fin m → Ω) (i' : Fin (N' + 1)) (i : Fin (N + 1)) (j : Fin m) (T : Subalgebra S Ω)
    (h1 : ∀ a, x' a / x' i' ∈ T) (h2 : ∀ a, x a / x i ∈ T) (h3 : ∀ b, s b / s j ∈ T) :
    joinRing S x' x s i' i j ≤ T := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨⟨⟨⟩ | ⟨⟩ | ⟨⟩, a⟩, rfl⟩
  · exact h1 a
  · exact h2 a
  · exact h3 a
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
