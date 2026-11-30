-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_span_eq_06c8242af28d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:37:32.672264+00:00
-- url     : https://prove2.me/submissions/49f029f1-bab3-4a1a-8f42-6d93a54438f3

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Theorems.hex_13.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_sum_eq_one_of_mul_eq_one_e0435ed17038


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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) {m : ℕ} (h : Fin m → Ω)
    {i : Fin (N + 1)} (hi : x i ≠ 0)
    (hgen : Submodule.span (Kleiman.chartRing S x (Kleiman.singleChart hi)) (Set.range h) =
      Q.sub (Kleiman.singleChart hi)) :
    ∃ w : Fin m → Ω, (∀ a b, h a * w b ∈ Kleiman.chartRing S x (Kleiman.singleChart hi)) ∧
      ∑ b, h b * w b = 1 := by
  obtain ⟨Q', hQ'⟩ := Q.invertible (Kleiman.singleChart hi)
  rw [← hgen] at hQ'
  exact exists_sum_eq_one_of_mul_eq_one _ Q' _ hQ'
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
