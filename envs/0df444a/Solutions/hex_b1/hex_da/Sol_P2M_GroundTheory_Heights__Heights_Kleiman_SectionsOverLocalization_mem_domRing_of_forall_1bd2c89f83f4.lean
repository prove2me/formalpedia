-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_domRing_of_forall_1bd2c89f83f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:00:50.803786+00:00
-- url     : https://prove2.me/submissions/0319aab3-254a-4a37-961c-c40a4f875386

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Theorems.hex_c6.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_ampleChartSub_b9a047045cac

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
theorem _root_.solution {i : Fin (N + 1)} {a : Ω} (h : ∀ i', x' i' ≠ 0 → a ∈ pairRing S x' x i' i) :
    a ∈ Kleiman.domRing S x x' i := by
  rw [Kleiman.domRing, Kleiman.ampleRing]
  refine Set.mem_iInter.mpr fun I => ?_
  obtain ⟨i', hi'I⟩ := I.2.1
  have hi' : x' i' ≠ 0 := (Kleiman.mem_support x').mp (I.2.2 hi'I)
  exact pairRing_le_ampleChartSub hi' i I hi'I (h i' hi')
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
