-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_graph_inverse_6789f0eec251
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:33:45.665529+00:00
-- url     : https://prove2.me/submissions/2788fddd-07c6-4bec-acf1-4564a78d0076

import Mathlib
import Definitions.hex_2a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Theorems.hex_13.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_sum_eq_one_of_mul_eq_one_e0435ed17038
import Theorems.hex_e4.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGens_eq_a5403f41f6d5
import Theorems.hex_b3.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_a2be6766052d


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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) (hgen : IsGraphGen Q n s)
    {i : Fin (N + 1)} (hi : x i ≠ 0) :
    ∃ w : Fin m → Ω, (∀ a b, x i ^ (-n) * s a * w b ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i)) ∧
      ∑ b, x i ^ (-n) * s b * w b = 1 := by
  obtain ⟨Q', hQ'⟩ := Q.invertible (Kleiman.singleChart hi)
  rw [← span_graphGens_eq Q n s hgen hi] at hQ'
  obtain ⟨w, hw, hsum⟩ := exists_sum_eq_one_of_mul_eq_one _ Q' _ hQ'
  refine ⟨w, fun a b => ?_, hsum⟩
  rw [chartRingOver_oneBlock x (fun _ => i) hi]
  exact hw a b
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
