-- Prove2me | solution 1 for GlobalTheory.T.quadricPointGauge_section_mul_block_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:04:51.728053+00:00
-- url     : https://prove2.me/submissions/ca2f4c6f-9fac-48d7-af6e-f10e37d1004f

import Mathlib
import Definitions.hex_67.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugeSectionMulBlockCompare
import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_06.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugeSectionMulBlockCompareStatement
import Theorems.hex_8c.hex_f1.Thm_GlobalTheory_SectionGaugeCompare_gauge_section_mul_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q P' Q' : ℕ) (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q)) (j : UpqT P' Q' → UpqT P Q), IsBlockEmb e j → ∀ t : ℝ, 1 < t → ∃ δ : ℝ, 0 < δ ∧ ∀ (y : Sp P Q) (a : UpqT P Q), ptGauge e y < δ → act a (baseVec e) = y → (∀ b, ‖UpqT.mat a (e none) (e (some b))‖ = ‖y (e (some b))‖) → (∀ i b, ‖(UpqT.mat a - 1) (e (some i)) (e (some b))‖ = ‖y (e (some i))‖ * ‖y (e (some b))‖ / ‖1 + y (e none)‖) → ∀ g : UpqT P' Q', ptGauge e y + gauge g ≤ t * gauge (a * j g) ∧ gauge (a * j g) ≤ t * (ptGauge e y + gauge g) := by
  first | exact @GlobalTheory.SectionGaugeCompare.gauge_section_mul_block | exact GlobalTheory.SectionGaugeCompare.gauge_section_mul_block | (intros; apply GlobalTheory.SectionGaugeCompare.gauge_section_mul_block <;> assumption)
end _root_.GlobalTheory.T
