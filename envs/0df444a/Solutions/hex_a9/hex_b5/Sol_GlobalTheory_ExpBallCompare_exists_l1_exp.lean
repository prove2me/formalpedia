-- Prove2me | solution 1 for GlobalTheory.ExpBallCompare.exists_l1_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:04:55.586656+00:00
-- url     : https://prove2.me/submissions/9ea10bbd-5f82-450a-a56b-9bf71cbcb022

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_76.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGauge
import Theorems.hex_3f.hex_9f.Thm_GlobalTheory_ExpBallCompare_l1_add_le
import Theorems.hex_a8.hex_54.Thm_GlobalTheory_ExpBallCompare_l1_neg
import Theorems.hex_6b.hex_5b.Thm_GlobalTheory_ExpBallCompare_exists_l1_ball
import Theorems.hex_04.hex_d5.Thm_GlobalTheory_ExpBallCompare_eventually_l1_exp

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
open GlobalTheory GlobalTheory.ExpBallCompare
variable {P Q : ℕ}
namespace GlobalTheory.ExpBallCompare
theorem _root_.solution {t : ℝ} (ht : 1 < t) : ∃ δ > 0,
    ∀ Z : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ, l1 Z < δ →
      l1 (NormedSpace.exp Z - 1) ≤ t * l1 Z ∧ l1 Z ≤ t * l1 (NormedSpace.exp Z - 1) := by
  have ht0 : 0 < t := by linarith
  have hε : 0 < 1 - t⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ ht)
  obtain ⟨δ, hδ, h⟩ := exists_l1_ball
    ((eventually_l1_exp (P := P) (Q := Q) hε).and (eventually_l1_exp (sub_pos.2 ht)))
  refine ⟨δ, hδ, fun Z hZ => ?_⟩
  obtain ⟨h1, h2⟩ := h Z hZ
  constructor
  · have := l1_add_le (NormedSpace.exp Z - 1 - Z) Z
    rw [sub_add_cancel] at this
    linarith
  · have := l1_add_le (NormedSpace.exp Z - 1) (-(NormedSpace.exp Z - 1 - Z))
    rw [l1_neg, ← sub_eq_add_neg, sub_sub_cancel] at this
    have h3 : t⁻¹ * l1 Z ≤ l1 (NormedSpace.exp Z - 1) := by linarith
    exact (inv_mul_le_iff₀ ht0).1 h3
end GlobalTheory.ExpBallCompare
