-- Prove2me | solution 1 for GlobalTheory.ExpBallCompare.expBall_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:19:07.877328+00:00
-- url     : https://prove2.me/submissions/54d31f2a-e83d-4299-8ef0-babb1ceaa639

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_76.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGauge
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_ExpBallCompare_exists_l1_exp
import Theorems.hex_f1.hex_62.Thm_GlobalTheory_ExpBallCompare_exists_gauge_ball
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_35.hex_d6.Thm_GlobalTheory_ExpBallNhds_exp_ballU_mem_nhds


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
theorem _root_.solution : ∀ (P Q : ℕ) (t : ℝ), 1 < t → ∀ᶠ r in 𝓝[>] (0 : ℝ), expBall P Q (t⁻¹ * r) ⊆ {g : UpqT P Q | gauge g < r} ∧ {g : UpqT P Q | gauge g < r} ⊆ expBall P Q (t * r) := by
  intro P Q t ht
  have ht0 : 0 < t := by linarith
  obtain ⟨δ, hδ, h⟩ := exists_l1_exp (P := P) (Q := Q) ht
  obtain ⟨η, hη, h'⟩ := exists_gauge_ball (GlobalTheory.ExpBallNhds.exp_ballU_mem_nhds P Q δ hδ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hη)] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  have hrδ : r < δ := hr1.trans_le (min_le_left _ _)
  have hrη : r < η := hr1.trans_le (min_le_right _ _)
  constructor
  · rintro g ⟨X, hX, hg⟩
    have hX' : l1 (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) < t⁻¹ * r := hX
    have h1 : t⁻¹ * r ≤ r := mul_le_of_le_one_left hr0.le (inv_lt_one_of_one_lt₀ ht).le
    have h2 := (h X (by linarith)).1
    have h3 := (lt_inv_mul_iff₀ ht0).1 hX'
    show l1 (UpqT.mat g - 1) < r
    rw [hg]
    linarith
  · intro g hg
    have hg' : l1 (UpqT.mat g - 1) < r := hg
    obtain ⟨X, hX, hgX⟩ := h' g (lt_trans hg hrη)
    refine ⟨X, ?_, hgX⟩
    have h2 := (h X hX).2
    rw [hgX] at hg'
    exact h2.trans_lt (mul_lt_mul_of_pos_left hg' ht0)
end GlobalTheory.ExpBallCompare
