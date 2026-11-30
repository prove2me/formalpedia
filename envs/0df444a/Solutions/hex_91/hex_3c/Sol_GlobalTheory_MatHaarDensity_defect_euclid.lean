-- Prove2me | solution 1 for GlobalTheory.MatHaarDensity.defect_euclid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:04:05.636139+00:00
-- url     : https://prove2.me/submissions/6cefc9ce-e615-4dc1-8666-ca4aeb31a07d

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_b4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqExpLocalChart
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheoremStatement
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentity
import Theorems.hex_97.hex_64.Thm_GlobalTheory_MatHaarDensity_unrealify_sub
import Theorems.hex_a5.hex_5c.Thm_GlobalTheory_MatHaarDensity_exists_norm_compare
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_08.hex_5f.Thm_GlobalTheory_ExpBallSandwich_defect_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MatHaarDensity
open GlobalTheory.ExpBallSandwich
variable {m : ℕ}
namespace GlobalTheory.MatHaarDensity
theorem _root_.solution (m : ℕ) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) : ∃ ρ : ℝ, 0 < ρ ∧
    ∀ X Y Z : EuclideanSpace ℝ (Fin m × Fin m × Bool), ‖X‖ < ρ → ‖Y‖ < ρ → ‖Z‖ < ρ →
    NormedSpace.exp (unrealify Y) = NormedSpace.exp (unrealify X) * NormedSpace.exp (unrealify Z) →
    ‖Y - X - Z‖ ≤ η * ‖Y - X‖ + 3 * η * ‖Z‖ := by
  obtain ⟨K, hK, hN⟩ := exists_norm_compare m
  have hK0 : 0 < K := by linarith
  obtain ⟨ρ, hρ, h⟩ := defect_le (n := Fin m) (η / K ^ 2) (by positivity)
    (by rw [div_le_one (by positivity)]; nlinarith)
  have small : ∀ W : EuclideanSpace ℝ (Fin m × Fin m × Bool), ‖W‖ < ρ / K → sumAbs (unrealify W) < ρ := by
    intro W hW
    rw [lt_div_iff₀ hK0] at hW
    linarith [(hN W).2]
  refine ⟨ρ / K, by positivity, fun X Y Z hX hY hZ he => ?_⟩
  have h1 := h _ _ _ (small X hX) (small Y hY) (small Z hZ) he
  rw [← unrealify_sub, ← unrealify_sub] at h1
  calc ‖Y - X - Z‖ ≤ K * sumAbs (unrealify (Y - X - Z)) := (hN _).1
    _ ≤ K * (η / K ^ 2 * (K * ‖Y - X‖) + 3 * (η / K ^ 2) * (K * ‖Z‖)) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hK0.le
      gcongr
      · exact (hN _).2
      · exact (hN _).2
    _ = _ := by field_simp
end GlobalTheory.MatHaarDensity
