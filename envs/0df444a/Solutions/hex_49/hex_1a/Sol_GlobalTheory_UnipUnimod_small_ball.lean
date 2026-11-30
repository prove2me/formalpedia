-- Prove2me | solution 1 for GlobalTheory.UnipUnimod.small_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:19:00.28572+00:00
-- url     : https://prove2.me/submissions/10e0d8f9-6f16-4c0a-be3c-63c40563627e

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Theorems.hex_6a.hex_83.Thm_GlobalTheory_UnipUnimod_Bd_mul
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_UnipUnimod_bd_iff
import Theorems.hex_a4.hex_1f.Thm_GlobalTheory_UnipUnimod_mem_closedBall_zero_iff_matrixEntriesBoundedBy
import Theorems.hex_11.hex_39.Thm_GlobalTheory_UnipUnimod_Bd_inv
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_UnipUnimod_cont_lmul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_SgInf_isUnit_det_of_mem_GG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.SnMass Metric
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.UnipUnimod
variable {k r : ℕ}
namespace GlobalTheory.UnipUnimod
theorem _root_.solution {S : Set (Mat k r)} (hS : IsClosedSub k r S) {μ : Measure (Mt k r)} (hμ : IsHaarOn S μ)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (h : ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 * R * (2 * δ) ≤ 1) (x : Mt k r) :
    μ (closedBall 0 R ∩ closedBall x δ) ≤ μ (closedBall (Matrix.of.symm (1 : Mat k r) : Mt k r) 1) := by
  by_cases hex : ∃ s ∈ closedBall (0 : Mt k r) R ∩ closedBall x δ, Matrix.of s ∈ S
  · obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hex
    have hi := hS.2.2.2.2 _ hs
    conv_rhs => rw [← hμ.2.2.2 _ hi]
    rw [Measure.map_apply (cont_lmul _).measurable measurableSet_closedBall]
    refine measure_mono fun t ht => ?_
    have h1 : t ∈ closedBall s (2 * δ) := by
      have := dist_triangle_right t s x
      have h2 := mem_closedBall.1 ht.2
      have h3 := mem_closedBall.1 hs2
      rw [mem_closedBall]; linarith
    have h2 := (((mem_closedBall_zero_iff_matrixEntriesBoundedBy hR).1 hs1).inv (hS.1 hs)).mul ((bd_iff (by linarith)).1 h1)
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ (isUnit_det_of_mem_GG (hS.1 hs))] at h2
    have h3 : Bd ((Matrix.of s : Mat k r)⁻¹ * Matrix.of t - 1) 1 :=
      fun i j => (h2 i j).trans (le_trans (le_of_eq (by ring)) h)
    rw [Set.mem_preimage, bd_iff zero_le_one]
    exact h3
  · refine le_trans (le_of_eq ?_) zero_le
    refine measure_mono_null (fun s hs => ?_) hμ.2.2.1
    exact fun h' => hex ⟨s, hs, h'⟩
end GlobalTheory.UnipUnimod
