-- Prove2me | solution 1 for GlobalTheory.IwKInt.modular_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:13:29.392273+00:00
-- url     : https://prove2.me/submissions/8dff917a-6a22-4e9a-96be-37d0f57e0a1e

import Mathlib
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulRight
import Theorems.hex_d5.hex_e8.Thm_GlobalTheory_IwKInt_lintegral_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwKInt
open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
omit [T2Space G]
namespace GlobalTheory.IwKInt
theorem _root_.solution {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    {Q N : Subgroup G} (hQ : IsClosed (Q : Set G)) [LocallyCompactSpace Q] (m : M →* G) (hm : ∀ x, m x ∈ Q)
    (μN : Measure N) (μM : Measure M) [μM.IsMulRightInvariant] (d : M → ℝ≥0∞) (hd : ∀ x y, d (x * y) = d x * d y)
    (hdT : ∀ x, d x ≠ ⊤) (ν : Measure Q) [ν.IsHaarMeasure]
    (hν : ∀ φ : G → ℝ≥0∞, Measurable φ → ∫⁻ q, φ q.1 ∂ν = ∫⁻ x, ∫⁻ u, φ (u.1 * m x) * d x ∂μN ∂μM) (y : M) :
    (modularCharacterFun (⟨m y, hm y⟩ : Q) : ℝ≥0∞) * d y = 1 := by
  haveI : SecondCountableTopology Q := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : G)
  let φ : G → ℝ≥0∞ := (closure C).indicator 1
  have hφ : Measurable φ := measurable_one.indicator isClosed_closure.measurableSet
  have hI : ∫⁻ q, φ q.1 ∂ν = ν (Subtype.val ⁻¹' closure C) := by
    rw [← lintegral_indicator_one (measurable_subtype_coe isClosed_closure.measurableSet)]
    rfl
  have hT : ∫⁻ q, φ q.1 ∂ν ≠ ⊤ := by
    rw [hI]; exact (hQ.isClosedEmbedding_subtypeVal.isCompact_preimage hC.closure).measure_lt_top.ne
  have h0 : ∫⁻ q, φ q.1 ∂ν ≠ 0 := by
    rw [hI]
    exact (measure_pos_of_mem_nhds ν (x := 1) (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (mem_of_superset hC1 subset_closure))).ne'
  have h1 := lintegral_mul_right ν (ψ := fun q : Q => φ q.1) (hφ.comp measurable_subtype_coe) ⟨m y, hm y⟩
  have h2 := hν (fun x => φ (x * m y)) (hφ.comp (measurable_mul_const _))
  have h3 := hν φ hφ
  rw [← lintegral_mul_right_eq_self (fun x => ∫⁻ u, φ (u.1 * m x) * d x ∂μN) y] at h3
  simp only [map_mul, hd, ← mul_assoc, lintegral_mul_const' _ _ (hdT y)] at h3
  simp only [Subgroup.coe_mul] at h1
  rw [← h2, h1] at h3
  refine (ENNReal.mul_right_inj h0 hT).1 ?_
  rw [mul_one]
  conv_rhs => rw [h3]
  ring
end GlobalTheory.IwKInt
