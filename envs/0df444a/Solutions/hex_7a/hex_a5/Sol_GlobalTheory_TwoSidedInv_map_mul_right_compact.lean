-- Prove2me | solution 1 for GlobalTheory.TwoSidedInv.map_mul_right_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:50:35.497243+00:00
-- url     : https://prove2.me/submissions/3e40e122-c8ab-49fe-b007-9d9512036200

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_c4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbit
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientMeasure
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk



set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.TwoSidedInv
namespace GlobalTheory.TwoSidedInv
theorem _root_.solution {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group K]
    [TopologicalSpace K] [CompactSpace K] (κ : K →* G) (hκ : Continuous κ) (μ : Measure G) [μ.IsHaarMeasure] (k : K) :
    μ.map (fun x => x * κ k) = μ := by
  obtain ⟨C, hC, h1⟩ := exists_compact_mem_nhds (1 : G)
  set A : Set G := (fun p : G × K => p.1 * κ p.2) '' (C ×ˢ Set.univ) with hAdef
  have hAc : IsCompact A := (hC.prod isCompact_univ).image (by fun_prop)
  have hCA : C ⊆ A := fun x hx => ⟨(x, 1), ⟨hx, Set.mem_univ _⟩, by simp⟩
  have hpos : μ A ≠ 0 := (lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds μ h1) (measure_mono hCA)).ne'
  have htop : μ A ≠ ⊤ := hAc.measure_lt_top.ne
  have hpre : (fun x => x * κ k) ⁻¹' A = A := by
    ext x
    simp only [hAdef, Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨c, k', hc, he⟩
      refine ⟨c, k' * k⁻¹, hc, ?_⟩
      rw [map_mul, map_inv, ← mul_assoc, he, mul_inv_cancel_right]
    · rintro ⟨c, k', hc, he⟩
      exact ⟨c, k' * k, hc, by rw [map_mul, ← mul_assoc, he]⟩
  have hme := congrArg (fun ρ : Measure G => ρ A) (Measure.map_right_mul_eq_modularCharacterFun_smul μ (κ k))
  rw [Measure.map_apply (measurable_mul_const _) hAc.measurableSet, hpre] at hme
  have hΔ : Measure.modularCharacterFun (κ k) = 1 := by
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hme
    have h2 : (Measure.modularCharacterFun (κ k) : ℝ≥0∞) * μ A = 1 * μ A := by
      rw [one_mul]; exact hme.symm
    exact_mod_cast (ENNReal.mul_left_inj hpos htop).1 h2
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul μ (κ k), hΔ, one_smul]
end GlobalTheory.TwoSidedInv
