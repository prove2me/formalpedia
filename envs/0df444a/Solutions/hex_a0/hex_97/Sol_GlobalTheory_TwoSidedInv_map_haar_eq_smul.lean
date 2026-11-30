-- Prove2me | solution 1 for GlobalTheory.TwoSidedInv.map_haar_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:49:20.246798+00:00
-- url     : https://prove2.me/submissions/51f6cbbd-4b83-4edf-8a26-ff44ce8666a8

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_c4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbit
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientMeasure
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_a4.hex_67.Thm_GlobalTheory_WeilOrbit_weil_formula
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
theorem _root_.solution {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [MulAction H X] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (x0 : X) (hcont : Continuous (fun p : H × X => p.1 • p.2))
    (htr : ∀ y : X, ∃ h : H, h • x0 = y) (hS : IsCompact (MulAction.stabilizer H x0 : Set H))
    (μ : Measure H) [μ.IsHaarMeasure] (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
    (hinv : ∀ (h : H) (s : Set X), MeasurableSet s → ν ((fun y => h • y) ⁻¹' s) = ν s) (hne : ν ≠ 0) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ.map (fun h => h • x0) = c • ν := by
  have hc0 : Continuous (fun h : H => h • x0) := hcont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨μ', hμ', hf⟩ := GlobalTheory.WeilOrbit.weil_formula H X x0 hcont μ inferInstance ν
    (by simp [htr]) hinv (fun K hK => (hK.image hc0).measure_lt_top) hne
  choose s hs using htr
  haveI : CompactSpace (MulAction.stabilizer H x0) := isCompact_iff_compactSpace.mp hS
  refine ⟨μ' Set.univ, (Measure.measure_univ_pos.mpr (NeZero.ne μ')).ne', measure_ne_top μ' _, ?_⟩
  ext A hA
  rw [Measure.map_apply hc0.measurable hA, Measure.smul_apply, smul_eq_mul]
  have hm : MeasurableSet ((fun h : H => h • x0) ⁻¹' A) := hA.preimage hc0.measurable
  have key := hf (((fun h : H => h • x0) ⁻¹' A).indicator 1) (measurable_one.indicator hm) s
    (fun y _ => hs y)
  rw [lintegral_indicator_one hm] at key
  rw [key]
  have hin : ∀ y, ∀ h' : MulAction.stabilizer H x0,
      ((fun h : H => h • x0) ⁻¹' A).indicator (1 : H → ℝ≥0∞) (s y * (h' : H)) = A.indicator 1 y := by
    intro y h'
    have : (s y * (h' : H)) • x0 = y := by
      rw [mul_smul, MulAction.mem_stabilizer_iff.mp h'.2, hs y]
    have hiff : s y * (h' : H) ∈ (fun h : H => h • x0) ⁻¹' A ↔ y ∈ A := by
      show (s y * (h' : H)) • x0 ∈ A ↔ y ∈ A
      rw [this]
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem (hiff.2 hy), Set.indicator_of_mem hy]; rfl
    · rw [Set.indicator_of_notMem (fun h => hy (hiff.1 h)), Set.indicator_of_notMem hy]
  simp_rw [hin, lintegral_const]
  rw [lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA, mul_comm]
end GlobalTheory.TwoSidedInv
