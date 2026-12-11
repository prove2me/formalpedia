-- Prove2me | solution 1 for Mata2024.Bridges.zeroRegimeBenchmarkMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:14.905901+00:00
-- url     : https://prove2.me/submissions/0114f172-519c-4423-831b-19852c2e53fa

import Theorems.hex_77.hex_3e.Thm_Mata2024_Bridges_canonicalMeasurablePathVariation
import Theorems.hex_7f.hex_6e.Thm_Mata2024_Bridges_bvExpectedVariationFromUnitMoment
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (hBV : BV M) :
    ∃ B : ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞, Measurable B ∧
      (∀ T X, IsCadlag X → X 0 = 0 → LocallyBoundedVariationOn X univ →
        ENNReal.ofReal ((variationOnFromTo X univ 0 T-X T)/2) ≤ B (T,X)) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ T : ℝ≥0, (∫⁻ ω, B (T,fun t => M.X t ω) ∂P) ≤ C*(1+(T : ℝ≥0∞)) := by
  have H (n : ℕ) := Mata2024.Bridges.canonicalMeasurablePathVariation (n : ℝ≥0)
  choose V hmV hV using H
  let k (t : ℝ≥0) := Nat.ceil (t : ℝ)
  let B (p : ℝ≥0×(ℝ≥0→ℝ)) := V (k p.1) p.2
  have hmW : Measurable (fun p : ℕ×(ℝ≥0→ℝ) => V p.1 p.2) :=
    measurable_from_prod_countable_right hmV
  have hk : Measurable k := Nat.measurable_ceil.comp measurable_coe_nnreal_real
  have hmB : Measurable B := hmW.comp ((hk.comp measurable_fst).prodMk measurable_snd)
  refine ⟨B,hmB,?_,?_⟩
  · intro T X hX h0 hVar
    have hT : T ≤ (k T : ℝ≥0) := by exact_mod_cast Nat.le_ceil (T : ℝ)
    let e := eVariationOn X (Icc 0 T)
    have hfin : e ≠ ⊤ := by
      simpa only [e,BoundedVariationOn,univ_inter] using hVar 0 T (mem_univ _) (mem_univ _)
    have hD := eVariationOn.edist_le X (x := 0) (y := T) (s := Icc 0 T)
      ⟨bot_le,bot_le⟩ ⟨bot_le,le_rfl⟩
    rw [h0,edist_dist,Real.dist_eq,zero_sub,abs_neg] at hD
    have hab := ENNReal.toReal_mono hfin hD
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hab
    have hR : (variationOnFromTo X univ 0 T-X T)/2 ≤ e.toReal := by
      rw [variationOnFromTo.eq_of_le _ _ (show (0:ℝ≥0) ≤ T from bot_le),univ_inter]
      change (e.toReal-X T)/2 ≤ e.toReal
      linarith [(neg_le_abs (X T)).trans hab]
    change ENNReal.ofReal _ ≤ V (k T) X
    rw [hV (k T) X (fun t => (hX t).1)]
    exact ((ENNReal.ofReal_le_ofReal hR).trans_eq (ENNReal.ofReal_toReal hfin)).trans
      (eVariationOn.mono _ (Icc_subset_Icc le_rfl hT))
  · obtain ⟨C,hC,hB⟩ := Mata2024.Bridges.bvExpectedVariationFromUnitMoment M hM hBV
    refine ⟨C,hC,fun T => ?_⟩
    have he : ∀ᵐ ω ∂P, B (T,fun t => M.X t ω) =
        eVariationOn (fun t => M.X t ω) (Icc 0 (k T : ℝ≥0)) :=
      M.levy.cadlag_ae.mono (fun ω hw => hV (k T) _ (fun t => (hw t).1))
    rw [lintegral_congr_ae he]
    refine (hB (k T : ℝ≥0)).trans ?_
    have hceil : (k T : ℝ) ≤ 1+(T : ℝ) := by
      simpa [add_comm] using (Nat.ceil_lt_add_one T.coe_nonneg).le
    have hceil' : (k T : ℝ≥0) ≤ 1+T := by exact_mod_cast hceil
    rw [mul_comm C]
    exact mul_le_mul' (by exact_mod_cast hceil') le_rfl
