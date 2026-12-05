-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_stable_upper_before_lower_probability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:26:22.796889+00:00
-- url     : https://prove2.me/submissions/787a601d-7e15-486c-bbcd-a61027766dda

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_0a.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result81_strict_exit_clocks_aemeasurable
import Theorems.hex_5b.hex_4e.Thm_Kyprianou_Ch08_StageB_source_stable_zero_scale_gamma

open MeasureTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (α x a : ℝ)
    (hα : 1 < α) (hx : 0 < x) (hxa : x ≤ a)
    (hStable : IsLaplaceExponent (SpectrallyNegativeModel.toData P D)
      (fun β : ℝ => β ^ α)) :
    (P {w | tauPlus (shifted D.X x) a w < tauMinus (shifted D.X x) 0 w}).toReal =
      (x / a) ^ (α - 1) := by
  have ha : 0 < a := hx.trans_le hxa
  obtain ⟨ψ, W, hψ, hW, _, _, _, hratio⟩ := source_result8_1_v2 Ω P D
  let ψs : ℝ → ℝ := fun β => β ^ α
  have heq (β : ℝ) (hb : 0 ≤ β) : ψ β = ψs β := by
    exact (hψ β 1 hb zero_lt_one).2.trans (hStable β 1 hb zero_lt_one).2.symm
  have hR : RightRootSet ψ 0 = RightRootSet ψs 0 := by
    ext β
    change (0 ≤ β ∧ ψ β = 0) ↔ (0 ≤ β ∧ ψs β = 0)
    exact ⟨fun h => ⟨h.1, (heq β h.1).symm.trans h.2⟩,
      fun h => ⟨h.1, (heq β h.1).trans h.2⟩⟩
  have hΦ : Phi ψ 0 = Phi ψs 0 := congrArg sSup hR
  have hw0 := hW 0 le_rfl
  have hw : IsQScale ψs 0 (W 0) := by
    refine ⟨?_, hw0.2.1, hw0.2.2.1, hw0.2.2.2.1, hw0.2.2.2.2.1, ?_⟩
    · simpa only [PhiIsLargestRoot, ← hR, ← hΦ] using hw0.1
    · intro β hb hφ
      simpa only [heq β hb] using hw0.2.2.2.2.2 β hb (hΦ.symm ▸ hφ)
  have hWx := source_stable_zero_scale_gamma α hα (W 0) hw x hx
  have hWa := source_stable_zero_scale_gamma α hα (W 0) hw a ha
  have hValue : upBeforeDownExpectation P D.X 0 x a = (x / a) ^ (α - 1) := by
    rw [(hratio 0 x a le_rfl ha hxa).2.1, hWx, hWa, Real.div_rpow hx.le ha.le]
    exact div_div_div_cancel_right₀ (Real.Gamma_pos_of_pos (zero_lt_one.trans hα)).ne' _ _
  have hMeas := source_result81_strict_exit_clocks_aemeasurable Ω P D x a
  let U := tauPlus (shifted D.X x) a
  let L := tauMinus (shifted D.X x) 0
  let E : Set Ω := {w | U w < L w}
  have hE : NullMeasurableSet E P := nullMeasurableSet_lt hMeas.1 hMeas.2
  have hI : (fun w => if U w < L w then discountedAt 0 (U w) else 0) =
      E.indicator (fun _ => (1 : ℝ)) := by
    funext w
    by_cases h : U w < L w
    · have ht : U w ≠ ⊤ := ne_of_lt (h.trans_le le_top)
      obtain ⟨t, ht'⟩ := WithTop.ne_top_iff_exists.mp ht
      have hw : w ∈ E := h
      rw [if_pos h, Set.indicator_of_mem hw, ht'.symm]
      simp [discountedAt]
    · simp [E, h]
  rw [← hValue, upBeforeDownExpectation]
  change (P E).toReal =
    ∫ w, (if U w < L w then discountedAt 0 (U w) else 0) ∂P
  rw [hI, integral_indicator₀ hE, integral_const]
  simp [measureReal_def]
