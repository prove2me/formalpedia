-- Prove2me | solution 1 for Mata2024.Bridges.zeroBarrierCashFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:16:51.825886+00:00
-- url     : https://prove2.me/submissions/756d1ca1-02e7-4b3e-aa7f-24d15c8611a0

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_7f.hex_6e.Thm_Mata2024_Bridges_bvExpectedVariationFromUnitMoment
import Theorems.hex_b8.hex_52.Thm_Noba2021_Bridges_zeroBarrierCashTotalVariation
import Theorems.hex_6f.hex_84.Thm_Noba2021_Bridges_cashFiniteFromLinearExpectation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q : ℝ) (hq : 0 < q) (x : ℝ) (hBV : BV M) :
    Admissible M q x (barrier M 0 x) ∧ dividendNPV P q (barrier M 0 x) < ⊤ ∧
      injectionNPV P q (barrier M 0 x) < ⊤ := by
  let π := barrier M 0 x
  have hp := (Noba2021.reflection_exists P F M 0 x (Or.inr ⟨rfl,hBV⟩)).1
  obtain ⟨C,hC,hVE⟩ := Mata2024.Bridges.bvExpectedVariationFromUnitMoment M hM hBV
  have hV := Noba2021.Bridges.zeroBarrierCashTotalVariation M x hBV
  let K := C.toReal + |x|
  have hbound (A : ℝ≥0 → Ω → ℝ)
      (hpath : ∀ᵐ ω ∂P, ∀ t, A t ω ≤ π.L t ω + π.R t ω)
      (n : ℕ) :
      (∫⁻ ω, ENNReal.ofReal (A ((n:ℝ≥0)+1) ω) ∂P) ≤
        ENNReal.ofReal (K*((n:ℝ)+1)) := by
    let T : ℝ≥0 := (n:ℝ≥0)+1
    let V (ω : Ω) := eVariationOn (fun s => M.X s ω) (Icc 0 T)
    have hX (ω : Ω) : variationOnFromTo (fun s => M.X s ω) univ 0 T = (V ω).toReal := by
      rw [variationOnFromTo.eq_of_le _ _ (show (0:ℝ≥0) ≤ T from bot_le), univ_inter]
    change (∫⁻ ω, ENNReal.ofReal (A T ω) ∂P) ≤ _
    calc
      _ ≤ ∫⁻ ω, V ω + ENNReal.ofReal |x| ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hpath,hV] with ω ho hω
        have h := ho T
        change A T ω ≤ (barrier M 0 x).L T ω + (barrier M 0 x).R T ω at h
        rw [hω T,hX] at h
        refine (ENNReal.ofReal_le_ofReal h).trans ?_
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _)]
        exact add_le_add ENNReal.ofReal_toReal_le le_rfl
      _ ≤ (T : ℝ≥0∞)*C + ENNReal.ofReal |x| := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
        exact add_le_add (hVE T) le_rfl
      _ ≤ _ := by
        nth_rw 1 [← ENNReal.ofReal_toReal hC.ne]
        rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul T.coe_nonneg,
          ← ENNReal.ofReal_add (mul_nonneg T.coe_nonneg ENNReal.toReal_nonneg) (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        dsimp [K,T]
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg x)]
  have hL : dividendNPV P q π < ⊤ := by
    refine Noba2021.Bridges.cashFiniteFromLinearExpectation P π.L
      (fun t => (hp.1.1 t).mono (F.le t) le_rfl) ?_ q K hq ?_
    · filter_upwards [hp.1.2.2] with ω ho
      exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
    · apply hbound
      filter_upwards [hp.1.2.2] with ω ho
      intro t
      exact le_add_of_nonneg_right (ho.2.2.2.1.trans (ho.2.1 bot_le))
  have hR : injectionNPV P q π < ⊤ := by
    refine Noba2021.Bridges.cashFiniteFromLinearExpectation P π.R
      (fun t => (hp.1.2.1 t).mono (F.le t) le_rfl) ?_ q K hq ?_
    · filter_upwards [hp.1.2.2] with ω ho
      exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩
    · apply hbound
      filter_upwards [hp.1.2.2] with ω ho
      intro t
      exact le_add_of_nonneg_left (ho.2.2.1.trans (ho.1 bot_le))
  refine ⟨⟨hp.1,?_,hR⟩,hL,hR⟩
  filter_upwards [hp.2] with ω ho
  exact fun t => (ho.1 t).1
