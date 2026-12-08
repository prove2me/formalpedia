-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.boundedActualOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:39:38.815908+00:00
-- url     : https://prove2.me/submissions/aaa4cb68-efea-4670-a5cf-5ad487fe59aa

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_76.hex_a6.Thm_Kyprianou_Ch09_B1_sourceScaleOriginFromAsymptoticSlopeV1
import Theorems.hex_fc.hex_81.Thm_AvramDividend_Classical_bv_exponent_gap_div_tendsto_zero
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) : W 0 = 1/L.drift := by
  have hd : 0 < L.drift := lt_of_not_ge (fun h => hL.1 ⟨hBV,Or.inl h⟩)
  have hL0 := bv_exponent_gap_div_tendsto_zero L hBV
  have hLim : Tendsto (fun θ : ℝ => L.ψ θ/θ) atTop (𝓝 L.drift) := by
    have H := (tendsto_const_nhds : Tendsto (fun _ : ℝ => L.drift) atTop (𝓝 L.drift)).sub hL0
    rw [sub_zero] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with θ hθ
    have hne : θ ≠ 0 := (zero_lt_one.trans_le hθ).ne'
    field_simp [hne] <;> ring
  have hS : Kyprianou.Ch09.B1.IsScale L.ψ q W := by
    refine ⟨hW.1,hW.2.1,hW.2.2.1,?_⟩
    intro θ hθ hψ
    have H := hW.2.2.2.2 θ hθ (sub_pos.1 hψ)
    refine ⟨?_,?_⟩
    · apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      simpa only [neg_mul] using H.1
    · rw [integral_Ici_eq_integral_Ioi]
      simpa only [neg_mul] using H.2
  exact Kyprianou.Ch09.B1.sourceScaleOriginFromAsymptoticSlopeV1 L.ψ q L.drift W
    hd hS hW.2.2.2.1 hLim
