-- Prove2me | solution 1 for RefractedLevy2010.Bridges.shiftedScaleOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:49:53.311515+00:00
-- url     : https://prove2.me/submissions/386f8a9a-c4fe-46a5-85e6-2b7da0bcffd9

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_eb.hex_4c.Thm_Kyprianou_Ch08_StageB_laplaceScaleAbelianOriginV1
import Theorems.hex_fc.hex_81.Thm_AvramDividend_Classical_bv_exponent_gap_div_tendsto_zero
import Theorems.hex_f9.hex_bc.Thm_AvramDividend_Classical_unbounded_psi_discount_denominator_eventually_linear

open MeasureTheory Filter Set AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (V : ℝ → ℝ) (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V) :
    V 0 = 0 ↔ ¬ X.BoundedVariation := by
  let A : ℝ → ℝ := fun θ => X.ψ θ - δ*θ - q
  let F : ℝ → ℝ := fun θ => θ / A θ
  have hVm : Measurable V := by
    let V' : ℝ → ℝ := fun y => V (max 0 y)
    have hc : Continuous V' :=
      hV.2.2.1.comp_continuous (continuous_const.max continuous_id)
        (fun y => mem_Ici.mpr (le_max_left 0 y))
    have he : V = fun y => if 0 ≤ y then V' y else 0 := by
      funext y
      by_cases hy : 0 ≤ y
      · simp [hy,V']
      · simp [hy,hV.1 y (lt_of_not_ge hy)]
    rw [he]
    exact hc.measurable.ite measurableSet_Ici measurable_const
  obtain ⟨β,hβ,htail⟩ := RefractedLevy2010.Bridges.shiftedExponentCommonTail X δ q hδ hq
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hAb := Kyprianou.Ch08.StageB.laplaceScaleAbelianOriginV1 V hVm
    (hV.2.2.1 0 (mem_Ici.mpr le_rfl)) hV.2.1 hV.2.2.2.1 β hβ0
    (hV.2.2.2.2 β hβ0.le (htail β le_rfl).1).1
  have hF : Tendsto F atTop (𝓝 (V 0)) := by
    refine hAb.congr' (eventually_atTop.mpr ⟨β,fun θ hθ => ?_⟩)
    rw [(hV.2.2.2.2 θ (hβ0.le.trans hθ) (htail θ hθ).1).2]
    rfl
  by_cases hBV : X.BoundedVariation
  · have hd : 0 < X.drift - δ := sub_pos.mpr (hδ.2 hBV)
    have hB := bv_exponent_gap_div_tendsto_zero X hBV
    have hq0 : Tendsto (fun θ : ℝ => q/θ) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul q
    have hN : Tendsto (fun θ : ℝ => A θ / θ) atTop (𝓝 (X.drift-δ)) := by
      have hh : Tendsto (fun θ : ℝ => X.drift-δ - (X.drift*θ-X.ψ θ)/θ - q/θ)
          atTop (𝓝 (X.drift-δ)) := by simpa only [sub_zero] using (tendsto_const_nhds.sub hB).sub hq0
      refine hh.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun θ hθ => ?_)
      dsimp [A]
      field_simp [hθ.ne']
      <;> ring
    have hInv := hN.inv₀ hd.ne'
    have hf' : Tendsto F atTop (𝓝 ((X.drift-δ)⁻¹)) :=
      hInv.congr (fun θ => by simp only [F, inv_div])
    have hv := tendsto_nhds_unique hF hf'
    simp [hBV,hv,hd.ne']
  · have hlim : Tendsto F atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨b,hb,hlin⟩ := unbounded_psi_discount_denominator_eventually_linear X hBV
        q hq (δ+1/ε)
      refine eventually_atTop.mpr ⟨b,fun θ hθ => ?_⟩
      have ht : 0 < θ := zero_lt_one.trans_le (hb.trans hθ)
      have hl := hlin θ hθ
      have hA : θ/ε < A θ := by dsimp [A]; linarith [show (δ+1/ε)*θ = δ*θ + θ/ε by ring]
      have hA0 : 0 < A θ := (div_pos ht hε).trans hA
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos ht hA0)]
      have := (div_lt_iff₀ hε).mp hA
      exact (div_lt_iff₀ hA0).mpr (by simpa [mul_comm] using this)
    simp [hBV,tendsto_nhds_unique hF hlim]
