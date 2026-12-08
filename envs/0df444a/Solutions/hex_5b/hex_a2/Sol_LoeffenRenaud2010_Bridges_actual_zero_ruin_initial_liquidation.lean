-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_zero_ruin_initial_liquidation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:57:18.426652+00:00
-- url     : https://prove2.me/submissions/de77849f-907d-4fb7-ad2b-cd665f2e5867

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (w : Ω) (hR : ruinTime X x D w=0) :
    rightLimit D 0 w=x ∧ LoeffenRenaud2010.terminalSurplus X x D w=0 := by
  let d := fun t => D t w
  have hd : Monotone d := hD.1.2.1 w
  have h0 : D 0 w=0 := hD.1.1 w
  have hX0 : X.X 0 w=0 := X.X_zero w
  have hL : rightLimit D 0 w=Function.rightLim d 0 := by
    rw [hd.rightLim_eq_sInf]
    change sInf (range (fun s : Ioi (0 : ℝ≥0) => d s)) = sInf (d '' Ioi 0)
    rw [Set.image_eq_range]
  have hU : rightLimit D 0 w ≤ x := by
    have H := hD.2 w 0 (Or.inl rfl)
    simpa [riskProcess,h0,hX0] using H
  have hGe : x ≤ rightLimit D 0 w := by
    by_contra! h
    have hp : 0 < x-rightLimit D 0 w := sub_pos.mpr h
    have hX := ((X.rightCont w 0).mono Ioi_subset_Ici_self).tendsto
    have hDi := hd.tendsto_rightLim 0
    rw [← hL] at hDi
    have hZ : Tendsto (fun t => riskProcess X x D t w) (𝓝[>] (0 : ℝ≥0)) (𝓝 (x-rightLimit D 0 w)) := by
      have H := ((tendsto_const_nhds (x := x)).add hX).sub hDi
      simpa only [riskProcess,hX0,add_zero,d] using H
    obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hZ (Ioi_mem_nhds hp))
    have hr : ruinTime X x D w < (b : ℝ≥0∞) := by
      rw [hR]
      exact ENNReal.coe_pos.mpr hb
    unfold ruinTime at hr
    obtain ⟨u,hu⟩ := iInf_lt_iff.mp hr
    obtain ⟨hneg,hub⟩ := iInf_lt_iff.mp hu
    have hu0 : 0 < u := by
      by_contra! H
      have hu0 : u=0 := le_antisymm H zero_le
      rw [hu0] at hneg
      exact (not_lt_of_ge hx) (by simpa [riskProcess,h0,hX0] using hneg)
    have hbu : u < b := ENNReal.coe_lt_coe.mp hub
    exact (not_lt_of_ge (mem_Ioi.mp (hsub ⟨hu0,hbu⟩)).le) hneg
  have h := le_antisymm hU hGe
  refine ⟨h,?_⟩
  simp [LoeffenRenaud2010.terminalSurplus,hR,h,hX0]
