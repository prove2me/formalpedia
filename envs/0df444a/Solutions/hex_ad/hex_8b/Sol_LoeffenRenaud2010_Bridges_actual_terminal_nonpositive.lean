-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_terminal_nonpositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:24:54.15972+00:00
-- url     : https://prove2.me/submissions/0814d41d-f83c-470f-9edf-faac31e57fa1

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (w : Ω) (hR : ruinTime X x D w ≠ ⊤) :
    LoeffenRenaud2010.terminalSurplus X x D w ≤ 0 := by
  let τ := ruinTime X x D w
  let t := τ.toNNReal
  let d := fun u => D u w
  have htτ : (t : ℝ≥0∞)=τ := ENNReal.coe_toNNReal hR
  have hd : Monotone d := hD.2.1 w
  have hL : rightLimit D t w=Function.rightLim d t := by
    rw [hd.rightLim_eq_sInf]
    change sInf (range (fun v : Ioi t => d v)) = sInf (d '' Ioi t)
    rw [Set.image_eq_range]
  have hX := ((X.rightCont w t).mono Ioi_subset_Ici_self).tendsto
  have hDi := hd.tendsto_rightLim t
  rw [← hL] at hDi
  have hZ : Tendsto (fun u => riskProcess X x D u w) (𝓝[>] t) (𝓝 (x+X.X t w-rightLimit D t w)) := by
    exact ((tendsto_const_nhds (x := x)).add hX).sub hDi
  by_contra! h
  change 0 < x+X.X t w-rightLimit D t w at h
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hZ (Ioi_mem_nhds h))
  have hr : τ < (b : ℝ≥0∞) := by rw [← htτ]; exact ENNReal.coe_lt_coe.mpr hb
  unfold τ ruinTime at hr
  obtain ⟨u,hu⟩ := iInf_lt_iff.mp hr
  obtain ⟨hneg,hub⟩ := iInf_lt_iff.mp hu
  have htu : t ≤ u := by
    apply ENNReal.coe_le_coe.mp
    rw [htτ]
    exact (iInf_le _ u).trans (iInf_le _ hneg)
  rcases eq_or_lt_of_le htu with he|hl
  · subst u
    have H : D t w ≤ rightLimit D t w := hL.symm ▸ hd.le_rightLim le_rfl
    change x+X.X t w-D t w < 0 at hneg
    linarith
  · exact (not_lt_of_ge (mem_Ioi.mp (hsub ⟨hl,ENNReal.coe_lt_coe.mp hub⟩)).le) hneg
