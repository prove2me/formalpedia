-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.shiftedKilledPathPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:18:25.886289+00:00
-- url     : https://prove2.me/submissions/9765ff80-f31a-4910-85e5-f4081b010a4b

import Theorems.hex_ed.hex_89.Thm_Renaud2019_Parisian_Bridges_shiftedNegativeOccupation
import Theorems.hex_c1.hex_2f.Thm_Renaud2019_Parisian_Bridges_deterministicUpperPassageRestart
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q a x : ℝ) (hx : x ≤ a) (w : Ω) (s : ℝ≥0)
    (G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞)
    (hG : ∀ (y : ℝ) (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
      let T : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : a < y+f t), (t : ℝ≥0∞)
      G (y,f) = if T = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-q*T.toReal-p*(volume
          {u : ℝ | 0 < u ∧ u ≤ T.toReal ∧ y+f u.toNNReal < 0}).toReal)))
    (hs : (s:ℝ≥0∞) < firstUp L x a w) :
    let T := firstUp L x a w
    let A (t : ℝ≥0) := (negativeOccupation (fun u (_ : Unit) => x+L.X u w) t ()).toReal
    G (x+L.X s w, fun u => L.X (s+u) w - L.X s w) =
      if T = ⊤ then 0 else ENNReal.ofReal (Real.exp (-q*(T.toReal-(s:ℝ))-p*(A T.toNNReal-A s))) := by
  classical
  dsimp only
  let f (u : ℝ≥0) := x+L.X u w
  let V (u : ℝ≥0) := L.X (s+u) w - L.X s w
  let Y := x+L.X s w
  let T := firstUp L x a w
  let R : ℝ≥0∞ := ⨅ (u : ℝ≥0) (_ : a < Y+V u), (u : ℝ≥0∞)
  have he (u : ℝ≥0) : Y+V u = f (s+u) := by dsimp [Y,V,f]; ring
  have hT : T = ⨅ (t : ℝ≥0) (_ : a < f t), (t : ℝ≥0∞) := by
    unfold T firstUp twoSidedExitUpTimeCorrected f
    simp only [if_pos hx,sub_lt_iff_lt_add',add_comm x]
  have hTR : T = (s:ℝ≥0∞)+R := by
    have H := Bridges.deterministicUpperPassageRestart (f := f) a s (hT ▸ hs)
    rw [hT]
    simpa only [R,he] using H
  have hRight (u : ℝ≥0) : ContinuousWithinAt V (Ici u) u := by
    have H : Tendsto (fun v : ℝ≥0 => s+v) (𝓝[Ici u] u) (𝓝[Ici (s+u)] (s+u)) := by
      have hU : ∀ᶠ v in 𝓝[Ici u] u, v ∈ Ici u := self_mem_nhdsWithin
      exact tendsto_nhdsWithin_iff.2 ⟨continuousWithinAt_const.add continuousWithinAt_id,
        hU.mono (fun v (hv : u ≤ v) => add_le_add_right hv s)⟩
    exact ((L.rightCont w (s+u)).tendsto.comp H).sub tendsto_const_nhds
  have hEq := hG Y V hRight
  change G (Y,V) = (if T = ⊤ then 0 else _)
  rw [hEq]
  change (if R = ⊤ then 0 else _) = _
  by_cases h : R = ⊤
  · have h' : T = ⊤ := by simp [hTR,h]
    simp [h,h']
  · have h' : T ≠ ⊤ := hTR ▸ ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,h⟩
    rw [if_neg h,if_neg h']
    have hRe : R.toReal = T.toReal-(s:ℝ) := by
      rw [hTR, ENNReal.toReal_add ENNReal.coe_ne_top h]
      simp
    have hN : T.toNNReal = s+R.toNNReal := by
      rw [hTR, ENNReal.toNNReal_add ENNReal.coe_ne_top h]
      rfl
    have hMf : Measurable f := measurable_const.add
      ((chat04_levy_joint_time_state_measurable L).comp (measurable_id.prodMk measurable_const))
    have hAO := Bridges.shiftedNegativeOccupation f hMf s R.toNNReal
    have hSet : {u : ℝ | 0 < u ∧ u ≤ R.toReal ∧ Y+V u.toNNReal < 0} =
        {u : ℝ | 0 < u ∧ u ≤ (R.toNNReal:ℝ) ∧ f (s+u.toNNReal) < 0} := by
      ext u
      simp only [mem_setOf_eq,ENNReal.coe_toNNReal_eq_toReal,he]
    change ENNReal.ofReal (Real.exp (-q*R.toReal-p*(volume
      {u : ℝ | 0 < u ∧ u ≤ R.toReal ∧ Y+V u.toNNReal < 0}).toReal)) =
      ENNReal.ofReal (Real.exp (-q*(T.toReal-(s:ℝ))-p*((negativeOccupation
        (fun u (_ : Unit) => f u) T.toNNReal ()).toReal-(negativeOccupation
        (fun u (_ : Unit) => f u) s ()).toReal)))
    rw [hSet,hN,hRe]
    congr 3
    exact congrArg (fun z : ℝ => p*z) hAO.symm
