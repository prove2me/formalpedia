-- Prove2me | solution 1 for Mata2024.zero_candidate_criterion
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:57:04.804425+00:00
-- url     : https://prove2.me/submissions/8833d1fd-155e-4fe3-ae0d-51c97eb9f363
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_49.hex_87.Thm_Mata2024_candidate_properties
import Theorems.hex_4e.hex_9e.Thm_Mata2024_Bridges_zeroBarrierSurvival
import Theorems.hex_a2.hex_ce.Thm_Mata2024_Bridges_exponentialSurvivalOccupation
import Theorems.hex_70.hex_72.Thm_Mata2024_Bridges_adaptedDrawdownOccupationData
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ→ℝ) (hw : Payoff w (q+r) r β)
    (hbv : BV M) (hd : 0 ≤ adjustedDrift M) (hf : M.ν (Iio 0) < ⊤) :
    let intensity := (M.ν (Iio 0)).toReal
    g M (q+r) r β w 0 = (β*intensity+r*rightSlope w 0)/(q+r+intensity) ∧
    (candidate M (q+r) r β w = 0 →
      intensity*(β-1)-(q+r)+r*rightSlope w 0 ≤ 0) := by
  dsimp only
  let α := q+r
  let rate := (M.ν (Iio (0:ℝ))).toReal
  let c := β*α-r*rightSlope w 0
  let f (z : ℝ) := β*α-r*rightSlope w z
  have hα : 0 < α := add_pos hq hr
  have hRate : 0 ≤ rate := ENNReal.toReal_nonneg
  have hθ : 0 < α+rate := add_pos_of_pos_of_nonneg hα hRate
  obtain ⟨D,_,_,_,hmD,_,hD⟩ := Mata2024.Bridges.adaptedDrawdownOccupationData M
  let τ (ω : Ω) : ℝ≥0∞ := Noba2021.firstAbove D 0 ω
  let T (ω : Ω) := strictBelow (upper M 0 0) 0 ω
  have hτ : ∀ᵐ ω ∂P, T ω = τ ω :=
    hD.mono (fun _ hw => (hw 0 le_rfl).2)
  have he (t : ℝ≥0) : P {ω | (t:ℝ≥0∞)<τ ω} = ENNReal.ofReal (Real.exp (-((t:ℝ)*rate))) := by
    calc
      _ = P {ω | (t:WithTop ℝ≥0)<T ω} := by
        apply measure_congr
        filter_upwards [hτ] with ω ho
        change ((t:ℝ≥0∞)<τ ω) = ((t:WithTop ℝ≥0)<T ω)
        simp only [ho] <;> rfl
      _ = _ := Mata2024.Bridges.zeroBarrierSurvival M hM hbv hd hf t
  have hOcc := Mata2024.Bridges.exponentialSurvivalOccupation P τ (hmD 0) α rate hα hRate he
  have hH : Hres M α 0 f 0 = c*(1/(α+rate)) := by
    rw [← hOcc]
    unfold Hres occupation
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hτ,M.levy.cadlag_ae] with ω ht hc
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    change (if (t.toNNReal:WithTop ℝ≥0)<T ω then Real.exp (-α*t)*f (upper M 0 0 t.toNNReal ω) else 0)
      = c*(if (t.toNNReal:ℝ≥0∞)<τ ω then Real.exp (-α*t) else 0)
    rw [← ht]
    by_cases h : (t.toNNReal:WithTop ℝ≥0)<T ω
    · have hp : upper M 0 0 t.toNNReal ω = 0 := by
        have H := Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω) hc (congrFun M.levy.start_zero ω)
        have hN : upper M 0 0 t.toNNReal ω ≤ 0 := by
          simp only [upper,sub_self,zero_sub,Kyprianou.Ch03.reflectedSup,max_eq_right ((H.2.1 _).2)]
          linarith [(H.2.1 t.toNNReal).1]
        by_contra hn
        exact h.not_ge (sInf_le ⟨t.toNNReal,lt_of_le_of_ne hN hn,rfl⟩)
      have h' : (t.toNNReal:ℝ≥0∞)<T ω := h
      rw [hp]
      simp only [if_pos h',f,c,mul_comm] <;> exact if_pos h
    · have h' : ¬ (t.toNNReal:ℝ≥0∞)<T ω := h
      simp only [if_neg h',mul_zero] <;> exact if_neg h
  have hg : g M α r β w 0 = (β*rate+r*rightSlope w 0)/(α+rate) := by
    unfold g
    change β-Hres M α 0 f 0 = _
    rw [hH]
    dsimp only [c]
    field_simp [hθ.ne']
    ring
  refine ⟨hg,?_⟩
  intro hz
  have H := Mata2024.candidate_properties P F M hM q r β hq hr hβ w hw
  have h := H.2.2.2.2.1 0 (by rw [hz])
  change g M α r β w 0 ≤ 1 at h
  rw [hg] at h
  have h' := (div_le_iff₀ hθ).mp h
  change rate*(β-1)-α+r*rightSlope w 0 ≤ 0
  linarith
