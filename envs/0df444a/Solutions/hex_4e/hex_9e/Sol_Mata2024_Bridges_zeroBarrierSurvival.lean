-- Prove2me | solution 1 for Mata2024.Bridges.zeroBarrierSurvival
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:16:29.457187+00:00
-- url     : https://prove2.me/submissions/28471b18-0109-4973-b30c-e8b531a027dc

import Theorems.hex_a0.hex_74.Thm_Mata2024_Bridges_noDownwardJumpWindowProbability
import Theorems.hex_8d.hex_09.Thm_Mata2024_Bridges_bvZeroDrawdownWindowIff
import Theorems.hex_43.hex_76.Thm_Mata2024_Bridges_bVActualEffectiveDriftWithoutNonmonotone
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (hBV : BV M) (hd : 0 ≤ adjustedDrift M) (hFin : M.ν (Iio (0:ℝ)) < ⊤)
    (t : ℝ≥0) :
    P {ω | (t:WithTop ℝ≥0) < strictBelow (upper M 0 0) 0 ω} =
      ENNReal.ofReal (Real.exp (-((t:ℝ)*(M.ν (Iio (0:ℝ))).toReal))) := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have hBigL := Noba2021.Bridges.unitMomentImpliesLargeJumpMoment P F N hM.1
  have hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} N.ν := by
    refine ⟨continuous_abs.measurable.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_def]
    simpa [Real.enorm_eq_ofReal_abs,abs_abs] using hBigL
  have hBVPath := Mata2024.Bridges.bVActualEffectiveDriftWithoutNonmonotone N hBV hBig
  let D (t : ℝ≥0) : Set Ω := {ω | ∀ s ∈ Ioc (0:ℝ≥0) t, leftLim (fun u => M.X u ω) s ≤ M.X s ω}
  let S (t : ℝ≥0) : Set Ω := {ω | (t:WithTop ℝ≥0) < strictBelow (upper M 0 0) 0 ω}
  let rate := (M.ν (Iio (0:ℝ))).toReal
  let p (u : ℝ) := ENNReal.ofReal (Real.exp (-(u*rate)))
  have he (u : ℝ≥0) : P (D u) = p u := Mata2024.Bridges.noDownwardJumpWindowProbability M hFin u
  have heV : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ω ∈ D T ↔ ∀ s≤T, upper M 0 0 s ω = 0 := by
    filter_upwards [hBVPath,M.levy.cadlag_ae] with ω ho hc
    intro T
    have H := Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω) hc (congrFun M.levy.start_zero ω)
    have h := Mata2024.Bridges.bvZeroDrawdownWindowIff (fun t => M.X t ω) hc
      (congrFun M.levy.start_zero ω) (adjustedDrift M) hd T ho.1 ho.2
    have E (s : ℝ≥0) : upper M 0 0 s ω = M.X s ω-LevyExtrema.SBA.runSup (fun t => M.X t ω) s := by
      simp only [upper,sub_self,zero_sub,Kyprianou.Ch03.reflectedSup,max_eq_right ((H.2.1 s).2),neg_sub]
    change (∀ s ∈ Ioc (0:ℝ≥0) T, leftLim (fun u => M.X u ω) s ≤ M.X s ω) ↔ _
    rw [h]
    simp only [E,sub_eq_zero]
    exact ⟨fun h s hs => (h s hs).symm,fun h s hs => (h s hs).symm⟩
  have hUpper : P (S t) ≤ p t := by
    rw [← he]
    apply measure_mono_ae
    filter_upwards [heV,M.levy.cadlag_ae] with ω ho hc hS
    apply (ho t).mpr
    intro s hs
    have H := Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω) hc (congrFun M.levy.start_zero ω)
    have Hle : upper M 0 0 s ω ≤ 0 := by
      simp only [upper,sub_self,zero_sub,Kyprianou.Ch03.reflectedSup,max_eq_right ((H.2.1 s).2)]
      linarith [(H.2.1 s).1]
    by_contra hn
    have hl := lt_of_le_of_ne Hle hn
    have ez : strictBelow (upper M 0 0) 0 ω ≤ (s:WithTop ℝ≥0) :=
      sInf_le ⟨s,hl,rfl⟩
    exact (not_lt_of_ge (ez.trans (WithTop.coe_le_coe.mpr hs))) hS
  have hLower (ε : ℝ≥0) (hε : 0<ε) : p (t+ε:ℝ≥0) ≤ P (S t) := by
    rw [← he (t+ε)]
    apply measure_mono_ae
    filter_upwards [heV] with ω ho hw
    have hl : ((t+ε:ℝ≥0):WithTop ℝ≥0) ≤ strictBelow (upper M 0 0) 0 ω := by
      unfold strictBelow
      apply le_sInf
      rintro s ⟨v,hv,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_ge (fun h => hv.ne ((ho (t+ε)).mp hw v h)))
    exact (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right t hε)).trans_le hl
  have Hp (u : ℝ≥0) : Continuous (fun ε : ℝ≥0 => p ((u+ε:ℝ≥0):ℝ)) := by
    dsimp [p]
    apply ENNReal.continuous_ofReal.comp
    fun_prop
  let ε (n : ℕ) : ℝ≥0 := 1/((n:ℝ≥0)+1)
  have Hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H := ((Hp t).tendsto 0).comp Hε
  have he' : Tendsto (fun n => p ((t+ε n:ℝ≥0):ℝ)) atTop (𝓝 (p t)) := by
    simpa only [Function.comp_def,add_zero] using H
  exact le_antisymm hUpper (le_of_tendsto_of_tendsto he' tendsto_const_nhds
    (Eventually.of_forall (fun n => hLower (ε n) (by dsimp [ε]; positivity))))
