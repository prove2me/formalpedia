-- Prove2me | solution 1 for Noba2018.Periodic.lemma3_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:29:05.608242+00:00
-- url     : https://prove2.me/submissions/8ac17db5-c886-4afb-bf46-92f79f69d128

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_87.hex_3e.Thm_Noba2018_Periodic_Bridges_halfline_killed_resolvent_transfer
import Theorems.hex_72.hex_15.Thm_Noba2018_Periodic_Bridges_first_arrival_killed_submeasure_weak
import Theorems.hex_72.hex_4c.Thm_Noba2018_Periodic_Bridges_periodic_profile_below_barrier_and_zero_barrier
import Theorems.hex_7b.hex_da.Thm_Noba2018_Periodic_Bridges_arrivalProfileBalance
import Theorems.hex_a5.hex_7f.Thm_Noba2018_Periodic_Bridges_arrivalMeasureBalance
import Theorems.hex_1b.hex_4a.Thm_Noba2018_Periodic_Bridges_actual_cash_expectation_recursion
import Theorems.hex_8a.hex_1b.Thm_Noba2018_Periodic_Bridges_actual_barrier_of_cash_and_profile
import Theorems.hex_7c.hex_74.Thm_Noba2018_Periodic_first_observation_hasLaw
import Theorems.hex_ba.hex_6f.Thm_Noba2018_Periodic_expDiscountMoment
import Theorems.hex_c1.hex_dd.Thm_Noba2018_Periodic_observation_measurability_of_clock
import Theorems.hex_0e.hex_a1.Thm_Noba2018_Periodic_strict_ruin_stopping_time_of_adapted
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    ∀ b ≥ 0, ∀ x ≥ 0,
      actualBarrier L q x b T = ENNReal.ofReal (profile L q r W V b x) ∧
      0 ≤ profile L q r W V b x ∧
      (x ≤ b → profile L q r W V b x = r*W x/(phi L (q+r)*g L q r W b)) ∧
      (b = 0 → profile L q r W V b x =
        r*(V x-r*W 0*Wbar V x)/(phi L (q+r)*(phi L (q+r)-r*W 0)) -
          r*Wdouble V x) := by
  letI : 𝓕.IsRightContinuous := hL.2.1
  letI : IsProbabilityMeasure P := L.isProbability
  intro b hb
  let θ := phi L (q+r)
  let A := r/(θ*g L q r W b)
  let ρ := ENNReal.ofReal (r/(q+r))
  let C := ENNReal.ofReal (A*W b)
  let K (x : ℝ) : Measure ℝ := ENNReal.ofReal r • (volume.restrict (Ici 0)).withDensity
    (fun y : ℝ => ENNReal.ofReal (Real.exp (-θ*y)*V x - V (x-y)))
  have ht := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL (q+r) (add_pos hq hr)
  have hθ : 0 < θ := ht.1
  have hψθ : L.ψ θ = q+r := ht.2.1.1.2
  obtain ⟨hConv,hTail,_,_,hG⟩ := Noba2018.Periodic.resolvent L hL q r hq hr W V hW hV
  have hg := hG b hb
  have hDom : q < L.ψ θ := by rw [hψθ]; linarith
  have hLap := hW.2.2.2.2 θ hθ.le hDom
  change IntegrableOn (fun y : ℝ => Real.exp (-(θ*y))*W y) (Ioi 0) ∧
        (∫ y in Ioi (0:ℝ), Real.exp (-(θ*y))*W y) = (L.ψ θ-q)⁻¹ at hLap
  simp only [← neg_mul,hψθ,add_sub_cancel_left] at hLap
  have hMono {p : ℝ} {F : ℝ → ℝ} (hf : IsScaleFunction L p F) : Monotone F := by
    intro x y hxy
    by_cases h : 0 ≤ x
    · exact hf.2.2.2.1 h (h.trans hxy) hxy
    · rw [hf.1 x (lt_of_not_ge h)]
      by_cases hy : 0 ≤ y
      · exact hf.2.1 y hy
      · rw [hf.1 y (lt_of_not_ge hy)]
  have hS (x : ℝ) := Noba2018.Periodic.Bridges.periodic_profile_below_barrier_and_zero_barrier
    L q r W V hV.1 hConv b x
  have hBelow x hx := (hS x).1 hx
  have hHalf (x : ℝ) (hx : 0 ≤ x) :=
    Noba2018.Periodic.Bridges.halfline_killed_resolvent_transfer L hL
      (q+r) (add_pos hq hr) V hV x hx
  have hE := first_observation_hasLaw L r T hT
  have hStop := (observation_measurability_of_clock L r T hT).2.1
  have hτ (x : ℝ) : IsStoppingTime 𝓕 (ruinTime L x (fun _ _ => 0)) :=
    strict_ruin_stopping_time_of_adapted 𝓕 (fun t w => x+L.X t w-0)
      (fun t => (measurable_const.add (L.adapted t)).sub measurable_const)
      (fun w t => (continuousWithinAt_const.add (L.rightCont w t)).sub continuousWithinAt_const)
  have he (x : ℝ) (hx : 0 ≤ x) (w : Ω) :
      tauMinus (shifted L.X x) 0 w = (ruinTime L x (fun _ _ => 0) w : WithTop ℝ≥0) := by
    change sInf {z : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧ (t : WithTop ℝ≥0) = z ∧
      x+L.X t w < 0} =
      ⨅ t : ℝ≥0, ⨅ (_ : x+L.X t w-0 < 0), (t : ℝ≥0∞)
    simp only [sub_zero]
    apply le_antisymm
    · apply le_iInf; intro t
      apply le_iInf; intro hl
      have ht' : 0 < t := by
        apply pos_iff_ne_zero.mpr
        rintro rfl
        exact (not_lt_of_ge hx) (by simpa [L.X_zero] using hl)
      exact sInf_le ⟨t,ht',rfl,hl⟩
    · apply le_sInf
      rintro t ⟨u,_,rfl,h⟩
      exact (iInf_le _ u).trans (iInf_le _ h)
  have hK (x : ℝ) (hx : 0 ≤ x) (B : Set ℝ) (hB : MeasurableSet B) : K x B =
      (∫⁻ w, if (T 0 w : ℝ≥0∞) ≤ ruinTime L x (fun _ _ => 0) w ∧
        x+L.X (T 0 w) w ∈ B then ENNReal.ofReal (Real.exp (-q*(T 0 w : ℝ))) else 0 ∂P) := by
    obtain ⟨U,hU,hDen,_⟩ := hHalf x hx
    have H := Noba2018.Periodic.Bridges.first_arrival_killed_submeasure_weak L q r x hr T hT hE U hU B hB
    have hKU : K x = ENNReal.ofReal r • U := by rw [hDen]
    rw [hKU,Measure.smul_apply,smul_eq_mul,← H]
    apply lintegral_congr
    intro w
    apply if_congr
    · constructor
      · intro H
        refine ⟨?_,H.2⟩
        have h' := H.1
        rw [he x hx w] at h'
        exact h'
      · intro H
        refine ⟨?_,H.2⟩
        rw [he x hx w]
        exact H.1
    · rfl
    · rfl
  have hMass (x : ℝ) (hx : 0 ≤ x) : K x univ ≤ ρ := by
    rw [hK x hx _ MeasurableSet.univ]
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (-q*(T 0 w : ℝ))) ∂P := by
        apply lintegral_mono
        intro w
        dsimp only
        split
        · exact le_rfl
        · exact bot_le
      _ = ρ := by
        have hM : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-q*t))) :=
          (measurable_const.mul measurable_id).exp.ennreal_ofReal
        have hmClock : Measurable (fun w : Ω => (T 0 w : ℝ)) :=
          measurable_subtype_coe.comp (hT.2.1 0)
        calc
          _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂P.map (fun w => (T 0 w : ℝ)) :=
            (lintegral_map hM hmClock).symm
          _ = _ := by rw [hE.map_eq]; exact expDiscountMoment q r hq hr
  have hSupp (x : ℝ) (_ : 0 ≤ x) : ∀ᵐ y ∂K x, 0 ≤ y := by
    apply (Measure.absolutelyContinuous_of_le_smul (show K x ≤ ENNReal.ofReal r •
      (volume.restrict (Ici 0)).withDensity (fun y : ℝ => ENNReal.ofReal (Real.exp (-θ*y)*V x - V (x-y))) from le_rfl)).ae_le
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ici)
  have hBell (x : ℝ) (hx : 0 ≤ x) : 0 ≤ profile L q r W V b x ∧
      ENNReal.ofReal (profile L q r W V b x) =
        ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) + ENNReal.ofReal (profile L q r W V b (min b y)) ∂K x := by
    obtain ⟨_,_,_,hn⟩ := hHalf x hx
    have hb' := Noba2018.Periodic.Bridges.arrivalProfileBalance L q r hr W V hV.1
      hW.2.2.1 hV.2.2.1 hConv b x hb hx hθ hg hLap.1 hLap.2 (hTail b)
    exact Noba2018.Periodic.Bridges.arrivalMeasureBalance L q r hr W V b x hb hθ hg
      (hMono hW) hW.2.1 (hMono hV).measurable (K x) hBelow rfl hn hb'
  have hCap x (hx : x ∈ Icc (0:ℝ) b) : ENNReal.ofReal (profile L q r W V b x) ≤ C := by
    rw [hBelow x hx.2]
    have hF : r*W x/(θ*g L q r W b) = A*W x := by dsimp [A]; ring
    rw [hF]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hMono hW hx.2) (by positivity))
  have hρ : ρ < 1 := by
    exact ENNReal.ofReal_lt_one.mpr ((div_lt_one (add_pos hq hr)).2 (by linarith))
  have hCash x (hx : 0 ≤ x) := Noba2018.Periodic.Bridges.actual_cash_expectation_recursion
    L q r x b T hT hStop (hτ x) (K x) (hK x hx)
  have hVal := Noba2018.Periodic.Bridges.actual_barrier_of_cash_and_profile
    L q r b hb W V T K ρ C hρ ENNReal.ofReal_ne_top hMass hSupp (fun x hx => (hBell x hx).2) hCap
    (fun z n => (hCash 0 le_rfl).1 n z) ⟨(hCash 0 le_rfl).2.1,fun x hx => (hCash x hx).2.2.1,
      fun n x hx => (hCash x hx).2.2.2 n⟩
  intro x hx
  exact ⟨hVal x hx,(hBell x hx).1,hS x⟩
