-- Prove2me | solution 1 for Mata2024.remark3_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T12:54:03.559813+00:00
-- url     : https://prove2.me/submissions/bdb3cb4e-2fd4-4e14-b0e0-c78ceb2c1e88

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_bf.hex_e7.Thm_Noba2021_Bridges_exitDiscountFromTimeOccupation
import Theorems.hex_85.hex_bf.Thm_Noba2021_Bridges_upperReflectedDiscountIntegrable

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (hreg : ResolventRegular M) (hbv : ¬ BV M) (θ b : ℝ) (hθ : 0 < θ) (hb : 0 < b) :
  let h := fun x => ∫ ω, disc θ (strictBelow (upper M b x) 0 ω) ∂P;
    (∀ x, Hres M θ b (fun _ => 1) x = (1-h x)/θ) ∧
    ∃ d : ℝ → ℝ, DensityOn h d (Ioc 0 b) ∧
      ∀ᵐ x ∂volume.restrict (Ioc 0 b), ContinuousWithinAt d (Ioc 0 b) x := by
  dsimp only
  let h (x : ℝ) := ∫ ω, disc θ (strictBelow (upper M b x) 0 ω) ∂P
  have hH (x : ℝ) : Hres M θ b (fun _ => 1) x = (1-h x)/θ := by
    let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
    let T (ω : Ω) := strictBelow (upper M b x) 0 ω
    have hzero (ω : Ω) : upper M b x 0 ω = b-max (b-x) 0 := by
      simp [upper,Kyprianou.Ch03.reflectedSup,LevyExtrema.SBA.runSup,
        congrFun M.levy.start_zero ω]
    have hD : Integrable (fun ω => disc θ (T ω)) P := by
      by_cases hx : b-max (b-x) 0 < 0
      · have ht (ω : Ω) : T ω = 0 := by
          apply le_antisymm ?_ bot_le
          apply sInf_le
          exact ⟨0,by rw [hzero]; exact hx,rfl⟩
        have hn : (fun ω => disc θ (T ω)) = fun _ => 1 := by
          funext ω
          simp [ht ω,disc]
        rw [hn]
        exact integrable_const 1
      · have ht (ω : Ω) : T ω = Noba2021.firstBelow (Noba2021.upper N b x) 0 ω := by
          unfold T strictBelow Noba2021.firstBelow
          congr 1
          ext z
          constructor
          · rintro ⟨s,hs,rfl⟩
            have hs0 : 0 < s := by
              by_contra hn
              have hh : s = 0 := le_antisymm (le_of_not_gt hn) bot_le
              rw [hh,hzero] at hs
              exact hx hs
            exact ⟨s,hs0,hs,rfl⟩
          · rintro ⟨s,_,hs,rfl⟩
            exact ⟨s,hs,rfl⟩
        simp_rw [ht]
        exact Noba2021.Bridges.upperReflectedDiscountIntegrable N θ b 0 x hθ
    have hinner (ω : Ω) :
        (∫ t in Ici (0 : ℝ), if (t.toNNReal : WithTop ℝ≥0) < T ω
          then Real.exp (-θ*t) else 0 ∂volume) = (1-disc θ (T ω))/θ := by
      have ha : MeasurableSet {t : ℝ | 0 ≤ t ∧ (t.toNNReal : WithTop ℝ≥0) < T ω} := by
        cases h : T ω with
        | top =>
          simp only [WithTop.coe_lt_top,and_true]
          exact measurableSet_Ici (a := (0:ℝ))
        | coe s =>
          have he : {t : ℝ | 0 ≤ t ∧ (t.toNNReal : WithTop ℝ≥0) < (s:WithTop ℝ≥0)} =
              Ico 0 (s:ℝ) := by
            ext t
            simp only [mem_setOf_eq,mem_Ico,WithTop.coe_lt_coe]
            by_cases ht : 0 ≤ t
            · simp [ht,← NNReal.coe_lt_coe,Real.coe_toNNReal t ht]
            · simp [ht]
          rw [he]
          exact measurableSet_Ico
      have hI : (∫ t in Ici (0 : ℝ), if (t.toNNReal : WithTop ℝ≥0) < T ω
            then Real.exp (-θ*t) else 0 ∂volume) =
          ∫ t in {t : ℝ | 0 ≤ t ∧ (t.toNNReal : WithTop ℝ≥0) < T ω},
            Real.exp (-θ*t) ∂volume := by
        rw [← integral_indicator measurableSet_Ici,← integral_indicator ha]
        congr 1
        funext t
        by_cases ht : 0 ≤ t
        · have hm : t ∈ Ici (0:ℝ) := ht
          rw [Set.indicator_of_mem hm]
          by_cases hc : (t.toNNReal : WithTop ℝ≥0) < T ω
          · have hh : t ∈ {s : ℝ | 0 ≤ s ∧ (s.toNNReal : WithTop ℝ≥0) < T ω} :=
              ⟨ht,hc⟩
            rw [Set.indicator_of_mem hh,if_pos hc]
          · have hh : t ∉ {s : ℝ | 0 ≤ s ∧ (s.toNNReal : WithTop ℝ≥0) < T ω} :=
              fun H => hc H.2
            rw [Set.indicator_of_notMem hh,if_neg hc]
        · have hm : t ∉ Ici (0:ℝ) := ht
          have hm' : t ∉ {s : ℝ | 0 ≤ s ∧ (s.toNNReal : WithTop ℝ≥0) < T ω} := fun H => ht H.1
          rw [Set.indicator_of_notMem hm,Set.indicator_of_notMem hm']
      rw [hI,eq_div_iff hθ.ne']
      have H := Noba2021.Bridges.exitDiscountFromTimeOccupation θ hθ (T ω)
      change disc θ (T ω) = _ at H
      linarith
    unfold Hres occupation
    simp only [mul_one]
    rw [integral_congr_ae (ae_of_all _ hinner)]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const,integral_sub (integrable_const 1) hD,integral_const,probReal_univ,one_smul]
  refine ⟨hH,?_⟩
  have hlocal : LocBound (fun _ : ℝ => (1:ℝ)) univ := by
    intro x _
    exact ⟨1,1,zero_lt_one,fun y _ => by norm_num⟩
  obtain ⟨d,hd,hac⟩ := hreg hbv (fun _ => 1) measurable_const hlocal θ hθ b hb
  have he (x : ℝ) : h x = 1-θ * Hres M θ b (fun _ => 1) x := by
    have H := (eq_div_iff hθ.ne').mp (hH x)
    linarith
  refine ⟨fun x => -θ*d x,⟨measurable_const.mul hd.1,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨e,C,he,hB⟩ := hd.2.1 x hx
    refine ⟨e,|-θ| * C,he,fun y hy => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB y hy) (abs_nonneg _)
  · intro x hx y hy hxy
    obtain ⟨hi,hi'⟩ := hd.2.2 x hx y hy hxy
    refine ⟨hi.const_mul _,?_⟩
    change h y - h x = _
    rw [he x,he y,intervalIntegral.integral_const_mul,← hi']
    ring
  · filter_upwards [hac] with x hx
    exact continuousWithinAt_const.mul hx
