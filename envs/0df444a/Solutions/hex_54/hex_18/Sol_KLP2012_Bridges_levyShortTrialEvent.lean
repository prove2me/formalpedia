-- Prove2me | solution 1 for KLP2012.Bridges.levyShortTrialEvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:51:14.685923+00:00
-- url     : https://prove2.me/submissions/b4614102-c74e-445c-a05c-a12a76ccddb2

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (c q η d : ℝ) (hc : 0 < c) (hη : 0 < η) (hd : 0 < d) :
    ∃ (t : ℝ≥0) (A : Set Ω), 0 < t ∧ MeasurableSet[𝓕 t] A ∧
      d*(t:ℝ) < η ∧ (∀ ω∈A,∀ s ≤ t,‖X.X s ω‖≤η) ∧
      1 < (P.real A)*Real.exp (-q*(t:ℝ))*(1+c) := by
  -- This variant uses only finite-time observations on a countable dense set,
  -- including the right endpoint. It therefore does not require a usual filtration.
  haveI := X.isProbability
  let T (n : ℕ) : ℝ≥0 := 1/(n+1:ℕ)
  let A (n : ℕ) : Set Ω := {ω | ‖X.X (T n) ω‖≤η} ∩
    ⋂ r : ℚ, {ω | (r:ℝ).toNNReal < T n → ‖X.X (r:ℝ).toNNReal ω‖≤η}
  have hT0 (n : ℕ) : 0 < T n := div_pos zero_lt_one (by exact_mod_cast Nat.zero_lt_succ n)
  have hTlim : Tendsto (fun n=>(T n:ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [T,NNReal.coe_div,NNReal.coe_one,NNReal.coe_natCast,NNReal.coe_add,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).div_atTop ht
  have hAm (n : ℕ) : MeasurableSet[𝓕 (T n)] (A n) := by
    have hP (s : ℝ≥0) (hs : s ≤ T n) : MeasurableSet[𝓕 (T n)] {ω | ‖X.X s ω‖≤η} := by
      have hXs : Measurable[𝓕 (T n)] (X.X s) := (X.adapted s).mono (𝓕.mono hs) le_rfl
      letI : MeasurableSpace Ω := 𝓕 (T n)
      exact measurableSet_le hXs.norm measurable_const
    apply (hP (T n) le_rfl).inter
    apply MeasurableSet.iInter
    intro r
    by_cases H : (r:ℝ).toNNReal < T n
    · simp only [H,true_implies]
      exact hP _ H.le
    · simp [H]
  have hPath (n : ℕ) (ω : Ω) (hA : ω∈A n) (s : ℝ≥0) (hs : s ≤ T n) : ‖X.X s ω‖≤η := by
    rcases lt_or_eq_of_le hs with H|H
    · by_contra! hbad
      have hE : {u : ℝ≥0 | η<‖X.X u ω‖} ∈ 𝓝[Ici s] s :=
        (X.rightCont ω s).norm (Ioi_mem_nhds hbad)
      obtain ⟨e,he,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hE
      let y : ℝ := min (T n : ℝ) ((s:ℝ)+e)
      have hy : (s:ℝ) < y := lt_min (NNReal.coe_lt_coe.mpr H) (lt_add_of_pos_right _ he)
      obtain ⟨r,hr,hR⟩ := exists_rat_btwn hy
      have hr0 : 0 ≤ (r:ℝ) := s.2.trans hr.le
      have hrt : (r:ℝ).toNNReal < T n := NNReal.coe_lt_coe.mp (by
        rw [Real.coe_toNNReal _ hr0]
        exact hR.trans_le (min_le_left _ _))
      have h1 := (mem_iInter.mp hA.2 r) hrt
      have h2 := hBall (show (r:ℝ).toNNReal∈Metric.ball s e∩Ici s from by
        constructor
        · rw [Metric.mem_ball,NNReal.dist_eq,Real.coe_toNNReal _ hr0,abs_of_pos (sub_pos.mpr hr)]
          linarith [hR.trans_le (min_le_right _ _)]
        · exact mem_Ici.mpr (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hr0]; exact hr.le)))
      exact (not_lt_of_ge h1) h2
    · rw [H]
      exact hA.1
  have hTanti : Antitone T := by
    intro i j hij
    exact div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast Nat.zero_lt_succ i)
      (by exact_mod_cast Nat.succ_le_succ hij)
  have hAM : Monotone A := by
    intro i j hij ω hω
    refine ⟨hPath i ω hω _ (hTanti hij),?_⟩
    exact mem_iInter.mpr (fun r hr=>hPath i ω hω _ (hr.le.trans (hTanti hij)))
  have hUn : (⋃ n,A n)=univ := by
    ext ω
    simp only [mem_iUnion,mem_univ,iff_true]
    have hR := X.rightCont ω 0
    rw [Ici_zero_eq_univ,continuousWithinAt_univ] at hR
    have hQ : Tendsto (fun t=>‖X.X t ω‖) (𝓝 0) (𝓝 (0:ℝ)) := by
      simpa only [X.X_zero,norm_zero] using hR.norm.tendsto
    obtain ⟨e,he,hBall⟩ := Metric.mem_nhds_iff.mp (hQ (Iio_mem_nhds hη))
    have hEv : ∀ᶠ n in atTop,(T n:ℝ) < e := hTlim (Iio_mem_nhds he)
    obtain ⟨n,hn⟩ := hEv.exists
    have B (s : ℝ≥0) (hs : s ≤ T n) : ‖X.X s ω‖≤η := by
      have H := hBall (show s∈Metric.ball (0:ℝ≥0) e from by
        simpa only [Metric.mem_ball,NNReal.dist_eq,NNReal.coe_zero,sub_zero,abs_of_nonneg (show (0:ℝ) ≤ (s:ℝ) from s.2)]
          using (NNReal.coe_le_coe.mpr hs).trans_lt hn)
      exact (mem_Iio.mp H).le
    exact ⟨n,B _ le_rfl,mem_iInter.mpr (fun _ h=>B _ h.le)⟩
  have hProb := tendsto_measure_iUnion_atTop (μ:=P) hAM
  rw [hUn,measure_univ] at hProb
  have hReal := (ENNReal.continuousAt_toReal (by simp : (1:ℝ≥0∞)≠⊤)).tendsto.comp hProb
  have hm : Tendsto (fun n=>P.real (A n)) atTop (𝓝 1) := by
    simpa only [Measure.real,ENNReal.toReal_one,Function.comp_def] using hReal
  have hExp := (Real.continuous_exp.tendsto (-q*0)).comp (hTlim.const_mul (-q))
  have hh : Tendsto (fun n=>P.real (A n)*Real.exp (-q*(T n:ℝ))*(1+c)) atTop (𝓝 (1+c)) := by
    simpa only [Function.comp_def,mul_zero,Real.exp_zero,one_mul] using (hm.mul hExp).mul_const (1+c)
  have hd' : Tendsto (fun n=>d*(T n:ℝ)) atTop (𝓝 0) := by simpa only [mul_zero] using hTlim.const_mul d
  have hw := (hd'.eventually (Iio_mem_nhds hη)).and (hh.eventually (Ioi_mem_nhds (by linarith : (1:ℝ)<1+c)))
  obtain ⟨n,hn,hw⟩ := hw.exists
  exact ⟨T n,A n,hT0 n,hAm n,hn,hPath n,hw⟩
