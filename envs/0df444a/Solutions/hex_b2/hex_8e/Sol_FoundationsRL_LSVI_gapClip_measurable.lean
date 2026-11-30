-- Prove2me | solution 1 for FoundationsRL.LSVI.gapClip_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:05.618383+00:00
-- url     : https://prove2.me/submissions/4110d6d6-d195-493f-8c23-ce04cdc12fc7

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory Matrix
open FoundationsRL.LSVI

lemma GM_comp {Ω S β : Type*} [Countable S] [MeasurableSpace β] {m : MeasurableSpace Ω}
    (f : S → Ω → β) (g : Ω → S) (hg : ∀ y, MeasurableSet[m] {ω | g ω = y})
    (hf : ∀ y, Measurable[m] (f y)) : Measurable[m] (fun ω => f (g ω) ω) := by
  intro B hB
  have : (fun ω => f (g ω) ω) ⁻¹' B = ⋃ y, {ω | g ω = y} ∩ (f y) ⁻¹' B := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iUnion fun y => (hg y).inter (hf y hB)

lemma GM_meas_det {Ω : Type*} {m : MeasurableSpace Ω} {n : Type*} [Fintype n] [DecidableEq n]
    {M : Ω → Matrix n n ℝ} (hM : ∀ i j, Measurable[m] fun ω => M ω i j) :
    Measurable[m] fun ω => (M ω).det := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

lemma GM_meas_inv {Ω : Type*} {m : MeasurableSpace Ω} {n : Type*} [Fintype n] [DecidableEq n]
    {M : Ω → Matrix n n ℝ} (hM : ∀ i j, Measurable[m] fun ω => M ω i j) (i j : n) :
    Measurable[m] fun ω => (M ω)⁻¹ i j := by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (GM_meas_det hM).inv.mul (GM_meas_det fun k l => ?_)
  simp only [updateRow_apply]
  by_cases h : k = j
  · simp only [h, if_true]; exact measurable_const
  · simp only [h, if_false]; exact hM k l

lemma GM_meas_quad {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, Measurable[m] fun ω => M ω i j)
    {v : Ω → Fin d → ℝ} (hv : ∀ i, Measurable[m] fun ω => v ω i) :
    Measurable[m] fun ω => v ω ⬝ᵥ M ω *ᵥ v ω := by
  simp only [dotProduct, mulVec]
  refine Finset.measurable_sum _ fun i _ => (hv i).mul ?_
  exact Finset.measurable_sum _ fun j _ => (hM i j).mul (hv j)

lemma GM_tsum {Ω S : Type*} [Countable S] [m : MeasurableSpace Ω] (f : S → Ω → ℝ)
    (hf : ∀ s, Measurable (f s)) : Measurable (fun ω => ∑' s, f s ω) :=
  Measurable.tsum hf

lemma GM_timeIdx_le (H i t h : ℕ) (hi : 1 ≤ i) (hit : i < t) (hh : h ≤ H) :
    timeIdx H i h ≤ timeIdx H t 0 := by
  unfold timeIdx
  have h1 : (i - 1) * (H + 1) + (H + 1) = i * (H + 1) := by
    rw [← Nat.succ_mul]; congr 1; omega
  have h2 : i * (H + 1) ≤ (t - 1) * (H + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem solution {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R ρ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
    (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A)
    (hM : IsLowRank M H ϕ) (hrun : IsLSVIUCBRun M ϕ R ρ H T μ 𝓕 st rw θhat pol)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 T) (h : ℕ) (hh : h ∈ Finset.Icc 1 H) (x : S) :
    Measurable[𝓕 (timeIdx H t 0)] (fun ω => gapClip M ϕ R H (fun j k => st j k ω)
      (fun j k y => pol j k y ω) (fun j k => θhat j k ω) t h x) := by
  obtain ⟨μ', w, hfac⟩ := hM.factor
  have hht := Finset.mem_Icc.1 ht
  have hhh := Finset.mem_Icc.1 hh

  have hQdet : ∀ n : ℕ, ∀ k : ℕ, H + 1 - k ≤ n → 1 ≤ k → ∀ y : S,
      Measurable[𝓕 (timeIdx H t 0)] (fun ω => M.Qdet H (fun k y => pol t k y ω) k y (pol t k y ω)) := by
    intro n
    induction n with
    | zero =>
      intro k hk _ y
      have hkH : ¬ k ≤ H := by omega
      have e : (fun ω => M.Qdet H (fun k y => pol t k y ω) k y (pol t k y ω)) =
          fun _ => (0 : ℝ) := by
        funext ω; rw [EpisodicMDP.Qdet, if_neg hkH]
      rw [e]; exact measurable_const
    | succ n ih =>
      intro k hk hk1 y
      by_cases hkH : k ≤ H
      · have hkI : k ∈ Finset.Icc 1 H := Finset.mem_Icc.2 ⟨hk1, hkH⟩
        have e : (fun ω => M.Qdet H (fun k y => pol t k y ω) k y (pol t k y ω)) =
            fun ω => inner ℝ (ϕ y (pol t k y ω)) (w k) +
              ∑' s', (M.P k y (pol t k y ω) s').toReal *
                M.Qdet H (fun k y => pol t k y ω) (k + 1) s' (pol t (k + 1) s' ω) := by
          funext ω
          rw [EpisodicMDP.Qdet, if_pos hkH]
          simp only [EpisodicMDP.backup]
          rw [(hfac k hkI).2.1]
        rw [e]
        have hpm := hrun.pol_meas t ht k hkI y
        refine (Measurable.inner hpm.1 measurable_const).add ?_
        exact GM_tsum (m := 𝓕 (timeIdx H t 0)) _ fun s' =>
          (hpm.2.1 s').mul (ih (k + 1) (by omega) (by omega) s')
      · have e : (fun ω => M.Qdet H (fun k y => pol t k y ω) k y (pol t k y ω)) =
            fun _ => (0 : ℝ) := by
          funext ω; rw [EpisodicMDP.Qdet, if_neg hkH]
        rw [e]; exact measurable_const

  have hfeat : ∀ i ∈ Finset.Ico 1 t,
      Measurable[𝓕 (timeIdx H t 0)] (fun ω => ϕ (st i h ω) (pol i h (st i h ω) ω)) := by
    intro i hi
    have hi' := Finset.mem_Ico.1 hi
    have hiT : i ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨hi'.1, by omega⟩
    have hle := GM_timeIdx_le H i t h hi'.1 hi'.2 hhh.2
    have hle0 : timeIdx H i 0 ≤ timeIdx H i h := by unfold timeIdx; omega
    refine GM_comp (m := 𝓕 (timeIdx H t 0)) (fun y ω => ϕ y (pol i h y ω)) (st i h) (fun y => ?_) (fun y => ?_)
    · exact 𝓕.mono hle _ (hrun.state_meas i hiT h hh y)
    · exact (hrun.pol_meas i hiT h hh y).1.mono (𝓕.mono (hle0.trans hle)) le_rfl

  have hgram : ∀ i j, Measurable[𝓕 (timeIdx H t 0)] fun ω =>
      gram ϕ (fun j k => st j k ω) (fun j k => pol j k (st j k ω) ω) t h i j := by
    intro i j
    simp only [FoundationsRL.LSVI.gram, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply]
    refine (Finset.measurable_sum _ fun l hl => ?_).add measurable_const
    have hf := hfeat l hl
    exact ((measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hf)).mul
      ((measurable_pi_apply j).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hf))
  have hpm := hrun.pol_meas t ht h hh x
  have hvx : ∀ i, Measurable[𝓕 (timeIdx H t 0)] fun ω => (WithLp.ofLp (ϕ x (pol t h x ω))) i := fun i =>
    (measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hpm.1)
  have hell : Measurable[𝓕 (timeIdx H t 0)] fun ω =>
      ellNorm (gram ϕ (fun j k => st j k ω) (fun j k => pol j k (st j k ω) ω) t h)
        (ϕ x (pol t h x ω)) := by
    unfold ellNorm
    exact (GM_meas_quad (GM_meas_inv hgram) hvx).sqrt
  have hQbar : Measurable[𝓕 (timeIdx H t 0)] fun ω =>
      Qbar ϕ R H (fun j k => st j k ω) (fun j k => pol j k (st j k ω) ω)
        (fun j k => θhat j k ω) t h x (pol t h x ω) := by
    simp only [Qbar, if_pos (And.intro hhh.1 hhh.2)]
    exact ((Measurable.inner hpm.1 (hrun.theta_meas t ht h hh)).add
      (measurable_const.mul hell)).min measurable_const
  unfold gapClip clip01
  exact measurable_const.max ((hQbar.sub (hQdet _ h le_rfl hhh.1 x)).min measurable_const)
