-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_exists_interpolating
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T10:22:47.184704+00:00
-- url     : https://prove2.me/submissions/101eedac-092b-4222-9464-c0e699ab9818

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_7e.hex_5c.Thm_FiniteEnergyPlane_exists_gauge_of_hasLoopWind
import Theorems.hex_d6.hex_3d.Thm_FiniteEnergyPlane_disk_dbar_exists_interpolating_pow
import Theorems.hex_e9.hex_3e.Thm_FiniteEnergyPlane_disk_riemannHilbert_eLpNorm_le
import Theorems.hex_24.hex_de.Thm_FiniteEnergyPlane_disk_riemannHilbert_exists_of_tendsto
import Mathlib.Analysis.SpecialFunctions.ExpDeriv



/-! Continuity method for `disk_riemannHilbert_exists_interpolating`. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem rhx_diffAt {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w (closedBall 0 1)) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) : DifferentiableAt ℝ w ζ :=
  (hw.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hζ) ball_subset_closedBall)).differentiableAt
    (by norm_num)

theorem rhx_dbar_sub {u v : ℂ → ℂ} {ζ : ℂ} (hu : DifferentiableAt ℝ u ζ)
    (hv : DifferentiableAt ℝ v ζ) :
    ds (fun x => u x - v x) ζ + Complex.I * dt (fun x => u x - v x) ζ =
      (ds u ζ + Complex.I * dt u ζ) - (ds v ζ + Complex.I * dt v ζ) := by
  simp only [ds, dt, fderiv_fun_sub hu hv, ContinuousLinearMap.sub_apply]; ring

theorem rhx_eLpNorm_lt_top {w : ℂ → ℂ} (hw : ContinuousOn w (closedBall 0 1)) (p : ℝ≥0∞) :
    eLpNorm w p (volume.restrict (ball 0 1)) < ⊤ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hw
  refine (eLpNorm_le_of_ae_bound (C := B) ((ae_restrict_iff' measurableSet_ball).2
    (Eventually.of_forall fun x hx => hB x (ball_subset_closedBall hx)))).trans_lt ?_
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne

/-- One step of the continuity method. -/
theorem rhx_step (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (k : ℕ) (hk : HasLoopWind φ k) (z : Fin k → ℂ)
    (hz : Function.Injective z) (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (C : ℝ≥0) (M : ℝ)
    (hM : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖A ζ‖ ≤ M) (τ₀ τ₁ : ℝ)
    (hE : ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • φ t) →
      eLpNorm w (ENNReal.ofReal 4) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun ζ => ds w ζ + Complex.I * dt w ζ + τ₀ • A ζ (w ζ)) (ENNReal.ofReal 4)
            (volume.restrict (ball 0 1)) + ∑ j, ‖w (z j)‖ₑ + ‖w (ccwLoop 1 0)‖ₑ))
    (hδ : (C : ℝ) * (|τ₁ - τ₀| * M) ≤ 1 / 2)
    (hP : ∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (closedBall 0 1) → ∀ (c : Fin k → ℂ) (r : ℝ),
      ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + τ₀ • A ζ (v ζ) = f ζ) ∧
        (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
        (∀ j, v (z j) = c j) ∧ v (ccwLoop 1 0) = r • φ 0) :
    ∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (closedBall 0 1) → ∀ (c : Fin k → ℂ) (r : ℝ),
      ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + τ₁ • A ζ (v ζ) = f ζ) ∧
        (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
        (∀ j, v (z j) = c j) ∧ v (ccwLoop 1 0) = r • φ 0 := by
  intro f hf c r
  set Δ := τ₁ - τ₀ with hΔ
  set μ : Measure ℂ := volume.restrict (ball 0 1)
  have hS : ∀ u : ℂ → ℂ, ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ u (closedBall 0 1) →
      (ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) 1,
          ds v ζ + Complex.I * dt v ζ + τ₀ • A ζ (v ζ) = f ζ - Δ • A ζ (u ζ)) ∧
        (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
        (∀ j, v (z j) = c j) ∧ v (ccwLoop 1 0) = r • φ 0) := by
    intro u
    by_cases hu : ContDiffOn ℝ ∞ u (closedBall 0 1)
    · obtain ⟨v, hv⟩ := hP (fun ζ => f ζ - Δ • A ζ (u ζ))
        (hf.sub ((hA.clm_apply hu).const_smul Δ)) c r
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose S hS using hS
  let u : ℕ → ℂ → ℂ := fun n => Nat.rec (fun _ => (0 : ℂ)) (fun _ v => S v) n
  have husucc : ∀ n, u (n + 1) = S (u n) := fun n => rfl
  have hsm : ∀ n, ContDiffOn ℝ ∞ (u n) (closedBall 0 1) := by
    intro n
    induction n with
    | zero => exact contDiffOn_const
    | succ n ih => rw [husucc]; exact (hS _ ih).1
  have hspec : ∀ n, (∀ ζ ∈ ball (0 : ℂ) 1, ds (u (n + 1)) ζ + Complex.I * dt (u (n + 1)) ζ +
        τ₀ • A ζ (u (n + 1) ζ) = f ζ - Δ • A ζ (u n ζ)) ∧
      (∀ t : ℝ, ∃ s : ℝ, u (n + 1) (ccwLoop 1 t) = s • φ t) ∧
      (∀ j, u (n + 1) (z j) = c j) ∧ u (n + 1) (ccwLoop 1 0) = r • φ 0 :=
    fun n => (hS (u n) (hsm n)).2
  let D : ℕ → ℂ → ℂ := fun n ζ => u (n + 2) ζ - u (n + 1) ζ
  have hDsm : ∀ n, ContDiffOn ℝ ∞ (D n) (closedBall 0 1) := fun n => (hsm (n + 2)).sub (hsm (n + 1))
  have hDeq : ∀ n, ∀ ζ ∈ ball (0 : ℂ) 1, ds (D n) ζ + Complex.I * dt (D n) ζ +
      τ₀ • A ζ (D n ζ) = -(Δ • A ζ (u (n + 1) ζ - u n ζ)) := by
    intro n ζ hζ
    have h2 := (hspec (n + 1)).1 ζ hζ
    have h1 := (hspec n).1 ζ hζ
    show ds (fun x => u (n + 2) x - u (n + 1) x) ζ +
      Complex.I * dt (fun x => u (n + 2) x - u (n + 1) x) ζ +
      τ₀ • A ζ (u (n + 2) ζ - u (n + 1) ζ) = _
    rw [rhx_dbar_sub (rhx_diffAt (hsm (n + 2)) hζ) (rhx_diffAt (hsm (n + 1)) hζ)]
    simp only [D, map_sub, Complex.real_smul] at h1 h2 ⊢
    linear_combination h2 - h1
  have hDbd : ∀ n t, ∃ s : ℝ, D n (ccwLoop 1 t) = s • φ t := by
    intro n t
    obtain ⟨s₂, h2⟩ := (hspec (n + 1)).2.1 t
    obtain ⟨s₁, h1⟩ := (hspec n).2.1 t
    exact ⟨s₂ - s₁, by simp only [D]; rw [h2, h1, sub_smul]⟩
  have hDz : ∀ n j, D n (z j) = 0 := fun n j => by
    simp only [D]; rw [(hspec (n + 1)).2.2.1 j, (hspec n).2.2.1 j, sub_self]
  have hD1 : ∀ n, D n (ccwLoop 1 0) = 0 := fun n => by
    simp only [D]; rw [(hspec (n + 1)).2.2.2, (hspec n).2.2.2, sub_self]
  -- the pointwise bound for `A`
  have hAb : ∀ (g : ℂ → ℂ), ∀ᵐ ζ ∂μ, ‖Δ • A ζ (g ζ)‖ ≤ (|Δ| * M) * ‖g ζ‖ := by
    intro g
    refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun ζ hζ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((A ζ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM ζ (ball_subset_closedBall hζ)) (norm_nonneg _)))
      (abs_nonneg _)
  have hAbn : ∀ (g : ℂ → ℂ), ∀ᵐ ζ ∂μ, ‖-(Δ • A ζ (g ζ))‖ ≤ (|Δ| * M) * ‖g ζ‖ := by
    intro g; filter_upwards [hAb g] with ζ hζ; rwa [norm_neg]
  set b : ℕ → ℝ≥0∞ := fun n => eLpNorm (D n) (ENNReal.ofReal 4) μ
  have hCδ : (C : ℝ≥0∞) * ENNReal.ofReal (|Δ| * M) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    calc ENNReal.ofReal ((C : ℝ) * (|Δ| * M)) ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hδ
      _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have hb : ∀ n, b (n + 1) ≤ 2⁻¹ * b n := by
    intro n
    have h := hE (D (n + 1)) (hDsm (n + 1)) (hDbd (n + 1))
    simp only [hDz, hD1, enorm_zero, Finset.sum_const_zero, add_zero] at h
    have hcongr : eLpNorm (fun ζ => ds (D (n + 1)) ζ + Complex.I * dt (D (n + 1)) ζ +
        τ₀ • A ζ (D (n + 1) ζ)) (ENNReal.ofReal 4) μ =
        eLpNorm (fun ζ => -(Δ • A ζ (D n ζ))) (ENNReal.ofReal 4) μ :=
      eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall fun ζ hζ => hDeq (n + 1) ζ hζ))
    rw [hcongr] at h
    calc b (n + 1) ≤ C * (ENNReal.ofReal (|Δ| * M) * b n) :=
          h.trans (by gcongr; exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hAbn (D n)) _)
      _ = (C * ENNReal.ofReal (|Δ| * M)) * b n := by rw [mul_assoc]
      _ ≤ 2⁻¹ * b n := by gcongr
  have hb0 : b 0 < ⊤ := rhx_eLpNorm_lt_top (hDsm 0).continuousOn _
  have hgeom : ∀ n, b n ≤ 2⁻¹ ^ n * b 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc b (n + 1) ≤ 2⁻¹ * b n := hb n
        _ ≤ 2⁻¹ * (2⁻¹ ^ n * b 0) := by gcongr
        _ = 2⁻¹ ^ (n + 1) * b 0 := by ring
  have hbt : Tendsto b atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)) (Or.inr hb0.ne)
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hgeom
  -- the residuals
  have hres : Tendsto (fun n => eLpNorm (fun ζ => ds (u (n + 2)) ζ + Complex.I * dt (u (n + 2)) ζ +
      (fun ζ => τ₁ • A ζ) ζ (u (n + 2) ζ) - f ζ) (ENNReal.ofReal 4) μ) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (fun ζ => ds (u (n + 2)) ζ + Complex.I * dt (u (n + 2)) ζ +
        (fun ζ => τ₁ • A ζ) ζ (u (n + 2) ζ) - f ζ) (ENNReal.ofReal 4) μ ≤
        ENNReal.ofReal (|Δ| * M) * b n := by
      intro n
      have hcongr : eLpNorm (fun ζ => ds (u (n + 2)) ζ + Complex.I * dt (u (n + 2)) ζ +
          (fun ζ => τ₁ • A ζ) ζ (u (n + 2) ζ) - f ζ) (ENNReal.ofReal 4) μ =
          eLpNorm (fun ζ => Δ • A ζ (D n ζ)) (ENNReal.ofReal 4) μ := by
        refine eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball).2
          (Eventually.of_forall fun ζ hζ => ?_))
        have h2 := (hspec (n + 1)).1 ζ hζ
        simp only [D, map_sub, ContinuousLinearMap.smul_apply, Complex.real_smul, hΔ] at h2 ⊢
        push_cast at h2 ⊢
        linear_combination h2
      rw [hcongr]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hAb (D n)) _
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (|Δ| * M)) hbt
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hle
  have hzj : ∀ j, (fun n => u (n + 2) (z j)) = fun _ => c j :=
    fun j => funext fun n => (hspec (n + 1)).2.2.1 j
  have h1' : (fun n => u (n + 2) (ccwLoop 1 0)) = fun _ => r • φ 0 :=
    funext fun n => (hspec (n + 1)).2.2.2
  obtain ⟨v, hv, hveq, hvbd, hvz, hv1⟩ := disk_riemannHilbert_exists_of_tendsto
    (fun ζ => τ₁ • A ζ) (hA.const_smul τ₁) φ hφ k hk z hz hzD 4 (by norm_num) f hf c r
    (fun n => u (n + 2)) (fun n => hsm (n + 2)) (fun n => (hspec (n + 1)).2.1) hres
    (fun j => by rw [hzj j]; exact tendsto_const_nhds)
    (by rw [h1']; exact tendsto_const_nhds)
  exact ⟨v, hv, fun ζ hζ => by simpa using hveq ζ hζ, hvbd, hvz, hv1⟩

end FiniteEnergyPlane

/-! Sketch of `disk_riemannHilbert_exists_interpolating` over its children. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The continuity method from `τ = 0` to `τ = 1`. -/
theorem rhx_continuity (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (k : ℕ) (hk : HasLoopWind φ k) (z : Fin k → ℂ)
    (hz : Function.Injective z) (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1)
    (h0 : ∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (closedBall 0 1) → ∀ (c : Fin k → ℂ) (r : ℝ),
      ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ = f ζ) ∧
        (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
        (∀ j, v (z j) = c j) ∧ v (ccwLoop 1 0) = r • φ 0) :
    ∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (closedBall 0 1) → ∀ (c : Fin k → ℂ) (r : ℝ),
      ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ) ∧
        (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
        (∀ j, v (z j) = c j) ∧ v (ccwLoop 1 0) = r • φ 0 := by
  obtain ⟨C, hC⟩ := disk_riemannHilbert_eLpNorm_le A hA φ hφ k hk z hz hzD 4 (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) * max M 0 * 2)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have key : ∀ n : ℕ, n ≤ N → ∀ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∀ (c : Fin k → ℂ) (r : ℝ), ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + ((n : ℝ) / N) • A ζ (v ζ) = f ζ) ∧
        (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
        (∀ j, v (z j) = c j) ∧ v (ccwLoop 1 0) = r • φ 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      refine rhx_step A hA φ hφ k hk z hz hzD C (max M 0)
        (fun ζ hζ => (hM ζ hζ).trans (le_max_left _ _)) ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N)
        (hC _ ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast hn')⟩) ?_ (ih hn')
      have habs : |((n + 1 : ℕ) : ℝ) / N - (n : ℝ) / N| = 1 / N := by
        rw [← sub_div]; push_cast; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      rw [habs]
      have : (C : ℝ) * (1 / N * max M 0) = (C * max M 0 * 2) / N * (1 / 2) := by
        field_simp
      rw [this]
      exact mul_le_of_le_one_left (by norm_num) ((div_lt_one hNpos).2 hN).le
  intro f hf c r
  obtain ⟨v, hv, hveq, hvbd, hvz, hv1⟩ := key N le_rfl f hf c r
  refine ⟨v, hv, fun ζ hζ => ?_, hvbd, hvz, hv1⟩
  have := hveq ζ hζ
  rwa [div_self hNpos.ne', one_smul] at this

theorem rhx_ccwLoop_periodic : Function.Periodic (ccwLoop 1) 1 := by
  intro t
  simp only [ccwLoop]
  congr 1
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem rhx_contDiff_ccwLoop : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
  exact contDiff_const.mul (ContDiff.cexp (h1.mul (contDiff_const (c := Complex.I))))

theorem rhx_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  simp only [ccwLoop]
  rw [Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

theorem rhx_hasLoopWind_pow (k : ℕ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k := by
  refine ⟨(rhx_contDiff_ccwLoop.pow k).continuous, fun t => by
    simp only [rhx_ccwLoop_periodic t], fun t => pow_ne_zero _ (by
      rw [← norm_ne_zero_iff, rhx_norm_ccwLoop]; exact one_ne_zero),
    fun t => 2 * π * k * t, by fun_prop, fun t => ?_, by push_cast; ring⟩
  rw [norm_pow, rhx_norm_ccwLoop, one_pow, Complex.ofReal_one, one_mul]
  simp only [ccwLoop, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

theorem disk_riemannHilbert_exists_interpolating_aux (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (z : Fin k → ℂ) (hz : Function.Injective z) (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1)
    (c : Fin k → ℂ) (r : ℝ) :
    ∃ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds w ζ + Complex.I * dt w ζ + A ζ (w ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • φ t) ∧
      (∀ j, w (z j) = c j) ∧ w (ccwLoop 1 0) = r • φ 0 := by
  obtain ⟨g, hg, hg0, hgφ⟩ := exists_gauge_of_hasLoopWind φ hφ k hk
  have hc1 : ccwLoop 1 0 = 1 := by simp [ccwLoop]
  have hψ : ContDiff ℝ ∞ (fun t => ccwLoop 1 t ^ k) := rhx_contDiff_ccwLoop.pow k
  have hdg : ContDiff ℝ ∞ (fun ζ => ds g ζ + Complex.I * dt g ζ) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (m := ∞) (by simp)
    exact (hfd.clm_apply contDiff_const).add (contDiff_const.mul (hfd.clm_apply contDiff_const))
  have hginv : ContDiffOn ℝ ∞ (fun ζ => (g ζ)⁻¹) (closedBall 0 1) :=
    hg.contDiffOn.inv fun ζ _ => hg0 ζ
  set mulL : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ with hmulL
  set A' : ℂ → ℂ →L[ℝ] ℂ := fun ζ => (mulL (g ζ)⁻¹).comp
    ((A ζ).comp (mulL (g ζ)) + mulL (ds g ζ + Complex.I * dt g ζ)) with hA'def
  have hA' : ContDiffOn ℝ ∞ A' (closedBall 0 1) :=
    (mulL.contDiff.comp_contDiffOn hginv).clm_comp
      ((hA.clm_comp (mulL.contDiff.comp hg).contDiffOn).add (mulL.contDiff.comp hdg).contDiffOn)
  have hA'ap : ∀ ζ x, A' ζ x =
      (g ζ)⁻¹ * (A ζ (g ζ * x) + (ds g ζ + Complex.I * dt g ζ) * x) := fun ζ x => by
    simp [hA'def, hmulL]; ring
  have h0 : ∀ f' : ℂ → ℂ, ContDiffOn ℝ ∞ f' (closedBall 0 1) → ∀ (c' : Fin k → ℂ) (r' : ℝ),
      ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
        (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ = f' ζ) ∧
        (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • (fun t => ccwLoop 1 t ^ k) t) ∧
        (∀ j, v (z j) = c' j) ∧ v (ccwLoop 1 0) = r' • (fun t => ccwLoop 1 t ^ k) 0 := by
    intro f' hf' c' r'
    obtain ⟨v, hv, hveq, hvbd, hvz, hv1⟩ := disk_dbar_exists_interpolating_pow k f' hf' z hz hzD c' r'
    refine ⟨v, hv, hveq, fun t => hvbd _ ?_, hvz, ?_⟩
    · rw [mem_sphere_zero_iff_norm, rhx_norm_ccwLoop]
    · simp [hc1, hv1]
  have hP := rhx_continuity A' hA' _ hψ k (rhx_hasLoopWind_pow k) z hz hzD h0
  obtain ⟨s₀, -, hφ0⟩ := hgφ 0
  obtain ⟨v, hv, hveq, hvbd, hvz, hv1⟩ := hP (fun ζ => (g ζ)⁻¹ * f ζ) (hginv.mul hf)
    (fun j => c j / g (z j)) (r * s₀)
  refine ⟨fun ζ => g ζ * v ζ, hg.contDiffOn.mul hv, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    have hv' := hveq ζ hζ
    rw [hA'ap] at hv'
    have hgd : DifferentiableAt ℝ g ζ := hg.differentiable (by simp) ζ
    have hvd := rhx_diffAt hv hζ
    simp only [ds, dt] at hv' ⊢
    rw [show (fun ζ => g ζ * v ζ) = g * v from rfl, fderiv_mul hgd hvd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hgg : g ζ * (g ζ)⁻¹ = 1 := mul_inv_cancel₀ (hg0 ζ)
    linear_combination (g ζ) * hv' - (A ζ (g ζ * v ζ) +
      (fderiv ℝ g ζ 1 + Complex.I * fderiv ℝ g ζ Complex.I) * v ζ - f ζ) * hgg
  · intro t
    obtain ⟨s, hs⟩ := hvbd t
    obtain ⟨s', hs', hφt⟩ := hgφ t
    refine ⟨s / s', ?_⟩
    have hs'C : (s' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'
    simp only at hs ⊢
    rw [hs, hφt]
    simp only [Complex.real_smul]
    push_cast
    field_simp
  · intro j
    simp only [hvz j]
    exact mul_div_cancel₀ _ (hg0 _)
  · simp only at hv1 ⊢
    rw [hv1, hφ0]
    simp only [Complex.real_smul]
    push_cast
    ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (z : Fin k → ℂ) (hz : Function.Injective z) (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1)
    (c : Fin k → ℂ) (r : ℝ) :
    ∃ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds w ζ + Complex.I * dt w ζ + A ζ (w ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • φ t) ∧
      (∀ j, w (z j) = c j) ∧ w (ccwLoop 1 0) = r • φ 0 :=
  disk_riemannHilbert_exists_interpolating_aux A hA φ hφ k hk f hf z hz hzD c r
