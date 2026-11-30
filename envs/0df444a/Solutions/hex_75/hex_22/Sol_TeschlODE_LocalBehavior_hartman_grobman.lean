-- Prove2me | solution 1 for TeschlODE.LocalBehavior.hartman_grobman
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T09:32:36.835198+00:00
-- url     : https://prove2.me/submissions/073fdc76-6a2d-42f6-874c-ec99f3318b2c

import Mathlib
import Definitions.hex_4d.hex_81.Def_TeschlODE_LocalBehavior_eigenvalues
import Definitions.hex_bf.hex_63.Def_TeschlODE_Shared_IsMaximalFlow
import Theorems.hex_86.hex_fc.Thm_TeschlODE_LocalBehavior_HG_hyperbolic_projection
import Theorems.hex_f6.hex_72.Thm_TeschlODE_LocalBehavior_HG_global_flow_of_lipschitz
import Theorems.hex_d4.hex_8b.Thm_TeschlODE_LocalBehavior_HG_global_conjugacy

open NormedSpace Filter Topology

namespace HGMainAux

noncomputable def toCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →+* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) where
  toFun M := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
  map_one' := by ext; simp
  map_mul' M N := by ext; simp [Matrix.toLin'_mul]
  map_zero' := by ext; simp
  map_add' M N := by ext; simp

theorem toCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    toCLM n M x = M.mulVec x := rfl

theorem continuous_toCLM (n : ℕ) : Continuous (toCLM n) := by
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    { toFun := toCLM n
      map_add' := map_add _
      map_smul' := fun c M => by ext; simp [toCLM_apply, Matrix.smul_mulVec] }
  exact L.continuous_of_finiteDimensional

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
theorem toCLM_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    toCLM n (exp (t • A)) = exp (t • toCLM n A) := by
  have h := map_exp (toCLM n) (continuous_toCLM n) (t • A)
  have h2 : toCLM n (t • A) = t • toCLM n A := by
    ext; simp [toCLM_apply, Matrix.smul_mulVec]
  rw [h, h2]

theorem exp_mulVec_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    (exp (t • A)).mulVec x = exp (t • toCLM n A) x := by
  rw [← toCLM_apply, toCLM_exp]

/-- componentwise clamp to `[-r, r]` -/
def clamp {n : ℕ} (r : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun i => max (-r) (min r (x i))

theorem norm_clamp_le {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (x : Fin n → ℝ) : ‖clamp r x‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  simp only [clamp, Real.norm_eq_abs, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem norm_clamp_sub_le {n : ℕ} (r : ℝ) (x y : Fin n → ℝ) :
    ‖clamp r x - clamp r y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simp only [clamp, Pi.sub_apply, Real.norm_eq_abs]
  rw [max_comm (-r), max_comm (-r)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  exact (norm_le_pi_norm (x - y) i).trans' (by simp [Real.norm_eq_abs])

theorem clamp_eq {n : ℕ} (r : ℝ) (x : Fin n → ℝ) (hx : ‖x‖ ≤ r) : clamp r x = x := by
  funext i
  have := (norm_le_pi_norm x i).trans hx
  rw [Real.norm_eq_abs, abs_le] at this
  simp only [clamp]
  rw [min_eq_right this.2, max_eq_right this.1]

end HGMainAux

open HGMainAux

theorem solution {n : ℕ} (M : Set (Fin n → ℝ)) (hM : IsOpen M)
    (h0M : (0 : Fin n → ℝ) ∈ M) (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiffOn ℝ 1 f M)
    (hf0 : f 0 = 0) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A = LinearMap.toMatrix' (fderiv ℝ f 0 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    (hhyp : ∀ z ∈ TeschlODE.LocalBehavior.eigenvalues A, z.re ≠ 0)
    (I : (Fin n → ℝ) → Set ℝ) (Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (hΦ : TeschlODE.Shared.IsMaximalFlow f M I Φ) :
    ∃ ϕ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), (∃ C : ℝ, ∀ x, ‖ϕ x - x‖ ≤ C) ∧
      ∃ U ∈ nhds (0 : Fin n → ℝ), ∀ (x : Fin n → ℝ) (t : ℝ),
        (∀ s ∈ Set.uIcc 0 t, (NormedSpace.exp (s • A)).mulVec x ∈ U) →
          t ∈ I (ϕ x) ∧ ϕ ((NormedSpace.exp (t • A)).mulVec x) = Φ t (ϕ x) := by
  set D := fderiv ℝ f 0 with hD
  set A' := toCLM n A with hA'
  have hAD : A' = D := by
    ext1 x; rw [hA', toCLM_apply, hA, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  -- Step 1: hyperbolic projection and a good time τ
  obtain ⟨P, hPP, hPA, hts, htu⟩ := TeschlODE.LocalBehavior.HG.hyperbolic_projection A hhyp
  set P' := toCLM n P with hP'
  have hPP' : ∀ v, P' (P' v) = P' v := fun v => by
    rw [hP', toCLM_apply, toCLM_apply, Matrix.mulVec_mulVec, hPP]
  have hPA' : ∀ v, P' (A' v) = A' (P' v) := fun v => by
    rw [hP', hA', toCLM_apply, toCLM_apply, toCLM_apply, toCLM_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hPA]
  have hts' : Tendsto (fun t : ℝ => exp (t • A') * P') atTop (𝓝 0) := by
    have := ((continuous_toCLM n).tendsto 0).comp hts
    rw [map_zero] at this
    refine this.congr fun t => ?_
    simp [Function.comp_def, map_mul, toCLM_exp, hA', hP']
  have htu' : Tendsto (fun t : ℝ => exp ((-t) • A') * (1 - P')) atTop (𝓝 0) := by
    have := ((continuous_toCLM n).tendsto 0).comp htu
    rw [map_zero] at this
    refine this.congr fun t => ?_
    simp only [Function.comp_def, map_mul, map_sub, map_one]
    rw [toCLM_exp]
  have ev1 := (tendsto_zero_iff_norm_tendsto_zero.1 hts').eventually (ge_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 4))
  have ev2 := (tendsto_zero_iff_norm_tendsto_zero.1 htu').eventually (ge_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 4))
  obtain ⟨τ, hτ⟩ := (ev1.and (ev2.and (eventually_gt_atTop 0))).exists
  obtain ⟨hτ1, hτ2, hτ0⟩ := hτ
  have hs : ∀ v, ‖exp (τ • A') (P' v)‖ ≤ ‖v‖ / 4 := fun v => by
    have := (exp (τ • A') * P').le_opNorm v
    rw [mul_apply_eq_comp] at this
    nlinarith [norm_nonneg v]
  have hu : ∀ v, ‖exp ((-τ) • A') (v - P' v)‖ ≤ ‖v‖ / 4 := fun v => by
    have := (exp ((-τ) • A') * (1 - P')).le_opNorm v
    rw [mul_apply_eq_comp] at this
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at this
    nlinarith [norm_nonneg v]
  -- Step 2: the global conjugacy theorem
  obtain ⟨ε₀, hε₀, C, hglob⟩ :=
    TeschlODE.LocalBehavior.HG.global_conjugacy A' P' τ hτ0 hPP' hPA' hs hu
  set ε := min ε₀ (1 / (2 * (|C| + 1))) with hε
  have hε0 : 0 < ε := lt_min hε₀ (by positivity)
  have hCε : C * ε < 1 := by
    have h1 : ε ≤ 1 / (2 * (|C| + 1)) := min_le_right _ _
    have h2 : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) hε0.le
    have h3 : |C| * ε ≤ |C| * (1 / (2 * (|C| + 1))) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    have h4 : |C| * (1 / (2 * (|C| + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith [abs_nonneg C]
    linarith
  -- Step 3: a small ball on which `df` is close to `D`
  have hfc : ContinuousOn (fderiv ℝ f) M := hf.continuousOn_fderiv_of_isOpen hM le_rfl
  obtain ⟨r0, hr0, hr0M⟩ := Metric.isOpen_iff.1 hM 0 h0M
  obtain ⟨r1, hr1, hr1d⟩ := Metric.continuousAt_iff.1
    (hfc.continuousAt (hM.mem_nhds h0M)) ε hε0
  set r := min r0 r1 / 2 with hr
  have hrpos : 0 < r := by positivity
  have hcb : Metric.closedBall (0 : Fin n → ℝ) r ⊆ M := fun y hy =>
    hr0M (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hy)
      (by rw [hr]; linarith [min_le_left r0 r1])))
  have hdiff : ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) r, DifferentiableAt ℝ f y := fun y hy =>
    (hf.differentiableOn one_ne_zero y (hcb hy)).differentiableAt (hM.mem_nhds (hcb hy))
  have hder : ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) r, ‖fderiv ℝ f y - D‖ ≤ ε := by
    intro y hy
    have : dist y 0 < r1 := lt_of_le_of_lt (Metric.mem_closedBall.1 hy)
      (by rw [hr]; linarith [min_le_right r0 r1])
    have := hr1d this
    rw [dist_eq_norm] at this; exact this.le
  set R : (Fin n → ℝ) → (Fin n → ℝ) := fun y => f y - D y with hR
  have hRlip : ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) r, ∀ z ∈ Metric.closedBall (0 : Fin n → ℝ) r,
      ‖R y - R z‖ ≤ ε * ‖y - z‖ := by
    intro y hy z hz
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := R)
      (fun w hw => (hdiff w hw).sub D.differentiableAt) (fun w hw => ?_)
      (convex_closedBall 0 r) hz hy
    have : fderiv ℝ (fun y => f y - D y) w = fderiv ℝ f w - D :=
      ((hdiff w hw).hasFDerivAt.sub D.hasFDerivAt).fderiv
    rw [show R = fun y => f y - D y from rfl, this]
    exact hder w hw
  have hR0 : R 0 = 0 := by simp [hR, hf0]
  -- Step 4: the cut-off nonlinearity
  set g : (Fin n → ℝ) → (Fin n → ℝ) := fun x => R (clamp r x) with hg
  have hclb : ∀ x, clamp r x ∈ Metric.closedBall (0 : Fin n → ℝ) r := fun x => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact norm_clamp_le r hrpos.le x
  have hglip : ∀ x y, ‖g x - g y‖ ≤ ε * ‖x - y‖ := fun x y =>
    (hRlip _ (hclb x) _ (hclb y)).trans
      (mul_le_mul_of_nonneg_left (norm_clamp_sub_le r x y) hε0.le)
  have hgb : ∀ x, ‖g x‖ ≤ ε * r := fun x => by
    have := hRlip _ (hclb x) 0 (Metric.mem_closedBall_self hrpos.le)
    rw [hR0, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_clamp_le r hrpos.le x) hε0.le)
  -- Step 5: the global flow of `A' + g`
  set K : NNReal := ⟨‖A'‖ + ε, by positivity⟩ with hK
  have hFlip : LipschitzWith K (fun z => A' z + g z) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, show A' x + g x - (A' y + g y) = A' (x - y) + (g x - g y) by
      rw [map_sub]; abel]
    calc ‖A' (x - y) + (g x - g y)‖ ≤ ‖A' (x - y)‖ + ‖g x - g y‖ := norm_add_le _ _
      _ ≤ ‖A'‖ * ‖x - y‖ + ε * ‖x - y‖ := add_le_add (A'.le_opNorm _) (hglip x y)
      _ = (K : ℝ) * ‖x - y‖ := by rw [show (K : ℝ) = ‖A'‖ + ε from rfl]; ring
  obtain ⟨ψ, hψ0, hψ⟩ := TeschlODE.LocalBehavior.HG.global_flow_of_lipschitz _ K hFlip
  -- Step 6: the global conjugacy
  obtain ⟨H, hHb, hHc⟩ := hglob g ε (ε * r) hε0.le (min_le_left _ _) (by positivity) hglip hgb ψ
    hψ0 hψ
  refine ⟨H, ⟨C * (ε * r), hHb⟩, H ⁻¹' Metric.ball 0 r, ?_, ?_⟩
  · refine H.continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
    rw [Metric.mem_ball, dist_zero_right]
    have := hHb 0
    rw [sub_zero] at this
    calc ‖H 0‖ ≤ C * (ε * r) := this
      _ = (C * ε) * r := by ring
      _ < 1 * r := mul_lt_mul_of_pos_right hCε hrpos
      _ = r := one_mul r
  · intro x t hxU
    set y := H x with hy
    have hψc : Continuous fun s => ψ s y :=
      continuous_iff_continuousAt.2 fun s => (hψ y s).continuousAt
    have hin : ∀ s ∈ Set.uIcc 0 t, ψ s y ∈ Metric.ball (0 : Fin n → ℝ) r := by
      intro s hs
      have := hxU s hs
      rw [Set.mem_preimage, exp_mulVec_eq, ← hA', hHc] at this
      exact this
    set S := (fun s => ψ s y) ⁻¹' Metric.ball (0 : Fin n → ℝ) r with hS
    have hSo : IsOpen S := Metric.isOpen_ball.preimage hψc
    set a0 := min 0 t
    set b0 := max 0 t
    have ha0 : a0 ∈ S := hin a0 (by simp [Set.uIcc, a0, b0])
    have hb0 : b0 ∈ S := hin b0 (by simp [Set.uIcc, a0, b0])
    obtain ⟨δ1, hδ1, hδ1S⟩ := Metric.isOpen_iff.1 hSo a0 ha0
    obtain ⟨δ2, hδ2, hδ2S⟩ := Metric.isOpen_iff.1 hSo b0 hb0
    set δ := min δ1 δ2
    have hδ : 0 < δ := lt_min hδ1 hδ2
    set J := Set.Ioo (a0 - δ) (b0 + δ) with hJ
    have hJS : J ⊆ S := by
      intro s hs
      rcases lt_or_ge s a0 with h1 | h1
      · refine hδ1S (Metric.mem_ball.2 ?_)
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, min_le_left δ1 δ2]
      rcases le_or_gt s b0 with h2 | h2
      · exact hin s ⟨h1, h2⟩
      · refine hδ2S (Metric.mem_ball.2 ?_)
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2, min_le_right δ1 δ2]
    have hab : a0 ≤ b0 := min_le_max
    have h0J : (0 : ℝ) ∈ J := ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
    have htJ : t ∈ J := ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
    have hballM : Metric.ball (0 : Fin n → ℝ) r ⊆ M := Metric.ball_subset_closedBall.trans hcb
    have hyM : y ∈ M := by
      have := hJS h0J; simp only [hS, Set.mem_preimage, hψ0] at this; exact hballM this
    have hcurve : TeschlODE.Shared.IsIntegralCurve f M J (fun s => ψ s y) := by
      refine ⟨isOpen_Ioo, Set.ordConnected_Ioo, fun s hs => hballM (hJS hs), fun s hs => ?_⟩
      have hsb : ψ s y ∈ Metric.ball (0 : Fin n → ℝ) r := hJS hs
      have hnorm : ‖ψ s y‖ ≤ r := by
        rw [Metric.mem_ball, dist_zero_right] at hsb; exact hsb.le
      have e : A' (ψ s y) + g (ψ s y) = f (ψ s y) := by
        simp only [hg, hR, clamp_eq r _ hnorm, hAD]; abel
      rw [← e]; exact hψ y s
    obtain ⟨hJI, hJeq⟩ := ((hΦ y hyM).2.2.2) J (fun s => ψ s y) hcurve h0J (hψ0 y)
    refine ⟨hJI htJ, ?_⟩
    rw [exp_mulVec_eq, ← hA', hHc]
    exact hJeq t htJ
