-- Prove2me | solution 1 for FiniteEnergyPlane.exists_uniform_expDecay_fderiv_of_laplacian_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T14:16:22.776103+00:00
-- url     : https://prove2.me/submissions/4ee089d1-dd4f-4cb9-ab81-6bc276ed37e9

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib
import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics

open scoped Topology ContDiff RealInnerProductSpace
open Set Filter CauchyRiemannIndex MeasureTheory

/-! Plumbing for slice integrals on the half-cylinder (adapted from fizzyinc3's sub 05561728). -/


namespace HCL

variable {n : ℕ}

abbrev Op (n : ℕ) := Vec n →L[ℝ] Vec n

/-- matrices as operators -/
noncomputable def TL (n : ℕ) : Mat n ≃L[ℝ] (Op n) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n ⊕ Fin n)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

lemma TL_apply (M : Mat n) (v : Vec n) : TL n M v = Matrix.toEuclideanLin M v := rfl

/-- The open half-cylinder (as a strip). -/
def Ω : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ

lemma isOpen_Ω : IsOpen Ω := isOpen_Ioi.prod isOpen_univ

lemma mem_Ω {s t : ℝ} (hs : 0 < s) : (s, t) ∈ Ω := ⟨hs, trivial⟩

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `∂ₛu`. -/
noncomputable def pS (u : ℝ × ℝ → F) (x : ℝ × ℝ) : F := fderiv ℝ u x (1, 0)
/-- `∂ₜu`. -/
noncomputable def pT (u : ℝ × ℝ → F) (x : ℝ × ℝ) : F := fderiv ℝ u x (0, 1)

/-- Smooth on `Ω`. -/
abbrev Sm (u : ℝ × ℝ → F) : Prop := ContDiffOn ℝ ∞ u Ω

lemma Sm.dS {u : ℝ × ℝ → F} (hu : Sm u) : Sm (pS u) :=
  (hu.fderiv_of_isOpen isOpen_Ω (by simp)).clm_apply contDiffOn_const

lemma Sm.dT {u : ℝ × ℝ → F} (hu : Sm u) : Sm (pT u) :=
  (hu.fderiv_of_isOpen isOpen_Ω (by simp)).clm_apply contDiffOn_const

lemma Sm.diffAt {u : ℝ × ℝ → F} (hu : Sm u) {x : ℝ × ℝ} (hx : x ∈ Ω) :
    DifferentiableAt ℝ u x :=
  (hu.contDiffAt (isOpen_Ω.mem_nhds hx)).differentiableAt (by simp)

lemma Sm.cont {u : ℝ × ℝ → F} (hu : Sm u) : ContinuousOn u Ω := hu.continuousOn

lemma Sm.hasDerivAt_s {u : ℝ × ℝ → F} (hu : Sm u) {s t : ℝ} (hs : 0 < s) :
    HasDerivAt (fun σ => u (σ, t)) (pS u (s, t)) s := by
  have h := (hu.diffAt (mem_Ω (t := t) hs)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  exact h

lemma Sm.hasDerivAt_t {u : ℝ × ℝ → F} (hu : Sm u) {s t : ℝ} (hs : 0 < s) :
    HasDerivAt (fun τ => u (s, τ)) (pT u (s, t)) t := by
  have h := (hu.diffAt (mem_Ω (t := t) hs)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  exact h

lemma cont_slice {G : Type*} [TopologicalSpace G] {w : ℝ × ℝ → G} (hw : ContinuousOn w Ω)
    {s : ℝ} (hs : 0 < s) : Continuous fun t => w (s, t) :=
  hw.comp_continuous (continuous_const.prodMk continuous_id) fun _ => mem_Ω hs

end

/-- differentiation under the integral sign -/
lemma param_deriv (F F' : ℝ × ℝ → ℝ) (hF : ContinuousOn F Ω) (hF' : ContinuousOn F' Ω)
    (hd : ∀ σ t, 0 < σ → HasDerivAt (fun σ => F (σ, t)) (F' (σ, t)) σ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun σ => ∫ t in (0:ℝ)..1, F (σ, t)) (∫ t in (0:ℝ)..1, F' (s, t)) s := by
  have hK : IsCompact (Metric.closedBall s (s / 2) ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hKΩ : Metric.closedBall s (s / 2) ×ˢ Icc (0:ℝ) 1 ⊆ Ω := by
    rintro ⟨a, b⟩ ⟨ha, -⟩
    refine ⟨?_, trivial⟩
    rw [Metric.mem_closedBall, Real.dist_eq] at ha
    show 0 < a
    have := neg_abs_le (a - s)
    linarith
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF'.mono hKΩ)
  have hball : Metric.ball s (s / 2) ⊆ Ioi 0 := by
    intro a ha
    rw [Metric.mem_ball, Real.dist_eq] at ha
    show 0 < a
    have := neg_abs_le (a - s)
    linarith
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (F := fun σ t => F (σ, t)) (F' := fun σ t => F' (σ, t)) (x₀ := s)
    (bound := fun _ => M) (Metric.ball_mem_nhds s (by linarith : 0 < s / 2))
    ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact this.2
  · filter_upwards [Ioi_mem_nhds hs] with σ hσ
    exact (cont_slice hF hσ).aestronglyMeasurable
  · exact (cont_slice hF hs).intervalIntegrable _ _
  · exact (cont_slice hF' hs).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht σ hσ => hM (σ, t) ⟨Metric.ball_subset_closedBall hσ, ?_⟩
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · exact Eventually.of_forall fun t _ σ hσ => hd σ t (hball hσ)

/-- `∫₀¹ ⟪u(s, t), v(s, t)⟫ dt` -/
noncomputable def Ip (u v : ℝ × ℝ → Vec n) (s : ℝ) : ℝ := ∫ t in (0:ℝ)..1, ⟪u (s, t), v (s, t)⟫

lemma cont_inner {u v : ℝ × ℝ → Vec n} (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω) {s : ℝ}
    (hs : 0 < s) : Continuous fun t => ⟪u (s, t), v (s, t)⟫ :=
  (cont_slice hu hs).inner (cont_slice hv hs)

lemma Ip_hasDerivAt {u v : ℝ × ℝ → Vec n} (hu : Sm u) (hv : Sm v) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Ip u v) (Ip (pS u) v s + Ip u (pS v) s) s := by
  have h := param_deriv (fun x => ⟪u x, v x⟫) (fun x => ⟪pS u x, v x⟫ + ⟪u x, pS v x⟫)
    (hu.cont.inner hv.cont) ((hu.dS.cont.inner hv.cont).add (hu.cont.inner hv.dS.cont))
    (fun σ t hσ => ((hu.hasDerivAt_s hσ).inner ℝ (hv.hasDerivAt_s hσ)).congr_deriv
      (add_comm _ _)) hs
  refine h.congr_deriv ?_
  simp only [Ip]
  exact intervalIntegral.integral_add ((cont_inner hu.dS.cont hv.cont hs).intervalIntegrable _ _)
    ((cont_inner hu.cont hv.dS.cont hs).intervalIntegrable _ _)

lemma Ip_comm (u v : ℝ × ℝ → Vec n) (s : ℝ) : Ip u v s = Ip v u s := by
  simp only [Ip, real_inner_comm]

/-- matrix fields as operator fields -/
lemma TL_eq_sum (M : Mat n) :
    TL n M = ∑ i, ∑ j, M i j • TL n (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul]
  congr 1
  ext a b
  simp [Matrix.single_apply]

lemma norm_TL_le (M : Mat n) :
    ‖TL n M‖ ≤ ∑ i, ∑ j, |M i j| * ‖TL n (Matrix.single i j 1)‖ := by
  rw [TL_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]

/-- entrywise smallness gives operator smallness -/
lemma op_small : ∃ c, 0 < c ∧ ∀ (M : Mat n) (δ : ℝ), 0 ≤ δ → (∀ i j, |M i j| ≤ δ) →
    ‖TL n M‖ ≤ c * δ := by
  set c0 := ∑ i, ∑ j, ‖TL n (Matrix.single i j (1:ℝ))‖
  have hc0 : 0 ≤ c0 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨1 + c0, by linarith only [hc0], fun M δ hδ hM => (norm_TL_le M).trans ?_⟩
  calc ∑ i, ∑ j, |M i j| * ‖TL n (Matrix.single i j 1)‖
      ≤ ∑ i, ∑ j, δ * ‖TL n (Matrix.single i j (1:ℝ))‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _)
    _ = δ * c0 := by simp only [c0, Finset.mul_sum]
    _ ≤ (1 + c0) * δ := by nlinarith only [hδ, hc0]

end HCL

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Filter Topology Set HCL
open scoped ContDiff

/-! ### Scalar inequalities -/

theorem dsc_exp_deriv (r s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-(r * s))) (-r * Real.exp (-(r * s))) s := by
  have h1 : HasDerivAt (fun y : ℝ => -(r * y)) (-(r * 1)) s := ((hasDerivAt_id s).const_mul r).neg
  exact h1.exp.congr_deriv (by ring)

/-- `y' ≥ ν y - K e^{-rs}` and `y` bounded above give `y ≤ (K/ν) e^{-rs}`. -/
theorem dsc_growth (y y' : ℝ → ℝ) (ν r K M : ℝ) (hν : 0 < ν) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hd : ∀ s > 0, HasDerivAt y (y' s) s)
    (hy : ∀ s > 0, ν * y s - K * Real.exp (-(r * s)) ≤ y' s) (hM : ∀ s > 0, y s ≤ M) :
    ∀ s > 0, y s ≤ K / ν * Real.exp (-(r * s)) := by
  intro s hs
  by_contra hcon
  push_neg at hcon
  set w : ℝ → ℝ := fun s => (y s - K / ν * Real.exp (-(r * s))) * Real.exp (-(ν * s)) with hw
  have hwd : ∀ u > 0, HasDerivAt w ((y' u - K / ν * (-r * Real.exp (-(r * u)))) *
      Real.exp (-(ν * u)) + (y u - K / ν * Real.exp (-(r * u))) *
        (-ν * Real.exp (-(ν * u)))) u := fun u hu =>
    ((hd u hu).sub ((dsc_exp_deriv r u).const_mul (K / ν))).mul (dsc_exp_deriv ν u)
  have hmono : MonotoneOn w (Ici s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici s)
      (fun u hu => (hwd u (hs.trans_le hu)).continuousAt.continuousWithinAt) ?_ ?_
    · intro u hu
      rw [interior_Ici] at hu
      exact (hwd u (hs.trans hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu0 : 0 < u := hs.trans hu
      rw [(hwd u hu0).deriv]
      have h1 := hy u hu0
      have h2 : 0 ≤ K / ν * (r * Real.exp (-(r * u))) := by positivity
      have h3 : ν * (K / ν * Real.exp (-(r * u))) = K * Real.exp (-(r * u)) := by field_simp
      have h4 := Real.exp_pos (-(ν * u))
      have : 0 ≤ (y' u - K / ν * (-r * Real.exp (-(r * u))) -
          ν * (y u - K / ν * Real.exp (-(r * u)))) * Real.exp (-(ν * u)) := by
        refine mul_nonneg ?_ h4.le
        nlinarith
      linarith
  have hws : 0 < w s := mul_pos (by linarith) (Real.exp_pos _)
  have hlim : Tendsto (fun u => |M| * Real.exp (-(ν * u))) atTop (𝓝 0) := by
    rw [show (0:ℝ) = |M| * 0 by ring]
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hν)).const_mul _
  obtain ⟨u, hu1, hu2⟩ := ((hlim.eventually (gt_mem_nhds hws)).and (eventually_ge_atTop s)).exists
  have h1 := hmono self_mem_Ici (mem_Ici.2 hu2) hu2
  have h2 : w u ≤ |M| * Real.exp (-(ν * u)) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h3 : 0 ≤ K / ν * Real.exp (-(r * u)) := by positivity
    linarith [hM u (hs.trans_le hu2), le_abs_self M]
  linarith

/-- `y' ≤ -ν y + K e^{-rs}`, `r < ν`, and `y ≤ M` give `y ≤ (M + K/(ν-r)) e^{-rs}`. -/
theorem dsc_decay (y y' : ℝ → ℝ) (ν r K M : ℝ) (hr : 0 ≤ r) (hrν : r < ν) (hK : 0 ≤ K)
    (hM0 : 0 ≤ M) (hd : ∀ s > 0, HasDerivAt y (y' s) s)
    (hy : ∀ s > 0, y' s ≤ -ν * y s + K * Real.exp (-(r * s))) (hM : ∀ s > 0, y s ≤ M) :
    ∀ s > 0, y s ≤ (M + K / (ν - r)) * Real.exp (-(r * s)) := by
  intro s hs
  have hν : 0 < ν := hr.trans_lt hrν
  have hνr : 0 < ν - r := by linarith
  set c := K / (ν - r) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcK : c * (ν - r) = K := by rw [hc]; field_simp
  set w : ℝ → ℝ := fun s => (y s - c * Real.exp (-(r * s))) * Real.exp (-(-ν * s)) with hw
  have hwd : ∀ u > 0, HasDerivAt w ((y' u - c * (-r * Real.exp (-(r * u)))) *
      Real.exp (-(-ν * u)) + (y u - c * Real.exp (-(r * u))) *
        (-(-ν) * Real.exp (-(-ν * u)))) u := fun u hu =>
    ((hd u hu).sub ((dsc_exp_deriv r u).const_mul c)).mul (dsc_exp_deriv (-ν) u)
  have hanti : AntitoneOn w (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun u hu => (hwd u hu).continuousAt.continuousWithinAt) ?_ ?_
    · intro u hu
      rw [interior_Ioi] at hu
      exact (hwd u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      rw [(hwd u hu).deriv]
      have h1 := hy u hu
      have h4 := Real.exp_pos (-(-ν * u))
      have : 0 ≤ -(y' u - c * (-r * Real.exp (-(r * u))) +
          ν * (y u - c * Real.exp (-(r * u)))) * Real.exp (-(-ν * u)) := by
        refine mul_nonneg ?_ h4.le
        rw [← hcK] at h1
        nlinarith
      linarith
  have hkey : w s ≤ M := by
    have hlim : Tendsto (fun u => M * Real.exp (-(-ν * u))) (𝓝[>] 0) (𝓝 M) := by
      have : Continuous fun u => M * Real.exp (-(-ν * u)) := by fun_prop
      have h := this.tendsto 0
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hs] with u hu
    refine (hanti hu.1 hs hu.2.le).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : 0 ≤ c * Real.exp (-(r * u)) := by positivity
    linarith [hM u hu.1]
  have h1 : y s - c * Real.exp (-(r * s)) ≤ M * Real.exp (-(ν * s)) := by
    have h2 := mul_le_mul_of_nonneg_right hkey (Real.exp_pos (-(ν * s))).le
    simp only [hw] at h2
    rwa [mul_assoc, ← Real.exp_add, show -(-ν * s) + -(ν * s) = 0 by ring, Real.exp_zero,
      mul_one] at h2
  have h3 : Real.exp (-(ν * s)) ≤ Real.exp (-(r * s)) := Real.exp_le_exp.2 (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left h3 hM0]

/-- A function of size `K X²` whose derivative is `L`-Lipschitz has derivative of size `X`. -/
theorem dsc_landau (f f' : ℝ → ℝ) (s K L X : ℝ) (hX : 0 < X) (hX1 : X ≤ 1) (hL : 0 ≤ L)
    (hd : ∀ u ∈ Icc s (s + 1), HasDerivAt f (f' u) u)
    (hf : ∀ u ∈ Icc s (s + 1), |f u| ≤ K * X ^ 2)
    (hl : ∀ u ∈ Icc s (s + 1), |f' u - f' s| ≤ L * (u - s)) : |f' s| ≤ (2 * K + L) * X := by
  have hsub : Icc s (s + X) ⊆ Icc s (s + 1) := Icc_subset_Icc_right (by linarith)
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope f f' (a := s) (b := s + X) (by linarith)
    (fun u hu => (hd u (hsub hu)).continuousAt.continuousWithinAt)
    (fun u hu => hd u (hsub (Ioo_subset_Icc_self hu)))
  have h1 := hf s ⟨le_rfl, by linarith⟩
  have h2 := hf (s + X) ⟨by linarith, by linarith⟩
  have h3 := hl ξ (hsub (Ioo_subset_Icc_self hξ))
  have h4 : |f' ξ| ≤ 2 * K * X := by
    rw [he, add_sub_cancel_left, abs_div, abs_of_pos hX, div_le_iff₀ hX]
    refine (abs_sub _ _).trans ?_
    nlinarith
  have h5 : |f' s| ≤ |f' ξ| + |f' ξ - f' s| := by
    have := abs_sub (f' ξ) (f' ξ - f' s)
    rwa [sub_sub_cancel] at this
  have h6 : L * (ξ - s) ≤ L * X := mul_le_mul_of_nonneg_left (by linarith [hξ.2]) hL
  linarith

/-- One-dimensional Poincaré inequality on `[0,1]` for a function with a zero. -/
theorem dsc_poincare (f f' : ℝ → ℝ) (hd : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0:ℝ) 1) (h0 : f t₀ = 0) :
    ∫ t in (0:ℝ)..1, f t ^ 2 ≤ ∫ t in (0:ℝ)..1, f' t ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  set m := ∫ t in (0:ℝ)..1, |f' t| with hm
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have h1 : m ^ 2 ≤ ∫ t in (0:ℝ)..1, f' t ^ 2 := by
    have h2 : 0 ≤ ∫ t in (0:ℝ)..1, (|f' t| - m) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have h3 : (∫ t in (0:ℝ)..1, (|f' t| - m) ^ 2) =
        (∫ t in (0:ℝ)..1, f' t ^ 2) - 2 * m * m + m ^ 2 := by
      have e : (fun t => (|f' t| - m) ^ 2) = fun t => (f' t ^ 2 - 2 * m * |f' t|) + m ^ 2 := by
        funext t; rw [sub_sq, sq_abs]; ring
      rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hm]
      · simp
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    nlinarith
  have h4 : ∀ t ∈ Icc (0:ℝ) 1, f t ^ 2 ≤ m ^ 2 := by
    intro t ht
    have h5 : ∫ u in t₀..t, f' u = f t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        (hf'.intervalIntegrable _ _), h0, sub_zero]
    have h6 : |f t| ≤ m := by
      rw [← h5]
      refine (intervalIntegral.norm_integral_le_abs_integral_norm (f := f') (μ := volume)).trans ?_
      simp only [Real.norm_eq_abs]
      refine (intervalIntegral.abs_integral_mono_interval (c := 0) (d := 1) ?_
        (Eventually.of_forall fun _ => abs_nonneg _) (hf'.abs.intervalIntegrable _ _)).trans ?_
      · rw [uIoc_of_le zero_le_one, uIoc]
        exact Ioc_subset_Ioc (le_min ht₀.1 ht.1) (max_le ht₀.2 ht.2)
      · rw [abs_of_nonneg hm0]
    rw [← sq_abs (f t)]
    exact pow_le_pow_left₀ (abs_nonneg _) h6 2
  have h7 := intervalIntegral.integral_mono_on zero_le_one
    ((hfc.pow 2).intervalIntegrable (μ := volume) 0 1) (intervalIntegrable_const (c := m ^ 2)) h4
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h7
  exact h7.trans h1

/-! ### Fields on the half-cylinder -/

theorem dsc_norm_pS {u : ℝ × ℝ → ℝ} (hu : Sm u) {z : ℝ × ℝ} (hz : z ∈ Ω) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (pS u) z‖ ≤ ‖iteratedFDeriv ℝ (k + 1) u z‖ := by
  have h1 : ContDiffAt ℝ k (fderiv ℝ u) z :=
    ((hu.fderiv_of_isOpen (m := ∞) isOpen_Ω (by simp)).contDiffAt
      (isOpen_Ω.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  have h2 := (ContinuousLinearMap.apply ℝ ℝ ((1:ℝ), (0:ℝ))).norm_iteratedFDeriv_comp_left
    h1 le_rfl
  rw [← norm_iteratedFDeriv_fderiv]
  refine h2.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  simpa using A.le_opNorm ((1:ℝ), (0:ℝ))

theorem dsc_norm_pT {u : ℝ × ℝ → ℝ} (hu : Sm u) {z : ℝ × ℝ} (hz : z ∈ Ω) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (pT u) z‖ ≤ ‖iteratedFDeriv ℝ (k + 1) u z‖ := by
  have h1 : ContDiffAt ℝ k (fderiv ℝ u) z :=
    ((hu.fderiv_of_isOpen (m := ∞) isOpen_Ω (by simp)).contDiffAt
      (isOpen_Ω.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  have h2 := (ContinuousLinearMap.apply ℝ ℝ ((0:ℝ), (1:ℝ))).norm_iteratedFDeriv_comp_left
    h1 le_rfl
  rw [← norm_iteratedFDeriv_fderiv]
  refine h2.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  simpa using A.le_opNorm ((0:ℝ), (1:ℝ))

theorem dsc_fderiv_per {u : ℝ × ℝ → ℝ} (hp : ∀ s > 0, ∀ t, u (s, t + 1) = u (s, t)) {s : ℝ}
    (hs : 0 < s) (t : ℝ) : fderiv ℝ u (s, t + 1) = fderiv ℝ u (s, t) := by
  have h1 : (fun z : ℝ × ℝ => u (z + (0, 1))) =ᶠ[𝓝 (s, t)] u := by
    filter_upwards [isOpen_Ω.mem_nhds (mem_Ω (t := t) hs)] with z hz
    have := hp z.1 hz.1 z.2
    simpa [Prod.add_def] using this
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h2
  simpa using h2

theorem dsc_pS_pT {u : ℝ × ℝ → ℝ} (hu : Sm u) {z : ℝ × ℝ} (hz : z ∈ Ω) :
    pS (pS u) z = fderiv ℝ (fderiv ℝ u) z (1, 0) (1, 0) ∧
    pT (pT u) z = fderiv ℝ (fderiv ℝ u) z (0, 1) (0, 1) ∧ pS (pT u) z = pT (pS u) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    ((hu.fderiv_of_isOpen (m := ∞) isOpen_Ω (by simp)).contDiffAt
      (isOpen_Ω.mem_nhds hz)).differentiableAt (by simp)
  have key : ∀ e : ℝ × ℝ, fderiv ℝ (fun y => fderiv ℝ u y e) z =
      (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) z) := fun e =>
    ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hsym : IsSymmSndFDerivAt ℝ u z :=
    (hu.contDiffAt (isOpen_Ω.mem_nhds hz)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  refine ⟨?_, ?_, ?_⟩
  · show fderiv ℝ (fun y => fderiv ℝ u y (1, 0)) z (1, 0) = _
    rw [key]; rfl
  · show fderiv ℝ (fun y => fderiv ℝ u y (0, 1)) z (0, 1) = _
    rw [key]; rfl
  · show fderiv ℝ (fun y => fderiv ℝ u y (0, 1)) z (1, 0) =
      fderiv ℝ (fun y => fderiv ℝ u y (1, 0)) z (0, 1)
    rw [key, key]
    exact hsym.eq _ _

end FiniteEnergyPlane

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Filter Topology Set HCL
open scoped ContDiff

set_option maxHeartbeats 1600000 in
/-- The estimate with base point `s₀ = 0`. -/
theorem dsc_main (T B C : ℝ) (hB : 0 ≤ B) (hC : 1 ≤ C) :
    ∃ K : ℝ, ∀ a : ℝ × ℝ → ℝ, Sm a →
      (∀ s > 0, ∀ t, a (s, t + 1) = a (s, t)) →
      (∀ z ∈ Ω, ∀ k ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ k a z‖ ≤ B) →
      (∀ z ∈ Ω, 0 ≤ pS (pS a) z + pT (pT a) z) →
      (∀ s > 0, |(∫ t in (0:ℝ)..1, pS a (s, t)) + T| ≤
        C * ∫ t in (0:ℝ)..1, (pS (pS a) (s, t) + pT (pT a) (s, t))) →
      ∀ s > 0, ∀ t, |pS a (s, t) + T| ≤ K * Real.exp (-(1 / (64 * C) * s)) ∧
        |pT a (s, t)| ≤ K * Real.exp (-(1 / (64 * C) * s)) ∧
        pS (pS a) (s, t) + pT (pT a) (s, t) ≤ K * Real.exp (-(1 / (64 * C) * s)) := by
  have hC0 : 0 < C := by linarith
  set μ : ℝ := 1 / (64 * C) with hμ
  have hμ0 : 0 < μ := by positivity
  have hμC : 64 * μ = 1 / C := by rw [hμ]; field_simp
  have hμ64 : 64 * μ ≤ 1 := by rw [hμC, div_le_one hC0]; exact hC
  set M : ℝ := |T| + B with hM
  have hM0 : 0 ≤ M := by positivity
  set c₂ : ℝ := 2 * M + 2 * B with hc₂
  set c₃ : ℝ := 2 * c₂ + 2 * B with hc₃
  set c₄ : ℝ := B ^ 2 + 2 * c₃ ^ 2 with hc₄
  set c₅ : ℝ := 2 * c₄ + 2 * B ^ 2 with hc₅
  set c₇ : ℝ := 2 * (1 + c₅) + B with hc₇
  have h20 : 0 ≤ c₂ := by positivity
  have h30 : 0 ≤ c₃ := by positivity
  have h40 : 0 ≤ c₄ := by positivity
  have h50 : 0 ≤ c₅ := by positivity
  have h70 : 0 ≤ c₇ := by positivity
  refine ⟨c₃ + (1 + c₅) + (c₇ + M), ?_⟩
  intro a ha hper hbd hnn hmean
  have hX0 : ∀ s, 0 < Real.exp (-(μ * s)) := fun s => Real.exp_pos _
  have hX1 : ∀ s > 0, Real.exp (-(μ * s)) ≤ 1 := fun s hs =>
    Real.exp_le_one_iff.2 (by have := mul_pos hμ0 hs; linarith)
  have hXp : ∀ (j : ℕ) (s : ℝ), Real.exp (-(μ * s)) ^ j = Real.exp (-((j * μ) * s)) := by
    intro j s; rw [← Real.exp_nat_mul]; congr 1; ring
  -- the fields
  set p := pS a with hp
  set q := pT a with hq
  set h : ℝ × ℝ → ℝ := fun z => pS p z + pT q z with hh
  have sp : Sm p := ha.dS
  have sq : Sm q := ha.dT
  have sh : Sm h := sp.dS.add sq.dT
  have nB : ∀ z ∈ Ω, ∀ k, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k a z‖ ≤ B := fun z hz k h1 h2 =>
    hbd z hz k (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have pB : ∀ z ∈ Ω, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k p z‖ ≤ B := fun z hz k hk =>
    (dsc_norm_pS ha hz k).trans (nB z hz _ (by omega) (by omega))
  have qB : ∀ z ∈ Ω, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k q z‖ ≤ B := fun z hz k hk =>
    (dsc_norm_pT ha hz k).trans (nB z hz _ (by omega) (by omega))
  have val : ∀ (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ), |u z| = ‖iteratedFDeriv ℝ 0 u z‖ := fun u z => by
    rw [norm_iteratedFDeriv_zero]; rfl
  have bp : ∀ z ∈ Ω, |p z| ≤ B := fun z hz => by rw [val]; exact pB z hz 0 (by omega)
  have bq : ∀ z ∈ Ω, |q z| ≤ B := fun z hz => by rw [val]; exact qB z hz 0 (by omega)
  have bqs : ∀ z ∈ Ω, |pS q z| ≤ B := fun z hz => by
    rw [val]; exact (dsc_norm_pS sq hz 0).trans (qB z hz 1 (by omega))
  have bqt : ∀ z ∈ Ω, |pT q z| ≤ B := fun z hz => by
    rw [val]; exact (dsc_norm_pT sq hz 0).trans (qB z hz 1 (by omega))
  have bqss : ∀ z ∈ Ω, |pS (pS q) z| ≤ B := fun z hz => by
    rw [val]; exact (dsc_norm_pS sq.dS hz 0).trans ((dsc_norm_pS sq hz 1).trans
      (qB z hz 2 (by omega)))
  have addS : ∀ z ∈ Ω, pS h z = pS (pS p) z + pS (pT q) z := fun z hz => by
    show fderiv ℝ (pS p + pT q) z (1, 0) = _
    rw [fderiv_add (sp.dS.diffAt hz) (sq.dT.diffAt hz)]; rfl
  have addT : ∀ z ∈ Ω, pT h z = pT (pS p) z + pT (pT q) z := fun z hz => by
    show fderiv ℝ (pS p + pT q) z (0, 1) = _
    rw [fderiv_add (sp.dS.diffAt hz) (sq.dT.diffAt hz)]; rfl
  have bhs : ∀ z ∈ Ω, |pS h z| ≤ 2 * B := fun z hz => by
    rw [addS z hz]
    refine (abs_add_le _ _).trans ?_
    have h1 : |pS (pS p) z| ≤ B := by
      rw [val]; exact (dsc_norm_pS sp.dS hz 0).trans ((dsc_norm_pS sp hz 1).trans
        (pB z hz 2 (by omega)))
    have h2 : |pS (pT q) z| ≤ B := by
      rw [val]; exact (dsc_norm_pS sq.dT hz 0).trans ((dsc_norm_pT sq hz 1).trans
        (qB z hz 2 (by omega)))
    linarith
  have bht : ∀ z ∈ Ω, |pT h z| ≤ 2 * B := fun z hz => by
    rw [addT z hz]
    refine (abs_add_le _ _).trans ?_
    have h1 : |pT (pS p) z| ≤ B := by
      rw [val]; exact (dsc_norm_pT sp.dS hz 0).trans ((dsc_norm_pS sp hz 1).trans
        (pB z hz 2 (by omega)))
    have h2 : |pT (pT q) z| ≤ B := by
      rw [val]; exact (dsc_norm_pT sq.dT hz 0).trans ((dsc_norm_pT sq hz 1).trans
        (qB z hz 2 (by omega)))
    linarith
  -- periodicity
  have perS : ∀ u : ℝ × ℝ → ℝ, (∀ s > 0, ∀ t, u (s, t + 1) = u (s, t)) →
      ∀ s > 0, ∀ t, pS u (s, t + 1) = pS u (s, t) := fun u hu s hs t => by
    unfold pS; rw [dsc_fderiv_per hu hs]
  have perT : ∀ u : ℝ × ℝ → ℝ, (∀ s > 0, ∀ t, u (s, t + 1) = u (s, t)) →
      ∀ s > 0, ∀ t, pT u (s, t + 1) = pT u (s, t) := fun u hu s hs t => by
    unfold pT; rw [dsc_fderiv_per hu hs]
  have pp := perS a hper
  have pq := perT a hper
  have ph : ∀ s > 0, ∀ t, h (s, t + 1) = h (s, t) := fun s hs t => by
    simp only [hh]; rw [perS p pp s hs, perT q pq s hs]
  have ii : ∀ (u : ℝ × ℝ → ℝ), ContinuousOn u Ω → ∀ s > 0, ∀ x y : ℝ,
      IntervalIntegrable (fun t => u (s, t)) volume x y := fun u hu s hs x y =>
    (cont_slice hu hs).intervalIntegrable _ _
  have hshift : ∀ (u : ℝ × ℝ → ℝ), (∀ s > 0, ∀ t, u (s, t + 1) = u (s, t)) → ∀ s > 0, ∀ t : ℝ,
      ∫ τ in t..(t + 1), u (s, τ) = ∫ τ in (0:ℝ)..1, u (s, τ) := fun u hu s hs t => by
    have := (show Function.Periodic (fun τ => u (s, τ)) 1 from
      fun τ => hu s hs τ).intervalIntegral_add_eq t 0
    simpa using this
  have hbdint : ∀ (u : ℝ × ℝ → ℝ) (s : ℝ) (R : ℝ), (∀ t, |u (s, t)| ≤ R) →
      |∫ t in (0:ℝ)..1, u (s, t)| ≤ R := fun u s R hu => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t => u (s, t)) (C := R) (fun t _ => hu t)
    simpa using this
  -- step 1: the mean
  set I : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..1, h (s, t) with hI
  set F : ℝ → ℝ := fun s => -T - ∫ t in (0:ℝ)..1, p (s, t) with hF
  have hFd : ∀ s > 0, HasDerivAt F (-I s) s := by
    intro s hs
    have h1 := param_deriv p (pS p) sp.cont sp.dS.cont (fun σ t hσ => sp.hasDerivAt_s hσ) hs
    refine (h1.const_sub (-T)).congr_deriv ?_
    have h2 : ∫ t in (0:ℝ)..1, pT q (s, t) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => sq.hasDerivAt_t hs)
        (ii _ sq.dT.cont s hs 0 1)]
      have h3 : q (s, 0 + 1) = q (s, 0) := pq s hs 0
      rw [zero_add] at h3
      exact sub_eq_zero.2 h3
    simp only [hI, hh]
    rw [intervalIntegral.integral_add (ii _ sp.dS.cont s hs 0 1) (ii _ sq.dT.cont s hs 0 1), h2,
      add_zero]
  have hFI : ∀ s > 0, 64 * μ * |F s| ≤ I s := by
    intro s hs
    have h1 : |F s| ≤ C * I s := by
      refine le_trans (le_of_eq ?_) (hmean s hs)
      rw [← abs_neg]; congr 1; simp only [hF]; ring
    rw [hμC, div_mul_eq_mul_div, one_mul, div_le_iff₀ hC0]; linarith
  have hFM : ∀ s > 0, |F s| ≤ M := by
    intro s hs
    have h1 := hbdint p s B (fun t => bp _ (mem_Ω hs))
    simp only [hF, hM]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]; linarith
  have hF0 : ∀ s > 0, 0 ≤ F s := by
    intro s hs
    have h1 := dsc_growth (fun s => -F s) (fun s => I s) (64 * μ) 0 0 M (by positivity) le_rfl
      le_rfl (fun s hs => (hFd s hs).neg.congr_deriv (neg_neg _)) (fun s hs => by
        have := hFI s hs
        have h2 := neg_le_abs (F s)
        have h3 : 64 * μ * -F s ≤ 64 * μ * |F s| := mul_le_mul_of_nonneg_left h2 (by positivity)
        simp only [zero_mul, sub_zero]; linarith)
      (fun s hs => (neg_le_abs _).trans (hFM s hs)) s hs
    simp only [zero_div, zero_mul] at h1; linarith
  have hFe : ∀ s > 0, |F s| ≤ M * Real.exp (-(μ * s)) ^ 64 := by
    intro s hs
    have hanti : ∀ s > 0, F s ≤ M * Real.exp (-(64 * μ * s)) := by
      intro s hs
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc : Continuous fun r : ℝ => M * Real.exp (-(r * s)) := by fun_prop
      have hev := (hc.tendsto (64 * μ)).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
      obtain ⟨r, hr1, hr2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT (show (0:ℝ) < 64 * μ by positivity))).exists
      have h1 := dsc_decay F (fun s => -I s) (64 * μ) r 0 M hr2.1.le hr2.2 le_rfl hM0 hFd
        (fun s hs => by
          have := hFI s hs
          rw [abs_of_nonneg (hF0 s hs)] at this
          simp only [zero_mul, add_zero]; linarith)
        (fun s hs => (le_abs_self _).trans (hFM s hs)) s hs
      simp only [zero_div, add_zero] at h1
      exact h1.trans hr1.le
    rw [hXp, abs_of_nonneg (hF0 s hs)]
    exact_mod_cast hanti s hs
  have mono : ∀ {s u : ℝ}, s ≤ u → ∀ j : ℕ, Real.exp (-(μ * u)) ^ j ≤ Real.exp (-(μ * s)) ^ j :=
    fun {s u} hsu j => pow_le_pow_left₀ (hX0 u).le (Real.exp_le_exp.2 (by nlinarith)) j
  have pow1 : ∀ s > 0, ∀ j : ℕ, 0 < Real.exp (-(μ * s)) ^ j ∧ Real.exp (-(μ * s)) ^ j ≤ 1 :=
    fun s hs j => ⟨pow_pos (hX0 s) j, pow_le_one₀ (hX0 s).le (hX1 s hs)⟩
  have lip : ∀ (g g' : ℝ → ℝ) (s R : ℝ), (∀ u ∈ Icc s (s + 1), HasDerivAt g (g' u) u) →
      (∀ u ∈ Icc s (s + 1), |g' u| ≤ R) → ∀ u ∈ Icc s (s + 1), |g u - g s| ≤ R * (u - s) := by
    intro g g' s R hg hg' u hu
    exact norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g') (C := R)
      (fun x hx => (hg x hx).hasDerivWithinAt) (fun x hx => hg' x (Ico_subset_Icc_self hx)) u hu
  -- step 2
  have hId : ∀ s > 0, HasDerivAt I (∫ t in (0:ℝ)..1, pS h (s, t)) s := fun s hs =>
    param_deriv h (pS h) sh.cont sh.dS.cont (fun σ t hσ => sh.hasDerivAt_s hσ) hs
  have hIe : ∀ s > 0, I s ≤ c₂ * Real.exp (-(μ * s)) ^ 32 := by
    intro s hs
    have h1 := dsc_landau F (fun s => -I s) s M (2 * B) (Real.exp (-(μ * s)) ^ 32)
      (pow1 s hs 32).1 (pow1 s hs 32).2 (by positivity) (fun u hu => hFd u (hs.trans_le hu.1))
      (fun u hu => by
        rw [← pow_mul]
        exact (hFe u (hs.trans_le hu.1)).trans (mul_le_mul_of_nonneg_left (mono hu.1 64) hM0))
      (lip (fun s => -I s) _ s (2 * B) (fun u hu => (hId u (hs.trans_le hu.1)).neg) (fun u hu => by
        rw [abs_neg]
        exact hbdint (pS h) u _ fun t => bhs _ (mem_Ω (hs.trans_le hu.1))))
    rw [abs_neg] at h1
    exact (le_abs_self _).trans h1
  -- from slice integrals to pointwise bounds
  have pw : ∀ (g : ℝ × ℝ → ℝ), Sm g → (∀ s > 0, ∀ t, g (s, t + 1) = g (s, t)) →
      (∀ z ∈ Ω, 0 ≤ g z) → ∀ (s : ℝ), 0 < s → ∀ (R L X : ℝ), 0 < X → X ≤ 1 → 0 ≤ L →
      (∀ t, |pT g (s, t)| ≤ L) → (∫ t in (0:ℝ)..1, g (s, t)) ≤ R * X ^ 2 →
      ∀ t, g (s, t) ≤ (2 * R + L) * X := by
    intro g sg pg g0 s hs R L X hX hX1 hL hgL hgR t
    refine (le_abs_self _).trans ?_
    have hc := cont_slice sg.cont hs
    refine dsc_landau (fun u => ∫ τ in t..u, g (s, τ)) (fun u => g (s, u)) t R L X hX hX1 hL
      (fun u _ => intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt) (fun u hu => ?_)
      (lip _ (fun u => pT g (s, u)) t L (fun u _ => sg.hasDerivAt_t hs) fun u _ => hgL u)
    have h1 : 0 ≤ ∫ τ in t..u, g (s, τ) :=
      intervalIntegral.integral_nonneg hu.1 fun τ _ => g0 _ (mem_Ω hs)
    have h2 : 0 ≤ ∫ τ in u..(t + 1), g (s, τ) :=
      intervalIntegral.integral_nonneg hu.2 fun τ _ => g0 _ (mem_Ω hs)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) t u) (hc.intervalIntegrable u (t + 1))
    rw [hshift g pg s hs t] at h3
    rw [abs_of_nonneg h1]; linarith
  -- step 3
  have hhe : ∀ s > 0, ∀ t, h (s, t) ≤ c₃ * Real.exp (-(μ * s)) ^ 16 := by
    intro s hs
    refine pw h sh ph hnn s hs c₂ (2 * B) _ (pow1 s hs 16).1 (pow1 s hs 16).2 (by positivity)
      (fun t => bht _ (mem_Ω hs)) ?_
    rw [← pow_mul]; exact hIe s hs
  -- step 4
  set G : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..1, q (s, t) ^ 2 with hG
  set G₁ : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..1, 2 * (q (s, t) * pS q (s, t)) with hG₁
  have hGd : ∀ s > 0, HasDerivAt G (G₁ s) s := fun s hs =>
    param_deriv (fun z => q z ^ 2) (fun z => 2 * (q z * pS q z)) (sq.cont.pow 2)
      (continuousOn_const.mul (sq.cont.mul sq.dS.cont))
      (fun σ t hσ => ((sq.hasDerivAt_s hσ).pow 2).congr_deriv (by simp; ring)) hs
  have hG1d : ∀ s > 0, HasDerivAt G₁
      (∫ t in (0:ℝ)..1, 2 * (pS q (s, t) * pS q (s, t) + q (s, t) * pS (pS q) (s, t))) s :=
    fun s hs => param_deriv (fun z => 2 * (q z * pS q z))
      (fun z => 2 * (pS q z * pS q z + q z * pS (pS q) z))
      (continuousOn_const.mul (sq.cont.mul sq.dS.cont))
      (continuousOn_const.mul ((sq.dS.cont.mul sq.dS.cont).add (sq.cont.mul sq.dS.dS.cont)))
      (fun σ t hσ => ((sq.hasDerivAt_s hσ).mul (sq.dS.hasDerivAt_s hσ)).const_mul 2) hs
  have hqss : ∀ z ∈ Ω, pS (pS q) z = pT h z - pT (pT q) z := by
    intro z hz
    rw [addT z hz, add_sub_cancel_right, ← (dsc_pS_pT sp hz).2.2]
    have hev : pS q =ᶠ[𝓝 z] pT p := by
      filter_upwards [isOpen_Ω.mem_nhds hz] with y hy using (dsc_pS_pT ha hy).2.2
    show fderiv ℝ (pS q) z (1, 0) = fderiv ℝ (pT p) z (1, 0)
    rw [hev.fderiv_eq]
  have hGineq : ∀ s > 0, G s - c₃ ^ 2 * Real.exp (-(32 * μ * s)) ≤
      ∫ t in (0:ℝ)..1, 2 * (pS q (s, t) * pS q (s, t) + q (s, t) * pS (pS q) (s, t)) := by
    intro s hs
    have hm : ∀ t, (s, t) ∈ Ω := fun t => mem_Ω hs
    have cq := cont_slice sq.cont hs
    have cqs := cont_slice sq.dS.cont hs
    have cqt := cont_slice sq.dT.cont hs
    have ch := cont_slice sh.cont hs
    have cht := cont_slice sh.dT.cont hs
    have cqtt := cont_slice sq.dT.dT.cont hs
    have cqss := cont_slice sq.dS.dS.cont hs
    have cA : Continuous fun t => pT q (s, t) * (h (s, t) - pT q (s, t)) +
        q (s, t) * (pT h (s, t) - pT (pT q) (s, t)) :=
      (cqt.mul (ch.sub cqt)).add (cq.mul (cht.sub cqtt))
    have cB : Continuous fun t => 2 * (pS q (s, t) * pS q (s, t) + q (s, t) * pS (pS q) (s, t)) :=
      continuous_const.mul ((cqs.mul cqs).add (cq.mul cqss))
    have e1 : ∫ t in (0:ℝ)..1, (pT q (s, t) * (h (s, t) - pT q (s, t)) +
        q (s, t) * (pT h (s, t) - pT (pT q) (s, t))) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => q (s, t) * (h (s, t) - pT q (s, t)))
        (fun t _ => (sq.hasDerivAt_t hs).mul ((sh.hasDerivAt_t hs).sub (sq.dT.hasDerivAt_t hs)))
        (cA.intervalIntegrable _ _)]
      have a1 : q (s, 0 + 1) = q (s, 0) := pq s hs 0
      have a2 : h (s, 0 + 1) = h (s, 0) := ph s hs 0
      have a3 : pT q (s, 0 + 1) = pT q (s, 0) := perT q pq s hs 0
      rw [zero_add] at a1 a2 a3
      simp only [a1, a2, a3, sub_self]
    obtain ⟨t₀, ht₀, hz⟩ := exists_hasDerivAt_eq_zero (f := fun t => a (s, t))
      (f' := fun t => q (s, t)) zero_lt_one (cont_slice ha.cont hs).continuousOn
      (by have := hper s hs 0; rw [zero_add] at this; exact this.symm)
      (fun t _ => ha.hasDerivAt_t hs)
    have e2 := dsc_poincare (fun t => q (s, t)) (fun t => pT q (s, t))
      (fun t => sq.hasDerivAt_t hs) cqt t₀ (Ioo_subset_Icc_self ht₀) hz
    have e3 : (∫ t in (0:ℝ)..1, h (s, t) ^ 2) ≤ c₃ ^ 2 * Real.exp (-(32 * μ * s)) := by
      refine (le_abs_self _).trans (hbdint (fun z => h z ^ 2) s _ fun t => ?_)
      have h1 : h (s, t) ^ 2 ≤ (c₃ * Real.exp (-(μ * s)) ^ 16) ^ 2 :=
        pow_le_pow_left₀ (hnn _ (hm t)) (hhe s hs t) 2
      rw [mul_pow, ← pow_mul, hXp] at h1
      rw [abs_of_nonneg (by positivity)]
      refine h1.trans (le_of_eq ?_)
      norm_num
    have e4 : (∫ t in (0:ℝ)..1, (pT q (s, t) ^ 2 - h (s, t) ^ 2)) ≤
        ∫ t in (0:ℝ)..1, (2 * (pS q (s, t) * pS q (s, t) + q (s, t) * pS (pS q) (s, t)) -
          2 * (pT q (s, t) * (h (s, t) - pT q (s, t)) +
            q (s, t) * (pT h (s, t) - pT (pT q) (s, t)))) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (((cqt.pow 2).sub (ch.pow 2)).intervalIntegrable _ _)
        ((cB.sub (continuous_const.mul cA)).intervalIntegrable _ _) fun t _ => ?_
      rw [hqss _ (hm t)]
      nlinarith [sq_nonneg (pS q (s, t)), sq_nonneg (pT q (s, t) - h (s, t))]
    have i1 := intervalIntegral.integral_sub ((cqt.pow 2).intervalIntegrable (μ := volume) 0 1)
      ((ch.pow 2).intervalIntegrable 0 1)
    have i2 := intervalIntegral.integral_sub (cB.intervalIntegrable (μ := volume) 0 1)
      (((continuous_const (y := (2:ℝ))).mul cA).intervalIntegrable 0 1)
    have i3 : ∫ t in (0:ℝ)..1, 2 * (pT q (s, t) * (h (s, t) - pT q (s, t)) +
            q (s, t) * (pT h (s, t) - pT (pT q) (s, t))) = 0 := by
      rw [intervalIntegral.integral_const_mul, e1, mul_zero]
    have e5 : (∫ t in (0:ℝ)..1, pT q (s, t) ^ 2) - ∫ t in (0:ℝ)..1, h (s, t) ^ 2 ≤
        (∫ t in (0:ℝ)..1, 2 * (pS q (s, t) * pS q (s, t) + q (s, t) * pS (pS q) (s, t))) -
        ∫ t in (0:ℝ)..1, 2 * (pT q (s, t) * (h (s, t) - pT q (s, t)) +
            q (s, t) * (pT h (s, t) - pT (pT q) (s, t))) := i1.symm.le.trans (e4.trans i2.le)
    rw [i3, sub_zero] at e5
    have e6 : G s = ∫ t in (0:ℝ)..1, q (s, t) ^ 2 := rfl
    rw [e6]; linarith
  have hGB : ∀ s > 0, G s ≤ B ^ 2 := fun s hs => (le_abs_self _).trans
    (hbdint (fun z => q z ^ 2) s _ fun t => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (bq _ (mem_Ω hs)) 2)
  have hG1B : ∀ s > 0, G₁ s ≤ 2 * B ^ 2 := fun s hs => (le_abs_self _).trans
    (hbdint (fun z => 2 * (q z * pS q z)) s _ fun t => by
      rw [abs_mul, abs_mul, abs_two, pow_two]
      have := mul_le_mul (bq _ (mem_Ω (t := t) hs)) (bqs _ (mem_Ω (t := t) hs)) (abs_nonneg _) hB
      linarith)
  have hsum : ∀ s > 0, G₁ s + G s ≤ c₃ ^ 2 * Real.exp (-(32 * μ * s)) := by
    intro s hs
    have h1 := dsc_growth (fun s => G₁ s + G s) (fun s => (∫ t in (0:ℝ)..1,
        2 * (pS q (s, t) * pS q (s, t) + q (s, t) * pS (pS q) (s, t))) + G₁ s) 1 (32 * μ)
      (c₃ ^ 2) (2 * B ^ 2 + B ^ 2) one_pos (by positivity) (sq_nonneg _)
      (fun s hs => (hG1d s hs).add (hGd s hs)) (fun s hs => by
        have := hGineq s hs; simp only [one_mul]; linarith)
      (fun s hs => add_le_add (hG1B s hs) (hGB s hs)) s hs
    simpa using h1
  have hGe : ∀ s > 0, G s ≤ c₄ * Real.exp (-(μ * s)) ^ 32 := by
    intro s hs
    have h1 := dsc_decay G G₁ 1 (32 * μ) (c₃ ^ 2) (B ^ 2) (by positivity) (by linarith)
      (sq_nonneg _) (sq_nonneg _) hGd (fun s hs => by have := hsum s hs; linarith) hGB s hs
    rw [hXp]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h2 : c₃ ^ 2 / (1 - 32 * μ) ≤ 2 * c₃ ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg c₃]
    rw [hc₄]; linarith
  -- step 5
  have hq2 : ∀ s > 0, ∀ t, q (s, t) ^ 2 ≤ c₅ * Real.exp (-(μ * s)) ^ 16 := by
    intro s hs
    have hpT : ∀ z ∈ Ω, pT (fun z => q z ^ 2) z = 2 * (q z * pT q z) := by
      intro z hz
      have h1 := ((sq.diffAt hz).hasFDerivAt.pow 2).fderiv
      show fderiv ℝ (fun z => q z ^ 2) z (0, 1) = 2 * (q z * fderiv ℝ q z (0, 1))
      rw [h1]; simp; ring
    refine pw (fun z => q z ^ 2) (sq.pow 2) (fun s hs t => congrArg (fun x : ℝ => x ^ 2) (pq s hs t))
      (fun z _ => sq_nonneg _) s hs c₄ (2 * B ^ 2) _ (pow1 s hs 16).1 (pow1 s hs 16).2
      (by positivity) (fun t => ?_) ?_
    · rw [hpT _ (mem_Ω hs), abs_mul, abs_mul, abs_two, pow_two]
      have := mul_le_mul (bq _ (mem_Ω (t := t) hs)) (bqt _ (mem_Ω (t := t) hs)) (abs_nonneg _) hB
      linarith
    · rw [← pow_mul]; exact hGe s hs
  have hqe : ∀ s > 0, ∀ t, |q (s, t)| ≤ (1 + c₅) * Real.exp (-(μ * s)) ^ 8 := by
    intro s hs t
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (hq2 s hs t).trans ?_
    rw [mul_pow, ← pow_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  -- step 6
  have hqse : ∀ s > 0, ∀ t, |pS q (s, t)| ≤ c₇ * Real.exp (-(μ * s)) ^ 4 := by
    intro s hs t
    refine dsc_landau (fun u => q (u, t)) (fun u => pS q (u, t)) s (1 + c₅) B _
      (pow1 s hs 4).1 (pow1 s hs 4).2 hB (fun u hu => sq.hasDerivAt_s (hs.trans_le hu.1))
      (fun u hu => ?_) (lip _ (fun u => pS (pS q) (u, t)) s B
        (fun u hu => sq.dS.hasDerivAt_s (hs.trans_le hu.1))
        (fun u hu => bqss _ (mem_Ω (hs.trans_le hu.1))))
    rw [← pow_mul]
    exact (hqe u (hs.trans_le hu.1) t).trans
      (mul_le_mul_of_nonneg_left (mono hu.1 8) (by positivity))
  -- step 7
  have hpe : ∀ s > 0, ∀ t, |p (s, t) + T| ≤ (c₇ + M) * Real.exp (-(μ * s)) ^ 4 := by
    intro s hs t
    have hY : 0 ≤ c₇ * Real.exp (-(μ * s)) ^ 4 := by have := (pow1 s hs 4).1; positivity
    have h1 : ∀ τ ∈ Icc t (t + 1), |p (s, τ) - p (s, t)| ≤ c₇ * Real.exp (-(μ * s)) ^ 4 := by
      intro τ hτ
      refine (lip (fun τ => p (s, τ)) (fun τ => pT p (s, τ)) t (c₇ * Real.exp (-(μ * s)) ^ 4)
        (fun u _ => sp.hasDerivAt_t hs) (fun u _ => ?_) τ hτ).trans ?_
      · rw [← (dsc_pS_pT ha (mem_Ω hs)).2.2]; exact hqse s hs u
      · exact mul_le_of_le_one_right hY (by linarith [hτ.2])
    have h2 : |(∫ τ in (0:ℝ)..1, p (s, τ)) - p (s, t)| ≤ c₇ * Real.exp (-(μ * s)) ^ 4 := by
      rw [← hshift p pp s hs t]
      have e : (∫ τ in t..(t + 1), p (s, τ)) - p (s, t) =
          ∫ τ in t..(t + 1), (p (s, τ) - p (s, t)) := by
        rw [intervalIntegral.integral_sub (ii p sp.cont s hs _ _) intervalIntegrable_const]
        simp
      rw [e]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + 1)
        (f := fun τ => p (s, τ) - p (s, t)) (C := c₇ * Real.exp (-(μ * s)) ^ 4) (fun τ hτ => by
          rw [uIoc_of_le (by linarith)] at hτ
          exact h1 τ (Ioc_subset_Icc_self hτ))
      simpa using this
    have h3 := hFe s hs
    have h4 : Real.exp (-(μ * s)) ^ 64 ≤ Real.exp (-(μ * s)) ^ 4 :=
      pow_le_pow_of_le_one (hX0 s).le (hX1 s hs) (by norm_num)
    have h5 : p (s, t) + T = -F s - ((∫ τ in (0:ℝ)..1, p (s, τ)) - p (s, t)) := by
      simp only [hF]; ring
    rw [h5]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have h6 := mul_le_mul_of_nonneg_left h4 hM0
    rw [add_mul]; linarith
  intro s hs t
  have hw : ∀ j : ℕ, 1 ≤ j → Real.exp (-(μ * s)) ^ j ≤ Real.exp (-(μ * s)) := fun j hj => by
    simpa using pow_le_pow_of_le_one (hX0 s).le (hX1 s hs) hj
  have hXs := hX0 s
  refine ⟨?_, ?_, ?_⟩
  · refine (hpe s hs t).trans (mul_le_mul ?_ (hw 4 (by norm_num)) (by positivity) (by positivity))
    linarith
  · refine (hqe s hs t).trans (mul_le_mul ?_ (hw 8 (by norm_num)) (by positivity) (by positivity))
    linarith
  · refine (hhe s hs t).trans (mul_le_mul ?_ (hw 16 (by norm_num)) (by positivity) (by positivity))
    linarith

theorem exists_uniform_expDecay_fderiv_of_laplacian_nonneg_aux (T B C : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, ∀ (s₀ : ℝ) (a : ℝ × ℝ → ℝ),
      ContDiffOn ℝ ∞ a (Ioi s₀ ×ˢ univ) →
      (∀ s > s₀, ∀ t : ℝ, a (s, t + 1) = a (s, t) ∧
        (∀ k ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ k a (s, t)‖ ≤ B) ∧
        0 ≤ fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1)) →
      (∀ s > s₀, |(∫ t in (0:ℝ)..1, fderiv ℝ a (s, t) (1, 0)) + T| ≤
        C * ∫ t in (0:ℝ)..1, (fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1))) →
      ∀ s > s₀, ∀ t : ℝ,
        |fderiv ℝ a (s, t) (1, 0) + T| ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        |fderiv ℝ a (s, t) (0, 1)| ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1) ≤ K * Real.exp (-(μ * (s - s₀))) := by
  obtain ⟨K, hK⟩ := dsc_main T (max B 0) (max C 1) (le_max_right _ _) (le_max_right _ _)
  have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (64 * max C 1), by positivity, K, ?_⟩
  intro s₀ a ha hap hmean s hs t
  set b : ℝ × ℝ → ℝ := fun z => a (z + (s₀, 0)) with hb
  have hsh : ∀ z : ℝ × ℝ, z ∈ Ω → z.1 + s₀ > s₀ := fun z hz => by
    have : 0 < z.1 := hz.1
    linarith
  have hadd : ∀ z : ℝ × ℝ, z + (s₀, 0) = (z.1 + s₀, z.2) := fun z => by ext <;> simp
  have sb : Sm b := ha.comp (by fun_prop) fun z hz => by
    rw [hadd]; exact ⟨hsh z hz, mem_univ _⟩
  have f1 : fderiv ℝ b = fun z => fderiv ℝ a (z + (s₀, 0)) := by
    funext z; exact fderiv_comp_add_right _
  have f2 : ∀ z, fderiv ℝ (fderiv ℝ b) z = fderiv ℝ (fderiv ℝ a) (z + (s₀, 0)) := fun z => by
    rw [f1]; exact fderiv_comp_add_right _
  have lap : ∀ z ∈ Ω, pS (pS b) z + pT (pT b) z =
      fderiv ℝ (fderiv ℝ a) (z.1 + s₀, z.2) (1, 0) (1, 0) +
        fderiv ℝ (fderiv ℝ a) (z.1 + s₀, z.2) (0, 1) (0, 1) := fun z hz => by
    rw [(dsc_pS_pT sb hz).1, (dsc_pS_pT sb hz).2.1, f2, hadd]
  have h := hK b sb
    (fun σ hσ τ => by
      simp only [hb, hadd]; exact (hap _ (by linarith) _).1)
    (fun z hz k hk => by
      rw [hb, iteratedFDeriv_comp_add_right, hadd]
      exact ((hap _ (hsh z hz) _).2.1 k hk).trans (le_max_left _ _))
    (fun z hz => by rw [lap z hz]; exact (hap _ (hsh z hz) _).2.2)
    (fun σ hσ => by
      have h1 := hmean (σ + s₀) (by linarith)
      have e1 : (fun τ => pS (pS b) (σ, τ) + pT (pT b) (σ, τ)) = fun τ =>
          fderiv ℝ (fderiv ℝ a) (σ + s₀, τ) (1, 0) (1, 0) +
            fderiv ℝ (fderiv ℝ a) (σ + s₀, τ) (0, 1) (0, 1) := by
        funext τ; exact lap _ (mem_Ω hσ)
      have e2 : (fun τ => pS b (σ, τ)) = fun τ => fderiv ℝ a (σ + s₀, τ) (1, 0) := by
        funext τ; simp only [pS, f1, hadd]
      rw [e1, e2]
      refine h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      exact intervalIntegral.integral_nonneg zero_le_one fun τ _ =>
        (hap _ (by linarith) _).2.2)
    (s - s₀) (by linarith) t
  have hΩ : (s - s₀, t) ∈ Ω := mem_Ω (by linarith)
  rw [lap _ hΩ] at h
  simp only [pS, pT, f1, hadd, sub_add_cancel] at h
  exact h

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Set
open scoped ContDiff

theorem solution (T B C : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, ∀ (s₀ : ℝ) (a : ℝ × ℝ → ℝ),
      ContDiffOn ℝ ∞ a (Ioi s₀ ×ˢ univ) →
      (∀ s > s₀, ∀ t : ℝ, a (s, t + 1) = a (s, t) ∧
        (∀ k ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ k a (s, t)‖ ≤ B) ∧
        0 ≤ fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1)) →
      (∀ s > s₀, |(∫ t in (0:ℝ)..1, fderiv ℝ a (s, t) (1, 0)) + T| ≤
        C * ∫ t in (0:ℝ)..1, (fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1))) →
      ∀ s > s₀, ∀ t : ℝ,
        |fderiv ℝ a (s, t) (1, 0) + T| ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        |fderiv ℝ a (s, t) (0, 1)| ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1) ≤ K * Real.exp (-(μ * (s - s₀))) :=
  FiniteEnergyPlane.exists_uniform_expDecay_fderiv_of_laplacian_nonneg_aux T B C
