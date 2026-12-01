-- Prove2me | solution 1 for GrossWilsonK3.prop_2_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @sideart314
-- created : 2026-12-01T04:28:39.396159+00:00
-- url     : https://prove2.me/submissions/b176cc77-95e9-4f20-bfcb-54479e8f0be7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ea.hex_89.Def_GrossWilsonK3_CanonicalCoords
import Theorems.hex_b9.hex_39.Thm_GrossWilsonK3_harnack_E3
import Theorems.hex_b3.hex_96.Thm_GrossWilsonK3_gibbonsHawking

open Filter Topology Metric Set

namespace GrossWilsonK3.P28

/-- The point `(y₁, y₂, s)` of `ℝ³`. -/
noncomputable def pt (y : ℂ) (s : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y.re, y.im, s]

lemma dist_pt (y z : ℂ) (s t : ℝ) :
    dist (pt y s) (pt z t) = Real.sqrt ((y.re - z.re) ^ 2 + (y.im - z.im) ^ 2 + (s - t) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_three, Real.dist_eq, sq_abs]

lemma dist_pt_same (y : ℂ) (s t : ℝ) : dist (pt y s) (pt y t) = |s - t| := by
  rw [dist_pt]; simp [Real.sqrt_sq_eq_abs]

lemma norm_eq_sqrt (y : ℂ) : ‖y‖ = Real.sqrt (y.re ^ 2 + y.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; congr 1; ring

lemma dist_pt_le (y z : ℂ) (s t : ℝ) : dist (pt y s) (pt z t) ≤ ‖y - z‖ + |s - t| := by
  rw [dist_pt, norm_eq_sqrt]
  simp only [Complex.sub_re, Complex.sub_im]
  set a := (y.re - z.re) ^ 2 + (y.im - z.im) ^ 2
  have ha : 0 ≤ a := by positivity
  calc Real.sqrt (a + (s - t) ^ 2) ≤ Real.sqrt ((Real.sqrt a + |s - t|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt ha, sq_abs (s - t), mul_nonneg (Real.sqrt_nonneg a) (abs_nonneg (s - t))]
    _ = Real.sqrt a + |s - t| := Real.sqrt_sq (by positivity)

/-- The slab `B × ℝ`. -/
def slab (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 0 ^ 2 + q 1 ^ 2 < R ^ 2}

lemma pt_mem_slab {R : ℝ} {y : ℂ} (hy : y ∈ ball (0 : ℂ) R) (s : ℝ) : pt y s ∈ slab R := by
  have h : ‖y‖ < R := by simpa using hy
  have h0 : 0 ≤ ‖y‖ := norm_nonneg _
  show y.re ^ 2 + y.im ^ 2 < R ^ 2
  have : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by rw [norm_eq_sqrt, Real.sq_sqrt (by positivity)]
  nlinarith

/-- A ball around a point over `y₀` of radius `R - |y₀|` lies in the slab. -/
lemma ball_sub_slab {R : ℝ} {y₀ : ℂ} (t : ℝ) :
    ball (pt y₀ t) (R - ‖y₀‖) ⊆ slab R := by
  intro q hq
  rw [mem_ball] at hq
  set z : ℂ := ⟨q 0, q 1⟩
  have hqz : q = pt z (q 2) := by
    ext i; fin_cases i <;> rfl
  rw [hqz] at hq
  have h1 : ‖z - y₀‖ ≤ dist (pt z (q 2)) (pt y₀ t) := by
    rw [dist_pt, norm_eq_sqrt]
    simp only [Complex.sub_re, Complex.sub_im]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q 2 - t)])
  have h2 : ‖z‖ < R := by
    have := norm_le_norm_add_norm_sub' z y₀
    have h3 : ‖z‖ ≤ ‖y₀‖ + ‖z - y₀‖ := by
      calc ‖z‖ = ‖y₀ + (z - y₀)‖ := by ring_nf
        _ ≤ ‖y₀‖ + ‖z - y₀‖ := norm_add_le _ _
    linarith
  show z.re ^ 2 + z.im ^ 2 < R ^ 2
  have : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [norm_eq_sqrt, Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg z]

/-- The data produced by the Gibbons–Hawking lemma, and its consequences. -/
structure GH (R ε : ℝ) (τ : ℂ → ℂ) (W : C2 → ℝ) (u : C2 → ℝ)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  harm : InnerProductSpace.HarmonicOnNhd V (slab R)
  pos : ∀ q ∈ slab R, 0 < V q
  per : ∀ y ∈ ball (0 : ℂ) R, ∀ s : ℝ, V (pt y (s + ε)) = V (pt y s)
  wv : ∀ p ∈ tubeOver R, W p * V (pt p.2 (u p)) = 1
  avg : ∀ y ∈ ball (0 : ℂ) R, ∫ s in (0 : ℝ)..ε, V (pt y s) = (τ y).im

variable {R ε : ℝ} {τ : ℂ → ℂ} {W : C2 → ℝ} {u : C2 → ℝ} {V : EuclideanSpace ℝ (Fin 3) → ℝ}

lemma GH.per_int (h : GH R ε τ W u V) {y : ℂ} (hy : y ∈ ball (0 : ℂ) R) (s : ℝ) (n : ℤ) :
    V (pt y (s + n * ε)) = V (pt y s) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show s + ((k : ℤ) + 1 : ℤ) * ε = (s + (k : ℤ) * ε) + ε by push_cast; ring, h.per y hy, ih]
  | pred k ih =>
    rw [← ih, show s + (-(k : ℤ) : ℤ) * ε = (s + (-(k : ℤ) - 1 : ℤ) * ε) + ε by push_cast; ring,
      h.per y hy]

lemma GH.eps_pos (h : GH R ε τ W u V) (hτim : ∀ y ∈ ball (0 : ℂ) R, 0 < (τ y).im)
    (hR : 0 < R) : 0 < ε := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  by_contra hle
  push Not at hle
  have := h.avg 0 h0
  rw [intervalIntegral.integral_symm] at this
  have hnn : 0 ≤ ∫ s in ε..0, V (pt 0 s) :=
    intervalIntegral.integral_nonneg hle fun s _ => (h.pos _ (pt_mem_slab h0 s)).le
  have := hτim 0 h0
  linarith

lemma GH.continuous_line (h : GH R ε τ W u V) {y : ℂ} (hy : y ∈ ball (0 : ℂ) R) :
    Continuous fun s => V (pt y s) := by
  have hc : ContinuousOn V (slab R) := h.harm.continuousOn
  refine hc.comp_continuous (by unfold pt; fun_prop) fun s => pt_mem_slab hy s

/-- Each fibre has a point where `V` takes its average value `Im τ(y)/ε`. -/
lemma GH.exists_avg (h : GH R ε τ W u V) (hε : 0 < ε) {y : ℂ} (hy : y ∈ ball (0 : ℂ) R) :
    ∃ t : ℝ, V (pt y t) = (τ y).im / ε := by
  set g := fun s => V (pt y s)
  have hg : Continuous g := h.continuous_line hy
  obtain ⟨smin, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hε.le) hg.continuousOn
  obtain ⟨smax, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hε.le) hg.continuousOn
  have havg := h.avg y hy
  have hlo : g smin * ε ≤ (τ y).im := by
    rw [← havg]
    have := intervalIntegral.integral_mono_on hε.le (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hg.intervalIntegrable 0 ε) fun s hs => hmin hs
    simpa [mul_comm] using this
  have hhi : (τ y).im ≤ g smax * ε := by
    rw [← havg]
    have := intervalIntegral.integral_mono_on hε.le (hg.intervalIntegrable 0 ε)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) fun s hs => hmax hs
    simpa [mul_comm] using this
  have hA1 : g smin ≤ (τ y).im / ε := by rw [le_div_iff₀ hε]; exact hlo
  have hA2 : (τ y).im / ε ≤ g smax := by rw [div_le_iff₀ hε]; exact hhi
  have hivt := intermediate_value_uIcc (a := smin) (b := smax) hg.continuousOn
  obtain ⟨t, -, ht⟩ := hivt (Set.mem_uIcc.2 (Or.inl ⟨hA1, hA2⟩))
  exact ⟨t, ht⟩

/-- Every value of `V` on a fibre is attained in a window `[t, t + ε)`. -/
lemma GH.window (h : GH R ε τ W u V) (hε : 0 < ε) {y : ℂ} (hy : y ∈ ball (0 : ℂ) R) (s t : ℝ) :
    ∃ s' : ℝ, V (pt y s') = V (pt y s) ∧ |s' - t| < ε := by
  set n : ℤ := ⌈(t - s) / ε⌉
  have h1 : (t - s) / ε ≤ n := Int.le_ceil _
  have h2 : (n : ℝ) < (t - s) / ε + 1 := Int.ceil_lt_add_one _
  refine ⟨s + n * ε, h.per_int hy s n, ?_⟩
  rw [div_le_iff₀ hε] at h1
  have h3 : ((n : ℝ) - 1) * ε < t - s := (lt_div_iff₀ hε).1 (by linarith)
  have h4 : (n : ℝ) * ε < t - s + ε := by nlinarith [h3]
  rw [abs_lt]
  constructor <;> linarith

end GrossWilsonK3.P28

open GrossWilsonK3 GrossWilsonK3.P28 in
/-- Gross–Wilson, Proposition 2.8, reduced to Harnack's inequality in `ℝ³` and the
Gibbons–Hawking coordinates. -/
theorem solution (R R₀ : ℝ) (hR₀ : 0 < R₀) (hR : R₀ < R) (τ : ℂ → ℂ)
    (hτ : DifferentiableOn ℂ τ (Metric.ball 0 R))
    (hτim : ∀ y ∈ Metric.ball (0 : ℂ) R, 0 < (τ y).im)
    (W : ℕ → C2 → ℝ) (b : ℕ → C2 → ℂ) (ε : ℕ → ℝ)
    (hg : ∀ i, IsS1InvRicciFlatCanonical R τ (W i) (b i))
    (hvol : ∀ i, ∀ y ∈ Metric.ball (0 : ℂ) R, canonFibreVolume τ (W i) y = ε i)
    (hε : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn W (fun _ => 0) atTop (tubeOver R₀) ∧
      ∀ y₀ ∈ Metric.ball (0 : ℂ) R,
        TendstoUniformly (fun i (x : ℂ) => (ε i)⁻¹ * W i (x, y₀) * (τ y₀).im) (fun _ => 1)
          atTop := by
  have hRpos : 0 < R := hR₀.trans hR
  have hGH : ∀ i, ∃ u V, GH R (ε i) τ (W i) u V := fun i => by
    obtain ⟨u, V, h1, h2, h3, h4, h5⟩ :=
      gibbonsHawking R hRpos τ hτ hτim (W i) (b i) (hg i) (ε i) (hvol i)
    exact ⟨u, V, ⟨h1, h2, h3, h4, h5⟩⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hRpos
  constructor
  · -- `W_i → 0` uniformly over `B₀`
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    set R₁ := (R₀ + R) / 2
    set κ := R * (R - R₁) / (2 * R) ^ 2
    have hκ : 0 < κ := by
      have : 0 < R - R₁ := by simp only [R₁]; linarith
      positivity
    have hτ0 := hτim 0 h0
    have hev : ∀ᶠ i in atTop, ε i < min (R₁ - R₀) (δ * κ * (τ 0).im) :=
      hε.eventually (gt_mem_nhds (lt_min (by simp only [R₁]; linarith) (by positivity)))
    filter_upwards [hev] with i hi p hp
    obtain ⟨u, V, h⟩ := hGH i
    have hεi := h.eps_pos hτim hRpos
    have hp' : ‖p.2‖ < R₀ := hp
    have hpR : p ∈ tubeOver R := show ‖p.2‖ < R by linarith
    have hyR : p.2 ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 hpR
    obtain ⟨t, ht⟩ := h.exists_avg hεi h0
    obtain ⟨s', hs', hst⟩ := h.window hεi hyR (u p) t
    set c := pt 0 t
    set q := pt p.2 s'
    have hd : dist q c < R₁ := by
      have := dist_pt_le p.2 0 s' t
      rw [sub_zero] at this
      have hi1 : ε i < R₁ - R₀ := lt_of_lt_of_le hi (min_le_left _ _)
      linarith
    have hqball : q ∈ ball c R := mem_ball.2 (by linarith [show R₁ < R by simp only [R₁]; linarith])
    have hball : ball c R ⊆ slab R := by
      have := ball_sub_slab (R := R) (y₀ := 0) t
      simpa using this
    obtain ⟨hlow, -⟩ := harnack_E3 c R hRpos V (h.harm.mono hball)
      (fun x hx => h.pos x (hball hx)) q hqball
    have hd0 := dist_nonneg (x := q) (y := c)
    have hκle : κ ≤ R * (R - dist q c) / (R + dist q c) ^ 2 := by
      have hR1 : R₁ < R := by simp only [R₁]; linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : R - R₁ ≤ R - dist q c := by linarith
      have e2 : (R + dist q c) ^ 2 ≤ (2 * R) ^ 2 := by nlinarith
      have e3 : 0 ≤ R - R₁ := by linarith
      calc R * (R - R₁) * (R + dist q c) ^ 2 ≤ R * (R - R₁) * (2 * R) ^ 2 :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ ≤ R * (R - dist q c) * (2 * R) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left e1 hRpos.le
    have hVc : V c = (τ 0).im / ε i := ht
    have hVq : κ * ((τ 0).im / ε i) ≤ V q := by
      rw [← hVc]
      exact (mul_le_mul_of_nonneg_right hκle (h.pos c (pt_mem_slab h0 t)).le).trans hlow
    have hWp : W i p * V q = 1 := by rw [show q = pt p.2 s' from rfl, hs']; exact h.wv p hpR
    have hVqpos : 0 < V q := h.pos q (hball hqball)
    have hWpos : 0 < W i p := by
      by_contra hc; push Not at hc; nlinarith
    rw [dist_comm, Real.dist_eq, sub_zero, abs_of_pos hWpos]
    have hW : W i p = 1 / V q := by field_simp; linarith
    rw [hW, div_lt_iff₀ hVqpos]
    have hi2 : ε i < δ * κ * (τ 0).im := lt_of_lt_of_le hi (min_le_right _ _)
    have : δ * (κ * ((τ 0).im / ε i)) > 1 := by
      rw [gt_iff_lt, show δ * (κ * ((τ 0).im / ε i)) = δ * κ * (τ 0).im / ε i by ring,
        lt_div_iff₀ hεi]
      linarith
    nlinarith
  · -- on a fixed fibre, `ε⁻¹ W Im τ → 1`
    intro y₀ hy₀
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    have hny : ‖y₀‖ < R := by simpa using hy₀
    set ρ := R - ‖y₀‖
    have hρ : 0 < ρ := by simp only [ρ]; linarith
    set gfun : ℝ → ℝ := fun d => (ρ + d) ^ 2 / (ρ * (ρ - d))
    set Gfun : ℝ → ℝ := fun d => (ρ - d) ^ 2 / (ρ * (ρ + d))
    have hgc : ContinuousAt gfun 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp; exact hρ.ne'
    have hGc : ContinuousAt Gfun 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp; exact hρ.ne'
    have hg0 : gfun 0 = 1 := by
      show (ρ + 0) ^ 2 / (ρ * (ρ - 0)) = 1
      rw [add_zero, sub_zero, div_eq_one_iff_eq (by positivity)]; ring
    have hG0 : Gfun 0 = 1 := by
      show (ρ - 0) ^ 2 / (ρ * (ρ + 0)) = 1
      rw [add_zero, sub_zero, div_eq_one_iff_eq (by positivity)]; ring
    obtain ⟨η₁, hη₁, hη₁'⟩ := Metric.continuousAt_iff.1 hgc δ hδ
    obtain ⟨η₂, hη₂, hη₂'⟩ := Metric.continuousAt_iff.1 hGc δ hδ
    set η := min (min η₁ η₂) ρ
    have hη : 0 < η := lt_min (lt_min hη₁ hη₂) hρ
    filter_upwards [hε.eventually (gt_mem_nhds hη)] with i hi x
    obtain ⟨u, V, h⟩ := hGH i
    have hεi := h.eps_pos hτim hRpos
    have hpR : (x, y₀) ∈ tubeOver R := show ‖y₀‖ < R from hny
    obtain ⟨t, ht⟩ := h.exists_avg hεi hy₀
    obtain ⟨s', hs', hst⟩ := h.window hεi hy₀ (u (x, y₀)) t
    set c := pt y₀ t
    set q := pt y₀ s'
    set d := dist q c
    have hdd : d = |s' - t| := dist_pt_same y₀ s' t
    have hdη : d < η := by rw [hdd]; linarith
    have hdρ : d < ρ := lt_of_lt_of_le hdη (min_le_right _ _)
    have hd0 : 0 ≤ d := dist_nonneg
    have hball : ball c ρ ⊆ slab R := ball_sub_slab t
    have hqball : q ∈ ball c ρ := mem_ball.2 hdρ
    obtain ⟨hlow, hupp⟩ := harnack_E3 c ρ hρ V (h.harm.mono hball)
      (fun z hz => h.pos z (hball hz)) q hqball
    have hVcpos : 0 < V c := h.pos c (hball (mem_ball_self hρ))
    have hVqpos : 0 < V q := h.pos q (hball hqball)
    have hWq : W i (x, y₀) * V q = 1 := by
      rw [show q = pt y₀ s' from rfl, hs']; exact h.wv (x, y₀) hpR
    have hQ : (ε i)⁻¹ * W i (x, y₀) * (τ y₀).im = V c / V q := by
      have hVc : V c = (τ y₀).im / ε i := ht
      rw [hVc]
      have hW : W i (x, y₀) = 1 / V q := by field_simp; linarith
      rw [hW]
      field_simp
    have hd1 : dist d 0 < η₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hd0]
      exact lt_of_lt_of_le hdη ((min_le_left _ _).trans (min_le_left _ _))
    have hd2 : dist d 0 < η₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hd0]
      exact lt_of_lt_of_le hdη ((min_le_left _ _).trans (min_le_right _ _))
    have hgd := hη₁' hd1
    have hGd := hη₂' hd2
    rw [hg0, Real.dist_eq] at hgd
    rw [hG0, Real.dist_eq] at hGd
    have hρd : 0 < ρ - d := by linarith
    -- `G(d) ≤ V c / V q ≤ g(d)`
    have hupper : V c / V q ≤ gfun d := by
      show V c / V q ≤ (ρ + d) ^ 2 / (ρ * (ρ - d))
      rw [div_le_div_iff₀ hVqpos (by positivity)]
      have := hlow
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
      nlinarith
    have hlower : Gfun d ≤ V c / V q := by
      show (ρ - d) ^ 2 / (ρ * (ρ + d)) ≤ V c / V q
      rw [div_le_div_iff₀ (by positivity) hVqpos]
      have := hupp
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
      nlinarith
    rw [hQ, Real.dist_eq, abs_lt]
    rw [abs_lt] at hgd hGd
    constructor <;> linarith [hgd.1, hgd.2, hGd.1, hGd.2]
