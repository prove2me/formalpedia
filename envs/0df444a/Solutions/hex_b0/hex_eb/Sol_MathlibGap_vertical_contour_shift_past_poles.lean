-- Prove2me | solution 1 for MathlibGap.vertical_contour_shift_past_poles
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T18:37:41.522278+00:00
-- url     : https://prove2.me/submissions/74d39e37-703b-42ae-b166-8aae3c27b63a

import Mathlib
import Theorems.hex_f1.hex_e1.Thm_Zeta23_Analytic_residueTheorem_finset

-- vendored from Solutions.Lib.M17.A2
section Solutions_Lib_M17_A2

/-!
A2 (Lindelöf milestone 17): moving a vertical line of integration past finitely many poles.

At each pole `p` the meromorphic `F` splits as `h + a/(z-p) + R` with `h` the terms of order `≥ 2`
(which have an explicit primitive off `p`) and `R` holomorphic at `p`. Subtracting the sum `H` of
all the `h`'s leaves only simple poles, so `Zeta23.Analytic.residueTheorem_finset` evaluates the
rectangle integral of `F - H` over `[c₂, c₁] × [-Y, Y]`, while the rectangle integral of `H` vanishes
(it has a primitive). The same splitting evaluates each circle integral. Letting `Y → ∞`, the
horizontal edges vanish by the majorant `φ`, and the vertical edges converge to the line integrals.
-/

open Complex MeasureTheory Filter Topology Set
open scoped ContDiff Interval

namespace M17A2

/-- Principal part at a pole: off `p`, `F = h + a/(z-p) + R`, where `h` (the terms of order `≥ 2`)
has the primitive `Φ` off `p` and `R` is holomorphic at `p`. -/
lemma principal_part {F : ℂ → ℂ} {p : ℂ} (hF : MeromorphicAt F p) :
    ∃ (a : ℂ) (h Φ R : ℂ → ℂ), (∀ z, z ≠ p → HasDerivAt Φ (h z) z) ∧
      (∀ z, z ≠ p → DifferentiableAt ℂ h z) ∧ DifferentiableAt ℂ R p ∧
      ∀ z, z ≠ p → F z = h z + a / (z - p) + R z := by
  obtain ⟨n, hn⟩ := hF
  set g : ℂ → ℂ := fun z => (z - p) ^ (n + 1) * F z with hg
  have hga : AnalyticAt ℂ g p := by
    have : g = fun z => (z - p) * ((z - p) ^ n • F z) := by
      funext z; simp only [hg, smul_eq_mul]; ring
    rw [this]; exact (analyticAt_id.sub analyticAt_const).mul hn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ g) p hga
  set D : ℕ → ℂ → ℂ := fun k => (fun f => dslope f p)^[k] g with hD
  have hDs : ∀ k, D (k + 1) = dslope (D k) p := fun k => by
    simp only [hD, Function.iterate_succ_apply']
  have hDd : ∀ k, DifferentiableOn ℂ (D k) (Metric.ball p ε) := by
    intro k
    induction k with
    | zero => exact fun z hz => (hball hz).differentiableAt.differentiableWithinAt
    | succ k ih => rw [hDs, Complex.differentiableOn_dslope (Metric.ball_mem_nhds p hε)]; exact ih
  have hexp : ∀ m z, g z = ∑ k ∈ Finset.range m, D k p * (z - p) ^ k + (z - p) ^ m * D m z := by
    intro m z
    induction m with
    | zero => simp [hD]
    | succ m ih =>
      have := sub_smul_dslope (D m) p z
      rw [← hDs, smul_eq_mul] at this
      rw [ih, Finset.sum_range_succ, pow_succ]
      linear_combination -(z - p) ^ m * this
  refine ⟨D n p, fun z => ∑ k ∈ Finset.range n, D k p * (z - p) ^ ((k : ℤ) - (n + 1)),
    fun z => ∑ k ∈ Finset.range n,
      D k p * ((z - p) ^ ((k : ℤ) - n) / (((k : ℤ) - n : ℤ) : ℂ)),
    D (n + 1), ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : z - p ≠ 0 := sub_ne_zero.mpr hz
    apply HasDerivAt.fun_sum
    intro k hk
    have hkn : ((k : ℤ) - n) ≠ 0 := by have := Finset.mem_range.mp hk; omega
    have h1 := (hasDerivAt_zpow ((k : ℤ) - n) (z - p) (Or.inl hz')).comp z
      ((hasDerivAt_id z).sub_const p)
    have h2 := (h1.div_const (((k : ℤ) - n : ℤ) : ℂ)).const_mul (D k p)
    have hkn' : (((k : ℤ) - n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hkn
    refine h2.congr_deriv ?_
    rw [show (k : ℤ) - n - 1 = (k : ℤ) - (n + 1) by ring]
    field_simp
  · intro z hz
    have hz' : z - p ≠ 0 := sub_ne_zero.mpr hz
    apply DifferentiableAt.fun_sum
    intro k _
    exact (differentiableAt_const _).mul ((differentiableAt_id.sub_const p).zpow (Or.inl hz'))
  · exact (hDd (n + 1)).differentiableAt (Metric.ball_mem_nhds p hε)
  · intro z hz
    have hz' : z - p ≠ 0 := sub_ne_zero.mpr hz
    have hpow : (z - p) ^ (n + 1) ≠ 0 := pow_ne_zero _ hz'
    have hFz : F z = g z / (z - p) ^ (n + 1) := by rw [hg]; field_simp
    rw [hFz, hexp (n + 1) z, Finset.sum_range_succ, add_div, add_div, Finset.sum_div]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (k : ℤ) - (n + 1) = (k : ℤ) - ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_sub₀ hz', zpow_natCast, zpow_natCast, mul_div_assoc]
    · rw [pow_succ]; field_simp
    · field_simp

/-- Border of the rectangle with corners `z`, `w`. -/
def bd (z w : ℂ) : Set ℂ :=
  {s | (s.re ∈ [[z.re, w.re]] ∧ (s.im = z.im ∨ s.im = w.im)) ∨
    (s.im ∈ [[z.im, w.im]] ∧ (s.re = z.re ∨ s.re = w.re))}

lemma h_intble {f : ℂ → ℂ} {a b y : ℝ} (h : ∀ x ∈ [[a, b]], ContinuousAt f (x + y * I)) :
    IntervalIntegrable (fun x : ℝ => f (x + y * I)) volume a b :=
  ContinuousOn.intervalIntegrable fun x hx =>
    (ContinuousAt.comp (g := f) (f := fun t : ℝ => (t : ℂ) + y * I) (h x hx)
      (by fun_prop)).continuousWithinAt

lemma v_intble {f : ℂ → ℂ} {a b x : ℝ} (h : ∀ y ∈ [[a, b]], ContinuousAt f (x + y * I)) :
    IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume a b :=
  ContinuousOn.intervalIntegrable fun y hy =>
    (ContinuousAt.comp (g := f) (f := fun t : ℝ => (x : ℂ) + t * I) (h y hy)
      (by fun_prop)).continuousWithinAt

lemma mem_bd_h {z w : ℂ} {x y : ℝ} (hx : x ∈ [[z.re, w.re]]) (hy : y = z.im ∨ y = w.im) :
    (x + y * I : ℂ) ∈ bd z w := Or.inl ⟨by simpa using hx, by simpa using hy⟩

lemma mem_bd_v {z w : ℂ} {x y : ℝ} (hy : y ∈ [[z.im, w.im]]) (hx : x = z.re ∨ x = w.re) :
    (x + y * I : ℂ) ∈ bd z w := Or.inr ⟨by simpa using hy, by simpa using hx⟩

/-- Rectangle integrals are additive for functions continuous on the border. -/
lemma rect_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ∀ s ∈ bd z w, ContinuousAt f s)
    (hg : ∀ s ∈ bd z w, ContinuousAt g s) :
    RectangleIntegral (fun s => f s + g s) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  simp only [RectangleIntegral, HIntegral, VIntegral]
  rw [intervalIntegral.integral_add (h_intble fun x hx => hf _ (mem_bd_h hx (Or.inl rfl)))
      (h_intble fun x hx => hg _ (mem_bd_h hx (Or.inl rfl))),
    intervalIntegral.integral_add (h_intble fun x hx => hf _ (mem_bd_h hx (Or.inr rfl)))
      (h_intble fun x hx => hg _ (mem_bd_h hx (Or.inr rfl))),
    intervalIntegral.integral_add (v_intble fun y hy => hf _ (mem_bd_v hy (Or.inr rfl)))
      (v_intble fun y hy => hg _ (mem_bd_v hy (Or.inr rfl))),
    intervalIntegral.integral_add (v_intble fun y hy => hf _ (mem_bd_v hy (Or.inl rfl)))
      (v_intble fun y hy => hg _ (mem_bd_v hy (Or.inl rfl)))]
  simp only [smul_eq_mul]; ring

/-- The rectangle integral of `f` vanishes when `f` has a primitive on the border. -/
lemma rect_deriv_zero {f Φ : ℂ → ℂ} {z w : ℂ}
    (hΦ : ∀ s ∈ bd z w, HasDerivAt Φ (f s) s ∧ ContinuousAt f s) :
    RectangleIntegral f z w = 0 := by
  have hH : ∀ y : ℝ, (y = z.im ∨ y = w.im) →
      HIntegral f z.re w.re y = Φ (w.re + y * I) - Φ (z.re + y * I) := by
    intro y hy
    simp only [HIntegral]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Φ (x + y * I))
      (fun x hx => ?_)
      (h_intble fun x hx => (hΦ _ (mem_bd_h hx hy)).2)
    have h1 := (hΦ _ (mem_bd_h hx hy)).1
    have h2 : HasDerivAt (fun u : ℂ => Φ (u + y * I)) (f (x + y * I)) (x : ℂ) :=
      h1.comp_add_const (x : ℂ) (y * I)
    exact h2.comp_ofReal
  have hV : ∀ x : ℝ, (x = z.re ∨ x = w.re) →
      VIntegral f x z.im w.im = Φ (x + w.im * I) - Φ (x + z.im * I) := by
    intro x hx
    simp only [VIntegral, smul_eq_mul]
    rw [mul_comm, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Φ (x + y * I))
      (fun y hy => ?_) ((v_intble fun y hy => (hΦ _ (mem_bd_v hy hx)).2).mul_const I)
    have h1 := (hΦ _ (mem_bd_v hy hx)).1
    have h3 : HasDerivAt (fun u : ℂ => (x : ℂ) + u * I) I (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
    have h2 : HasDerivAt (fun u : ℂ => Φ (x + u * I)) (f (x + y * I) * I) (y : ℂ) :=
      h1.comp (y : ℂ) h3
    exact h2.comp_ofReal
  simp only [RectangleIntegral]
  rw [hH _ (Or.inl rfl), hH _ (Or.inr rfl), hV _ (Or.inr rfl), hV _ (Or.inl rfl)]
  ring

/-- A2 proper: the two line integrals differ by the sum of the circle residues. -/
lemma shift (c₁ c₂ : ℝ) (S : Finset ℂ) (F : ℂ → ℂ) (φ : ℝ → ℝ) (Y₀ : ℝ) (r : ℂ → ℝ)
    (hc : c₂ < c₁) (hS : ∀ s₀ ∈ S, c₂ < s₀.re ∧ s₀.re < c₁)
    (hV : ∃ V : Set ℂ, IsOpen V ∧ {s : ℂ | c₂ ≤ s.re ∧ s.re ≤ c₁} ⊆ V ∧
        DifferentiableOn ℂ F (V \ (S : Set ℂ)))
    (hmer : ∀ s₀ ∈ S, MeromorphicAt F s₀) (hφi : Integrable φ)
    (hφt : Tendsto φ (cocompact ℝ) (𝓝 0)) (hY₀ : ∀ s₀ ∈ S, |s₀.im| < Y₀)
    (hbd : ∀ σ ∈ Icc c₂ c₁, ∀ y : ℝ, Y₀ ≤ |y| → ‖F (σ + y * I)‖ ≤ φ y)
    (hr : ∀ s₀ ∈ S, 0 < r s₀ ∧
        Metric.closedBall s₀ (r s₀) ⊆ {s : ℂ | c₂ < s.re ∧ s.re < c₁} ∧
        ∀ s₁ ∈ S, s₁ ≠ s₀ → s₁ ∉ Metric.closedBall s₀ (r s₀)) :
    1 / (2 * Real.pi) * (∫ y : ℝ, F (c₁ + y * I)) -
          1 / (2 * Real.pi) * (∫ y : ℝ, F (c₂ + y * I)) =
        ∑ s₀ ∈ S, (2 * Real.pi * I)⁻¹ * ∮ z in C(s₀, r s₀), F z := by
  obtain ⟨V, hVo, hVsub, hFd⟩ := hV
  -- principal parts at every pole
  have hpp : ∀ p, ∃ a : ℂ, ∃ h Φ R : ℂ → ℂ, p ∈ S → ((∀ z, z ≠ p → HasDerivAt Φ (h z) z) ∧
      (∀ z, z ≠ p → DifferentiableAt ℂ h z) ∧ DifferentiableAt ℂ R p ∧
      ∀ z, z ≠ p → F z = h z + a / (z - p) + R z) := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨a, h, Φ, R, H⟩ := principal_part (hmer p hp)
      exact ⟨a, h, Φ, R, fun _ => H⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hp⟩
  choose a h Φ R hpp using hpp
  set H : ℂ → ℂ := fun z => ∑ q ∈ S, h q z with hHdef
  set ΦH : ℂ → ℂ := fun z => ∑ q ∈ S, Φ q z with hΦHdef
  have hHd : ∀ z, z ∉ S → HasDerivAt ΦH (H z) z := fun z hz =>
    HasDerivAt.fun_sum fun q hq => (hpp q hq).1 z fun e => hz (e ▸ hq)
  have hHdiff : ∀ z, z ∉ S → DifferentiableAt ℂ H z := fun z hz =>
    DifferentiableAt.fun_sum fun q hq => (hpp q hq).2.1 z fun e => hz (e ▸ hq)
  have hVS : IsOpen (V \ (S : Set ℂ)) := hVo.sdiff S.finite_toSet.isClosed
  have hFdA : ∀ z ∈ V, z ∉ S → DifferentiableAt ℂ F z := fun z hz hzS =>
    (hFd z ⟨hz, hzS⟩).differentiableAt (hVS.mem_nhds ⟨hz, hzS⟩)
  have hloc : ∀ p ∈ S, ∀ z, z ≠ p →
      F z - H z - a p / (z - p) = R p z - ∑ q ∈ S.erase p, h q z := by
    intro p hp z hz
    rw [(hpp p hp).2.2.2 z hz]
    simp only [hHdef]
    rw [← Finset.add_sum_erase S _ hp]
    ring
  have hRem : ∀ p ∈ S, DifferentiableAt ℂ (fun z => R p z - ∑ q ∈ S.erase p, h q z) p :=
    fun p hp => (hpp p hp).2.2.1.sub (DifferentiableAt.fun_sum fun q hq =>
      (hpp q (Finset.mem_of_mem_erase hq)).2.1 p (Finset.ne_of_mem_erase hq).symm)
  -- each circle integral is `2πi a p`
  have hres : ∀ p ∈ S, ∮ z in C(p, r p), F z = 2 * Real.pi * I * a p := by
    intro p hp
    obtain ⟨hr0, hball, hsep⟩ := hr p hp
    have hBV : ∀ z ∈ Metric.closedBall p (r p), z ∈ V := fun z hz =>
      hVsub ⟨(hball hz).1.le, (hball hz).2.le⟩
    have hBS : ∀ z ∈ Metric.closedBall p (r p), z ≠ p → z ∉ S := fun z hz hzp hzS =>
      hsep z hzS hzp hz
    set K : ℂ → ℂ := Function.update (fun z => F z - H z - a p / (z - p)) p
      (R p p - ∑ q ∈ S.erase p, h q p) with hKdef
    have hK : DifferentiableOn ℂ K (Metric.closedBall p (r p)) := by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      by_cases hzp : z = p
      · subst hzp
        have : K =ᶠ[𝓝 z] fun z' => R z z' - ∑ q ∈ S.erase z, h q z' := by
          filter_upwards with z'
          by_cases e : z' = z
          · subst e; simp [hKdef]
          · simp only [hKdef, Function.update_of_ne e]; exact hloc z hp z' e
        exact this.differentiableAt_iff.mpr (hRem z hp)
      · have hzS := hBS z hz hzp
        have : K =ᶠ[𝓝 z] fun z' => F z' - H z' - a p / (z' - p) := by
          filter_upwards [eventually_ne_nhds hzp] with z' hz'
          simp [hKdef, Function.update_of_ne hz']
        rw [this.differentiableAt_iff]
        exact ((hFdA z (hBV z hz) hzS).sub (hHdiff z hzS)).sub
          ((differentiableAt_const _).div (differentiableAt_id.sub_const p) (sub_ne_zero.2 hzp))
    have hsph : ∀ z ∈ Metric.sphere p (r p), z ∈ Metric.closedBall p (r p) ∧ z ≠ p := fun z hz =>
      ⟨Metric.sphere_subset_closedBall hz, Metric.ne_of_mem_sphere hz hr0.ne'⟩
    have hK0 : ∮ z in C(p, r p), K z = 0 :=
      circleIntegral_eq_zero_of_differentiable_on_off_countable hr0.le countable_empty
        hK.continuousOn fun z hz =>
          hK.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1)
    have hH0 : ∮ z in C(p, r p), H z = 0 :=
      circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr0.le fun z hz =>
        (hHd z (hBS z (hsph z hz).1 (hsph z hz).2)).hasDerivWithinAt
    have hinv : ∮ z in C(p, r p), (z - p)⁻¹ = 2 * Real.pi * I :=
      circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr0)
    have heq : EqOn F (fun z => (a p * (z - p)⁻¹ + K z) + H z) (Metric.sphere p (r p)) := by
      intro z hz
      simp only [hKdef, Function.update_of_ne (hsph z hz).2]
      ring
    have ci1 : CircleIntegrable (fun z => a p * (z - p)⁻¹) p (r p) :=
      ContinuousOn.circleIntegrable hr0.le fun z hz =>
        (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
          (sub_ne_zero.2 (hsph z hz).2))).continuousWithinAt
    have ci2 : CircleIntegrable K p (r p) :=
      ContinuousOn.circleIntegrable hr0.le (hK.continuousOn.mono Metric.sphere_subset_closedBall)
    have ci3 : CircleIntegrable H p (r p) :=
      ContinuousOn.circleIntegrable hr0.le fun z hz =>
        (hHdiff z (hBS z (hsph z hz).1 (hsph z hz).2)).continuousAt.continuousWithinAt
    have ci12 : CircleIntegrable (fun z => a p * (z - p)⁻¹ + K z) p (r p) := ci1.add ci2
    rw [circleIntegral.integral_congr hr0.le heq, circleIntegral.integral_add ci12 ci3,
      circleIntegral.integral_add ci1 ci2, circleIntegral.integral_const_mul, hinv, hK0, hH0]
    ring
  -- rectangles `[c₂, c₁] × [-Y, Y]`
  set Y₁ := max Y₀ 1 with hY₁
  have hrect : ∀ Y, Y₁ ≤ Y →
      RectangleIntegral F (c₂ + ((-Y : ℝ) : ℂ) * I) (c₁ + (Y : ℂ) * I) =
        2 * Real.pi * I * ∑ p ∈ S, a p := by
    intro Y hY
    have hY0 : Y₀ ≤ Y := (le_max_left _ _).trans hY
    set z : ℂ := c₂ + ((-Y : ℝ) : ℂ) * I with hz
    set w : ℂ := c₁ + (Y : ℂ) * I with hw
    have hzre : z.re = c₂ := by simp [hz]
    have hzim : z.im = -Y := by simp [hz]
    have hwre : w.re = c₁ := by simp [hw]
    have hwim : w.im = Y := by simp [hw]
    have hgood : ∀ s ∈ bd z w, s ∈ V ∧ s ∉ S := by
      intro s hs
      simp only [bd, mem_ofPred_eq, hzre, hzim, hwre, hwim, uIcc_of_le hc.le] at hs
      have hre : c₂ ≤ s.re ∧ s.re ≤ c₁ := by
        rcases hs with ⟨h1, _⟩ | ⟨_, h2 | h2⟩
        · exact h1
        · rw [h2]; exact ⟨le_rfl, hc.le⟩
        · rw [h2]; exact ⟨hc.le, le_rfl⟩
      refine ⟨hVsub hre, fun hsS => ?_⟩
      obtain ⟨h1, h2⟩ := hS s hsS
      have h3 := abs_lt.mp ((hY₀ s hsS).trans_le hY0)
      rcases hs with ⟨_, h4 | h4⟩ | ⟨_, h4 | h4⟩
      · linarith [h3.1]
      · linarith [h3.2]
      · linarith
      · linarith
    have hsplit : RectangleIntegral F z w = RectangleIntegral (fun s => (F s - H s) + H s) z w := by
      simp only [sub_add_cancel]
    rw [hsplit, rect_add (f := fun s => F s - H s) (fun s hs => ((hFdA s (hgood s hs).1 (hgood s hs).2).sub
        (hHdiff s (hgood s hs).2)).continuousAt)
      (fun s hs => (hHdiff s (hgood s hs).2).continuousAt),
      rect_deriv_zero (Φ := ΦH) (fun s hs => ⟨hHd s (hgood s hs).2,
        (hHdiff s (hgood s hs).2).continuousAt⟩), add_zero]
    have hrect_mem : ∀ s : ℂ, c₂ ≤ s.re ∧ s.re ≤ c₁ → -Y ≤ s.im ∧ s.im ≤ Y → s ∈ Rectangle z w := by
      intro s h1 h2
      rw [Rectangle, mem_reProdIm, hzre, hzim, hwre, hwim, uIcc_of_le hc.le,
        uIcc_of_le (by linarith [h2.1, h2.2])]
      exact ⟨h1, h2⟩
    have hres' := Zeta23.Analytic.residueTheorem_finset (f := fun s => F s - H s) (z := z) (w := w)
      (by rw [hzre, hwre]; exact hc.le) (by rw [hzim, hwim]; linarith [(le_max_right Y₀ 1).trans hY])
      S a ?_ ?_ ?_
    · have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      simp only [RectangleIntegral', smul_eq_mul] at hres'
      rw [← hres']
      field_simp
    · intro p hp
      have hopen : IsOpen (Ioo c₂ c₁ ×ℂ Ioo (-Y) Y) := isOpen_Ioo.reProdIm isOpen_Ioo
      have h3 := abs_lt.mp ((hY₀ p hp).trans_le hY0)
      refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun s hs => ?_
      · rw [mem_reProdIm]; exact ⟨hS p hp, h3⟩
      · rw [mem_reProdIm] at hs
        exact hrect_mem s ⟨hs.1.1.le, hs.1.2.le⟩ ⟨hs.2.1.le, hs.2.2.le⟩
    · intro s ⟨hsR, hsS⟩
      rw [Rectangle, mem_reProdIm, hzre, hwre, uIcc_of_le hc.le] at hsR
      exact ((hFdA s (hVsub hsR.1) hsS).sub (hHdiff s hsS)).differentiableWithinAt
    · intro p hp
      have hO : (fun z => R p z - ∑ q ∈ S.erase p, h q z) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
        ((hRem p hp).continuousAt.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds
      refine hO.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hloc p hp s hs).symm
  -- the limit `Y → ∞`
  have hlim : Tendsto (fun Y : ℝ => RectangleIntegral F (c₂ + ((-Y : ℝ) : ℂ) * I) (c₁ + (Y : ℂ) * I))
      atTop (𝓝 (I * (∫ y : ℝ, F (c₁ + y * I)) - I * (∫ y : ℝ, F (c₂ + y * I)))) := by
    have hline : ∀ σ : ℝ, (σ = c₁ ∨ σ = c₂) → Integrable (fun y : ℝ => F (σ + y * I)) := by
      intro σ hσ
      have hσI : σ ∈ Icc c₂ c₁ := by
        rcases hσ with rfl | rfl
        exacts [⟨hc.le, le_rfl⟩, ⟨le_rfl, hc.le⟩]
      have hgood : ∀ y : ℝ, ((σ : ℂ) + y * I) ∈ V ∧ ((σ : ℂ) + y * I) ∉ S := by
        intro y
        refine ⟨hVsub (by simpa using hσI), fun hS' => ?_⟩
        have := hS _ hS'
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero] at this
        rcases hσ with rfl | rfl <;> linarith [this.1, this.2]
      have hcont : Continuous fun y : ℝ => F (σ + y * I) := by
        rw [continuous_iff_continuousAt]
        intro y
        exact ContinuousAt.comp (g := F) (f := fun y : ℝ => (σ : ℂ) + y * I)
          (hFdA _ (hgood y).1 (hgood y).2).continuousAt (by fun_prop)
      have hI1 : IntegrableOn (fun y : ℝ => F (σ + y * I)) (Icc (-Y₁) Y₁) :=
        hcont.integrableOn_Icc
      have hI2 : IntegrableOn (fun y : ℝ => F (σ + y * I)) (Icc (-Y₁) Y₁)ᶜ := by
        refine Integrable.mono' hφi.integrableOn hcont.aestronglyMeasurable ?_
        refine ae_restrict_of_forall_mem measurableSet_Icc.compl fun y hy => hbd σ hσI y ?_
        have h1 := le_max_right Y₀ 1
        have : Y₁ < |y| := by
          rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with hy | hy
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact hy
        linarith [le_max_left Y₀ 1]
      have := hI1.union hI2
      rwa [union_compl_self, integrableOn_univ] at this
    have hφ_top : Tendsto φ atTop (𝓝 0) := hφt.mono_left atTop_le_cocompact
    have hφ_bot : Tendsto (fun Y => φ (-Y)) atTop (𝓝 0) :=
      (hφt.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
    have hH : ∀ y : ℝ → ℝ, Tendsto (fun Y => φ (y Y)) atTop (𝓝 0) →
        (∀ᶠ Y in atTop, Y₀ ≤ |y Y|) → Tendsto (fun Y => HIntegral F c₂ c₁ (y Y)) atTop (𝓝 0) := by
      intro y hy hyY
      refine squeeze_zero_norm' ?_ (by simpa using hy.mul_const (c₁ - c₂))
      filter_upwards [hyY] with Y hY
      simp only [HIntegral]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
        hbd x ?_ (y Y) hY).trans ?_
      · rw [uIoc_of_le hc.le] at hx; exact ⟨hx.1.le, hx.2⟩
      · rw [abs_of_pos (sub_pos.2 hc)]
    have hVt : ∀ σ : ℝ, (σ = c₁ ∨ σ = c₂) → Tendsto (fun Y : ℝ => VIntegral F σ (-Y) Y) atTop
        (𝓝 (I * ∫ y : ℝ, F (σ + y * I))) := by
      intro σ hσ
      simp only [VIntegral, smul_eq_mul]
      exact (intervalIntegral_tendsto_integral (hline σ hσ) tendsto_neg_atTop_atBot
        tendsto_id).const_mul I
    have hform : ∀ Y : ℝ, RectangleIntegral F (c₂ + ((-Y : ℝ) : ℂ) * I) (c₁ + (Y : ℂ) * I) =
        HIntegral F c₂ c₁ (-Y) - HIntegral F c₂ c₁ Y + VIntegral F c₁ (-Y) Y -
          VIntegral F c₂ (-Y) Y := by
      intro Y
      have e1 : ((c₂ : ℂ) + ((-Y : ℝ) : ℂ) * I).re = c₂ := by simp
      have e2 : ((c₂ : ℂ) + ((-Y : ℝ) : ℂ) * I).im = -Y := by simp
      have e3 : ((c₁ : ℂ) + (Y : ℂ) * I).re = c₁ := by simp
      have e4 : ((c₁ : ℂ) + (Y : ℂ) * I).im = Y := by simp
      rw [RectangleIntegral, e1, e2, e3, e4]
    have hev : ∀ᶠ Y : ℝ in atTop, Y₀ ≤ |Y| := by
      filter_upwards [eventually_ge_atTop (max Y₀ 0)] with Y hY
      rw [abs_of_nonneg ((le_max_right _ _).trans hY)]; exact (le_max_left _ _).trans hY
    have hlim' := (((hH (fun Y => -Y) hφ_bot (hev.mono fun Y hY => by rwa [abs_neg])).sub
      (hH id hφ_top hev)).add (hVt c₁ (Or.inl rfl))).sub (hVt c₂ (Or.inr rfl))
    simp only [sub_zero, zero_add, id] at hlim'
    exact hlim'.congr fun Y => (hform Y).symm
  have key : I * (∫ y : ℝ, F (c₁ + y * I)) - I * (∫ y : ℝ, F (c₂ + y * I)) =
      2 * Real.pi * I * ∑ p ∈ S, a p :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
      ((eventually_ge_atTop Y₁).mono fun Y hY => (hrect Y hY).symm))
  have hsum : ∑ s₀ ∈ S, (2 * Real.pi * I)⁻¹ * ∮ z in C(s₀, r s₀), F z = ∑ p ∈ S, a p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hres p hp]
    have : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    field_simp
  rw [hsum]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have h' : (∫ y : ℝ, F (c₁ + y * I)) - (∫ y : ℝ, F (c₂ + y * I)) =
      2 * Real.pi * ∑ p ∈ S, a p :=
    mul_left_cancel₀ hI (by rw [mul_sub]; linear_combination key)
  rw [← mul_sub, h']
  field_simp

end M17A2

namespace P2mLib.M17

open M17A2 in
/-- A2: moving a vertical line past finitely many poles, with residues as circle integrals;
(A2') the trivial residue bound; (A2'') the residue of `B(s)/(s - s₀)^{k+1}`. -/
theorem m17_A2_contour_shift :
    (∀ (c₁ c₂ : ℝ) (S : Finset ℂ) (F : ℂ → ℂ) (φ : ℝ → ℝ) (Y₀ : ℝ) (r : ℂ → ℝ),
      c₂ < c₁ →
      (∀ s₀ ∈ S, c₂ < s₀.re ∧ s₀.re < c₁) →
      (∃ V : Set ℂ, IsOpen V ∧ {s : ℂ | c₂ ≤ s.re ∧ s.re ≤ c₁} ⊆ V ∧
        DifferentiableOn ℂ F (V \ (S : Set ℂ))) →
      (∀ s₀ ∈ S, MeromorphicAt F s₀) →
      MeasureTheory.Integrable φ →
      Filter.Tendsto φ (Filter.cocompact ℝ) (nhds 0) →
      (∀ s₀ ∈ S, |s₀.im| < Y₀) →
      (∀ σ ∈ Set.Icc c₂ c₁, ∀ y : ℝ, Y₀ ≤ |y| → ‖F (σ + y * I)‖ ≤ φ y) →
      (∀ s₀ ∈ S, 0 < r s₀ ∧
        Metric.closedBall s₀ (r s₀) ⊆ {s : ℂ | c₂ < s.re ∧ s.re < c₁} ∧
        ∀ s₁ ∈ S, s₁ ≠ s₀ → s₁ ∉ Metric.closedBall s₀ (r s₀)) →
      1 / (2 * Real.pi) * (∫ y : ℝ, F (c₁ + y * I)) -
          1 / (2 * Real.pi) * (∫ y : ℝ, F (c₂ + y * I)) =
        ∑ s₀ ∈ S, (2 * Real.pi * I)⁻¹ * ∮ z in C(s₀, r s₀), F z) ∧
    (∀ (F : ℂ → ℂ) (s₀ : ℂ) (r M : ℝ), 0 ≤ r → (∀ z ∈ Metric.sphere s₀ r, ‖F z‖ ≤ M) →
      ‖(2 * Real.pi * I)⁻¹ * ∮ z in C(s₀, r), F z‖ ≤ r * M) ∧
    (∀ (B : ℂ → ℂ) (s₀ : ℂ) (r : ℝ) (k : ℕ), 0 < r →
      DifferentiableOn ℂ B (Metric.closedBall s₀ r) →
      (2 * Real.pi * I)⁻¹ * (∮ z in C(s₀, r), B z / (z - s₀) ^ (k + 1)) =
        iteratedDeriv k B s₀ / k.factorial) := by
  refine ⟨shift, ?_, ?_⟩
  · intro F s₀ r M hr hM
    have h := circleIntegral.norm_integral_le_of_norm_le_const hr hM
    have hπ := Real.pi_pos
    have hn : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      simp [Complex.norm_I, abs_of_pos hπ]
    rw [norm_mul, hn]
    calc (2 * Real.pi)⁻¹ * ‖∮ z in C(s₀, r), F z‖ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * M) := by
          gcongr
      _ = r * M := by field_simp
  · intro B s₀ r k hr hB
    set R : NNReal := ⟨r, hr.le⟩
    have h1 := DifferentiableOn.hasFPowerSeriesOnBall (R := R) hB (by simpa [R, ← NNReal.coe_pos])
    have heq := h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h1.analyticAt.hasFPowerSeriesAt
    have := congrArg (fun p => p k (fun _ => (1 : ℂ))) heq
    simp only [cauchyPowerSeries_apply, FormalMultilinearSeries.ofScalars_apply_eq, one_pow,
      smul_eq_mul, mul_one] at this
    rw [← this]
    congr 1
    refine circleIntegral.integral_congr hr.le fun z hz => ?_
    rw [one_div, inv_pow, pow_succ]; field_simp

end P2mLib.M17

end Solutions_Lib_M17_A2

open Complex

/-- Contour shift past finitely many poles, from the M17 A2 Lib module. -/
theorem solution :
    (∀ (c₁ c₂ : ℝ) (S : Finset ℂ) (F : ℂ → ℂ) (φ : ℝ → ℝ) (Y₀ : ℝ) (r : ℂ → ℝ),
      c₂ < c₁ →
      (∀ s₀ ∈ S, c₂ < s₀.re ∧ s₀.re < c₁) →
      (∃ V : Set ℂ, IsOpen V ∧ {s : ℂ | c₂ ≤ s.re ∧ s.re ≤ c₁} ⊆ V ∧
        DifferentiableOn ℂ F (V \ (S : Set ℂ))) →
      (∀ s₀ ∈ S, MeromorphicAt F s₀) →
      MeasureTheory.Integrable φ →
      Filter.Tendsto φ (Filter.cocompact ℝ) (nhds 0) →
      (∀ s₀ ∈ S, |s₀.im| < Y₀) →
      (∀ σ ∈ Set.Icc c₂ c₁, ∀ y : ℝ, Y₀ ≤ |y| → ‖F (σ + y * I)‖ ≤ φ y) →
      (∀ s₀ ∈ S, 0 < r s₀ ∧
        Metric.closedBall s₀ (r s₀) ⊆ {s : ℂ | c₂ < s.re ∧ s.re < c₁} ∧
        ∀ s₁ ∈ S, s₁ ≠ s₀ → s₁ ∉ Metric.closedBall s₀ (r s₀)) →
      1 / (2 * Real.pi) * (∫ y : ℝ, F (c₁ + y * I)) -
          1 / (2 * Real.pi) * (∫ y : ℝ, F (c₂ + y * I)) =
        ∑ s₀ ∈ S, (2 * Real.pi * I)⁻¹ * ∮ z in C(s₀, r s₀), F z) ∧
    (∀ (F : ℂ → ℂ) (s₀ : ℂ) (r M : ℝ), 0 ≤ r → (∀ z ∈ Metric.sphere s₀ r, ‖F z‖ ≤ M) →
      ‖(2 * Real.pi * I)⁻¹ * ∮ z in C(s₀, r), F z‖ ≤ r * M) ∧
    (∀ (B : ℂ → ℂ) (s₀ : ℂ) (r : ℝ) (k : ℕ), 0 < r →
      DifferentiableOn ℂ B (Metric.closedBall s₀ r) →
      (2 * Real.pi * I)⁻¹ * (∮ z in C(s₀, r), B z / (z - s₀) ^ (k + 1)) =
        iteratedDeriv k B s₀ / k.factorial) :=
  P2mLib.M17.m17_A2_contour_shift
