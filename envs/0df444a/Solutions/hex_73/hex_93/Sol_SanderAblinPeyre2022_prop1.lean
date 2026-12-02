-- Prove2me | solution 1 for SanderAblinPeyre2022.prop1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T11:33:44.65284+00:00
-- url     : https://prove2.me/submissions/902f856b-fb19-4ed5-93a7-713671ec3668

import Mathlib
import Definitions.hex_a9.hex_0e.Def_SanderAblinPeyre2022_Defs

open Set

namespace SAPLib

open SanderAblinPeyre2022

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taylor local error: `‖x(s+h) - x(s) - h x'(s)‖ ≤ K h² / 2`. -/
theorem local_error {x x' x'' : ℝ → E} {s h K : ℝ} (hh : 0 ≤ h)
    (hx : ∀ t ∈ Icc s (s + h), HasDerivWithinAt x (x' t) (Icc s (s + h)) t)
    (hx' : ∀ t ∈ Icc s (s + h), HasDerivWithinAt x' (x'' t) (Icc s (s + h)) t)
    (hK : ∀ t ∈ Icc s (s + h), ‖x'' t‖ ≤ K) :
    ‖x (s + h) - x s - h • x' s‖ ≤ K * h ^ 2 / 2 := by
  set g : ℝ → E := fun t => x t - x s - (t - s) • x' s with hg
  have hg' : ∀ t ∈ Icc s (s + h),
      HasDerivWithinAt g (x' t - x' s) (Icc s (s + h)) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun t : ℝ => (t - s) • x' s) ((1 : ℝ) • x' s)
        (Icc s (s + h)) t := ((hasDerivAt_id t).sub_const s).smul_const (x' s) |>.hasDerivWithinAt
    have := ((hx t ht).sub_const (x s)).sub h1
    rw [one_smul] at this
    exact this
  have hv : ∀ t ∈ Icc s (s + h), ‖x' t - x' s‖ ≤ K * (t - s) :=
    norm_image_sub_le_of_norm_deriv_le_segment' hx' (fun t ht => hK t (Ico_subset_Icc_self ht))
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (a := s) (b := s + h)
    (f' := fun t => x' t - x' s) (B := fun t => K * (t - s) ^ 2 / 2) (B' := fun t => K * (t - s))
    (fun t ht => (hg' t ht).continuousWithinAt)
    (fun t ht => (hg' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by show ‖x s - x s - (s - s) • x' s‖ ≤ K * (s - s) ^ 2 / 2; simp)
    (fun t => by
      have := ((((hasDerivAt_id' t).sub_const s).pow 2).const_mul K).div_const 2
      refine this.congr_deriv ?_
      push_cast; ring)
    (fun t ht => hv t (Ico_subset_Icc_self ht))
    (right_mem_Icc.2 (by linarith))
  simpa [hg] using key

/-- Geometric accumulation: `e (n+1) ≤ a e n + δ`, `e 0 ≤ 0` gives `e n ≤ δ ∑_{i<n} aⁱ`. -/
theorem geom_bound {e : ℕ → ℝ} {a δ : ℝ} {N : ℕ} (ha : 0 ≤ a) (h0 : e 0 ≤ 0)
    (hs : ∀ n < N, e (n + 1) ≤ a * e n + δ) :
    ∀ n ≤ N, e n ≤ δ * ∑ i ∈ Finset.range n, a ^ i := by
  intro n
  induction n with
  | zero => intro _; simpa using h0
  | succ n ih =>
    intro hn
    have h1 := hs n (by omega)
    have h2 := ih (by omega)
    have h3 : ∑ i ∈ Finset.range (n + 1), a ^ i = a * ∑ i ∈ Finset.range n, a ^ i + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp [pow_succ, mul_comm]
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha]

/-- Discrete Gronwall step of the paper (proof of Prop. 1): if `e₀ = 0` and
`e_{n+1} ≤ (1 + L/N) eₙ + K/(2N²)` then `eₙ ≤ (e^L - 1) K / (2 N L)` for `n ≤ N`. -/
theorem paper_gronwall {e : ℕ → ℝ} {N : ℕ} {L K : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hK : 0 ≤ K) (h0 : e 0 = 0)
    (hs : ∀ n < N, e (n + 1) ≤ (1 + L / N) * e n + K / (2 * N ^ 2)) :
    ∀ n ≤ N, e n ≤ (Real.exp L - 1) / (2 * N * L) * K := by
  intro n hn
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set a : ℝ := 1 + L / N with ha
  have hLN : 0 < L / N := div_pos hL hNr
  have ha1 : 1 ≤ a := by linarith
  have hb := geom_bound (by linarith) h0.le hs n hn
  rw [geom_sum_eq (by linarith : a ≠ 1)] at hb
  have hsub : a - 1 = L / N := by rw [ha]; ring
  have hpow : a ^ n ≤ Real.exp L := by
    calc a ^ n ≤ a ^ N := pow_le_pow_right₀ ha1 hn
      _ ≤ Real.exp (L / N) ^ N := pow_le_pow_left₀ (by linarith) (by
          have := Real.add_one_le_exp (L / N); linarith) N
      _ = Real.exp L := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hpos : 0 ≤ a ^ n - 1 := by linarith [one_le_pow₀ (n := n) ha1]
  calc e n ≤ K / (2 * N ^ 2) * ((a ^ n - 1) / (a - 1)) := hb
    _ = (a ^ n - 1) / (2 * N * L) * K := by rw [hsub]; field_simp
    _ ≤ (Real.exp L - 1) / (2 * N * L) * K := by
        apply mul_le_mul_of_nonneg_right _ hK
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith


/-- One step of the error recursion `‖e_{n+1}‖ ≤ (1 + L/N)‖eₙ‖ + C/(2N²)`. -/
theorem error_step {φ : E → ℝ → E} {Dφ : E × ℝ → E × ℝ →L[ℝ] E} {x : ℝ → E} {N : ℕ}
    {L C : ℝ} (hN : 0 < N)
    (hLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v, ‖φ u s - φ v s‖ ≤ L * ‖u - v‖)
    (hφ : ∀ p : E × ℝ, HasFDerivAt (fun q : E × ℝ => φ q.1 q.2) (Dφ p) p)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (φ (x s) s) (Icc 0 1) s)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖Dφ (x s, s) (φ (x s) s, 1)‖ ≤ C) :
    ∀ n < N, ‖euler φ (x 0) N (n + 1) - x (((n + 1 : ℕ) : ℝ) / N)‖ ≤
      (1 + L / N) * ‖euler φ (x 0) N n - x ((n : ℝ) / N)‖ + C / (2 * N ^ 2) := by
  intro n hn
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set h : ℝ := 1 / N with hh
  set s : ℝ := (n : ℝ) / N with hs
  have hh0 : 0 ≤ h := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hsh : s + h = ((n + 1 : ℕ) : ℝ) / N := by rw [hs, hh]; push_cast; ring
  have hsh1 : s + h ≤ 1 := by
    rw [hsh, div_le_one hNr]; exact_mod_cast hn
  have hsub : Icc s (s + h) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0 hsh1
  -- second derivative of the trajectory
  have hx2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => φ (x t) t)
      (Dφ (x t, t) (φ (x t) t, 1)) (Icc 0 1) t := by
    intro t ht
    have hp : HasDerivWithinAt (fun t => (x t, t)) (φ (x t) t, (1 : ℝ)) (Icc 0 1) t :=
      (hx t ht).prodMk (hasDerivWithinAt_id t _)
    exact (hφ (x t, t)).comp_hasDerivWithinAt_of_eq t hp rfl
  have hloc := local_error (x := x) (x' := fun t => φ (x t) t)
    (x'' := fun t => Dφ (x t, t) (φ (x t) t, 1)) (s := s) (h := h) (K := C) hh0
    (fun t ht => (hx t (hsub ht)).mono hsub) (fun t ht => (hx2 t (hsub ht)).mono hsub)
    (fun t ht => hC t (hsub ht))
  have hlip := hLip s ⟨hs0, by linarith⟩ (euler φ (x 0) N n) (x s)
  set y := euler φ (x 0) N n
  have hy : euler φ (x 0) N (n + 1) = y + h • φ y s := rfl
  rw [hy, ← hsh]
  have hid : y + h • φ y s - x (s + h) = (y - x s) + h • (φ y s - φ (x s) s) -
      (x (s + h) - x s - h • φ (x s) s) := by
    simp only [smul_sub]; abel
  rw [hid]
  calc ‖(y - x s) + h • (φ y s - φ (x s) s) - (x (s + h) - x s - h • φ (x s) s)‖
      ≤ ‖y - x s‖ + h * (L * ‖y - x s‖) + C * h ^ 2 / 2 := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hloc)
        rw [norm_smul, Real.norm_of_nonneg hh0]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlip hh0)
    _ = (1 + L / N) * ‖y - x s‖ + C / (2 * N ^ 2) := by rw [hh]; field_simp

/-- **Proposition 1** (Sander, Ablin, Peyré 2022), case `L > 0`: the ResNet output after `n ≤ N`
layers is within `(e^L - 1) C / (2 N L)` of the Neural ODE solution at time `n/N`. -/
theorem prop1 {φ : E → ℝ → E} {Dφ : E × ℝ → E × ℝ →L[ℝ] E} {x : ℝ → E} {N : ℕ}
    {L C : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v, ‖φ u s - φ v s‖ ≤ L * ‖u - v‖)
    (hφ : ∀ p : E × ℝ, HasFDerivAt (fun q : E × ℝ => φ q.1 q.2) (Dφ p) p)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (φ (x s) s) (Icc 0 1) s)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖Dφ (x s, s) (φ (x s) s, 1)‖ ≤ C) :
    ∀ n ≤ N, ‖euler φ (x 0) N n - x ((n : ℝ) / N)‖ ≤ (Real.exp L - 1) / (2 * N * L) * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine paper_gronwall (e := fun n => ‖euler φ (x 0) N n - x ((n : ℝ) / N)‖) hN hL hC0
    (by simp [euler]) ?_
  intro n hn
  simpa using error_step hN hLip hφ hx hC n hn

/-- **Proposition 1**, case `L = 0`: the error is at most `C / (2N)`. -/
theorem prop1_zero {φ : E → ℝ → E} {Dφ : E × ℝ → E × ℝ →L[ℝ] E} {x : ℝ → E} {N : ℕ}
    {C : ℝ} (hN : 0 < N)
    (hLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v, ‖φ u s - φ v s‖ ≤ 0 * ‖u - v‖)
    (hφ : ∀ p : E × ℝ, HasFDerivAt (fun q : E × ℝ => φ q.1 q.2) (Dφ p) p)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (φ (x s) s) (Icc 0 1) s)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖Dφ (x s, s) (φ (x s) s, 1)‖ ≤ C) :
    ∀ n ≤ N, ‖euler φ (x 0) N n - x ((n : ℝ) / N)‖ ≤ C / (2 * N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  intro n hn
  have hb := geom_bound (e := fun n => ‖euler φ (x 0) N n - x ((n : ℝ) / N)‖)
    (a := 1) (δ := C / (2 * N ^ 2)) zero_le_one (by simp [euler])
    (fun m hm => by simpa using error_step hN hLip hφ hx hC m hm) n hn
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hb
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  calc _ ≤ C / (2 * N ^ 2) * n := hb
    _ ≤ C / (2 * N ^ 2) * N := mul_le_mul_of_nonneg_left hnN (by positivity)
    _ = C / (2 * N) := by field_simp

/-- Closed form of the ResNet for `φ(x, s) = s a + b`. -/
theorem euler_affine (a b x0 : E) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    euler (fun _ s => s • a + b) x0 N n =
      x0 + ((n : ℝ) / N) • b + ((n : ℝ) * (n - 1) / (2 * N ^ 2)) • a := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  induction n with
  | zero => simp [euler]
  | succ n ih =>
    rw [euler, ih]
    simp only [smul_add, smul_smul, Nat.cast_succ]
    have e1 : (1 / (N : ℝ)) * ((n : ℝ) / N) = (n + 1) * (n + 1 - 1) / (2 * N ^ 2) -
        n * (n - 1) / (2 * N ^ 2) := by field_simp; ring
    have e2 : (1 / (N : ℝ)) = (n + 1) / N - n / N := by field_simp; ring
    rw [e1, e2, sub_smul, sub_smul]; abel

/-- **Tightness of Prop. 1**: for `φ(x, s) = s a + b` (so `L = 0` and `∂ₛφ + ∂ₓφ[φ] = a`), the
Neural ODE solution is `x(s) = x₀ + s b + (s²/2) a` and `x(1) - x_N = a / (2N)` exactly. -/
theorem tightness (a b x0 : E) {N : ℕ} (hN : 0 < N) :
    (∀ s : ℝ, HasDerivAt (fun s : ℝ => x0 + s • b + (s ^ 2 / 2) • a) (s • a + b) s) ∧
    (x0 + (1 : ℝ) • b + ((1 : ℝ) ^ 2 / 2) • a) - euler (fun _ s => s • a + b) x0 N N =
      (1 / (2 * (N : ℝ))) • a := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  refine ⟨fun s => ?_, ?_⟩
  · have h1 := ((hasDerivAt_id s).smul_const b).const_add x0
    have h2 := ((hasDerivAt_pow 2 s).div_const 2).smul_const a
    have hd : (1 : ℝ) • b + ((((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2) • a) = s • a + b := by
      rw [one_smul, show (((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2) = s by norm_num]; abel
    exact (h1.add h2).congr_deriv hd
  · rw [euler_affine a b x0 hN N, div_self hNr]
    simp only [one_smul, one_pow]
    have : ((1 : ℝ) / 2) - (N : ℝ) * (N - 1) / (2 * N ^ 2) = 1 / (2 * N) := by
      field_simp; ring
    rw [← this, sub_smul]; abel

/-- **Negative example, residual interpolation** (p. 4): residuals `f(x, θₙ) = n` interpolate to
`φ(x, s) = N s`; the ResNet gives `x_N = x₀ + (N - 1)/2`, the Neural ODE gives
`x(1) = x₀ + N/2`, and the gap `1/2` does not shrink with depth. -/
theorem residual_example (x0 : ℝ) {N : ℕ} (hN : 0 < N) :
    (∀ n : ℕ, (N : ℝ) * ((n : ℝ) / N) = n) ∧
    (∀ s : ℝ, HasDerivAt (fun s : ℝ => x0 + N * s ^ 2 / 2) (N * s) s) ∧
    euler (fun _ s => (N : ℝ) * s) x0 N N = x0 + ((N : ℝ) - 1) / 2 ∧
    (x0 + (N : ℝ) / 2) - euler (fun _ s => (N : ℝ) * s) x0 N N = 1 / 2 := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have he : euler (fun _ s => (N : ℝ) * s) x0 N N = x0 + ((N : ℝ) - 1) / 2 := by
    have := euler_affine (E := ℝ) (N : ℝ) 0 x0 hN N
    simp only [smul_eq_mul, mul_zero, add_zero] at this
    have hf : (fun (_ : ℝ) (s : ℝ) => s * (N : ℝ)) = fun _ s => (N : ℝ) * s := by
      funext _ s; ring
    rw [hf] at this; rw [this]; field_simp
  refine ⟨fun n => by field_simp, fun s => ?_, he, by rw [he]; ring⟩
  have := ((hasDerivAt_pow 2 s).const_mul (N : ℝ)).div_const 2 |>.const_add x0
  refine this.congr_deriv ?_
  push_cast; ring


theorem wInterp_eqOn {N : ℕ} (hN : 0 < N) (n : ℕ) :
    EqOn (wInterp N) (fun s => (2 * N * s - (2 * n + 1)) ^ 2)
      (uIcc ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro s hs
  rw [uIcc_of_le (by gcongr; omega)] at hs
  obtain ⟨h1, h2⟩ := hs
  have h1' : (n : ℝ) ≤ N * s := by rwa [div_le_iff₀ hNr, mul_comm] at h1
  have h2' : N * s ≤ (n : ℝ) + 1 := by
    rw [le_div_iff₀ hNr, mul_comm] at h2; push_cast at h2; linarith
  simp only [wInterp]
  rcases h2'.lt_or_eq with hlt | heq
  · have : ⌊(N : ℝ) * s⌋ = n := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨h1', hlt⟩
    rw [this]; push_cast; ring
  · have : ⌊(N : ℝ) * s⌋ = n + 1 := by
      rw [heq, Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; push_cast
    have : 2 * (N : ℝ) * s = 2 * (n + 1) := by rw [mul_assoc, heq]
    rw [this]; ring

theorem integral_piece {N : ℕ} (hN : 0 < N) (n : ℕ) :
    ∫ s in ((n : ℝ) / N)..(((n + 1 : ℕ) : ℝ) / N), wInterp N s = 1 / (3 * N) := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_congr (wInterp_eqOn hN n)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => (2 * N * s - (2 * n + 1)) ^ 3 / (6 * N))]
  · push_cast; field_simp; ring
  · intro s _
    have := ((((hasDerivAt_id s).const_mul (2 * (N : ℝ))).sub_const (2 * (n : ℝ) + 1)).pow 3).div_const
      (6 * (N : ℝ))
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring
  · exact (by fun_prop : Continuous fun s : ℝ => (2 * N * s - (2 * n + 1)) ^ 2).intervalIntegrable _ _

theorem wInterp_intervalIntegrable {N : ℕ} (hN : 0 < N) (n : ℕ) :
    IntervalIntegrable (wInterp N) MeasureTheory.volume ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N) := by
  have hc : IntervalIntegrable (fun s : ℝ => (2 * N * s - (2 * n + 1)) ^ 2) MeasureTheory.volume
      ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N) :=
    (by fun_prop : Continuous fun s : ℝ => (2 * N * s - (2 * n + 1)) ^ 2).intervalIntegrable _ _
  exact hc.congr (fun s hs => ((wInterp_eqOn hN n) (uIoc_subset_uIcc hs)).symm)

/-- **Negative example, weight interpolation** (p. 4): with `θₙ = (-1)ⁿ`, `f(x, θ) = θ²`, the
ResNet output from `x₀ = 0` is `x_N = 1`, while the Neural ODE output is
`x(1) = ∫₀¹ (2Ns - (2⌊Ns⌋ + 1))² ds = 1/3`; the gap `2/3` does not shrink with depth. -/
theorem weight_example {N : ℕ} (hN : 0 < N) :
    (∀ n : ℕ, wInterp N ((n : ℝ) / N) = 1) ∧
    euler (fun _ s => wInterp N s) 0 N N = 1 ∧
    ∫ s in (0 : ℝ)..1, wInterp N s = 1 / 3 := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hval : ∀ n : ℕ, wInterp N ((n : ℝ) / N) = 1 := by
    intro n
    have : (N : ℝ) * ((n : ℝ) / N) = n := by field_simp
    simp only [wInterp, mul_assoc, this, Int.floor_natCast]; push_cast; ring
  refine ⟨hval, ?_, ?_⟩
  · have : ∀ n, euler (fun _ s => wInterp N s) 0 N n = n / N := by
      intro n; induction n with
      | zero => simp [euler]
      | succ n ih => rw [euler, ih, hval, smul_eq_mul]; push_cast; field_simp
    rw [this, div_self hNr]
  · have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun n : ℕ => (n : ℝ) / N) (n := N) (f := wInterp N) (μ := MeasureTheory.volume)
      (fun k _ => by simpa using wInterp_intervalIntegrable hN k)
    simp only [Nat.cast_zero, zero_div, div_self hNr] at hsum
    rw [← hsum]
    simp_rw [show ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 from fun k => by push_cast; ring] at *
    rw [Finset.sum_congr rfl (fun k _ => by simpa using integral_piece hN k)]
    simp; field_simp

end SAPLib

open Set SanderAblinPeyre2022

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ → E} {Dφ : E × ℝ → E × ℝ →L[ℝ] E} {x : ℝ → E} {N : ℕ}
    {L C : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v, ‖φ u s - φ v s‖ ≤ L * ‖u - v‖)
    (hφ : ∀ p : E × ℝ, HasFDerivAt (fun q : E × ℝ => φ q.1 q.2) (Dφ p) p)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (φ (x s) s) (Icc 0 1) s)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖Dφ (x s, s) (φ (x s) s, 1)‖ ≤ C) :
    ∀ n ≤ N, ‖euler φ (x 0) N n - x ((n : ℝ) / N)‖ ≤ (Real.exp L - 1) / (2 * N * L) * C :=
  SAPLib.prop1 hN hL hLip hφ hx hC
