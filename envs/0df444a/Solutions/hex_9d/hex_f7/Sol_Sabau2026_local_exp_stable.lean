-- Prove2me | solution 1 for Sabau2026.local_exp_stable
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T14:43:44.089474+00:00
-- url     : https://prove2.me/submissions/6c7c1f81-353d-446b-b2ff-a9332b61530f

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib

/- Solution for Sabau2026.local_exp_stable (Sabau 2026, mission c809ee36): local exponential stability of x*
   by a rational quadratic Lyapunov function and a comparison (fencing) argument. -/

namespace Sabau2026

/-- Lyapunov quadratic form `eᵀ P e` with a rational `P`. -/
noncomputable def lyV (a b c : ℝ) : ℝ :=
  117/100*a^2 + 2*(193/100)*a*b + 2*(4/5)*a*c + 241/50*b^2 + 2*(-9/10)*b*c + 117/25*c^2

/-- Its derivative `2 (P e) · e'`. -/
noncomputable def lyD (a b c da db dc : ℝ) : ℝ :=
  2*((117/100*a + 193/100*b + 4/5*c)*da + (193/100*a + 241/50*b - 9/10*c)*db
    + (4/5*a - 9/10*b + 117/25*c)*dc)

lemma ly_decay (a b c : ℝ) :
    lyD a b c (-67/10*a - 19/10*b + 57/20*c) (19/5*a - 1/20*b + 57/20*c) (-19/5*b - 1/20*c)
      ≤ -(1/10) * lyV a b c := by
  unfold lyD lyV
  nlinarith [sq_nonneg (a - 23/94*b - 5/47*c), sq_nonneg (b + 428/4359*c), sq_nonneg c]

lemma ly_lower (a b c : ℝ) : 1/20 * (a^2 + b^2 + c^2) ≤ lyV a b c := by
  unfold lyV
  nlinarith [sq_nonneg (a + 193/112*b + 5/7*c), sq_nonneg (b - 5104/3235*c), sq_nonneg c]

lemma ly_upper (a b c : ℝ) : lyV a b c ≤ 6 * (a^2 + b^2 + c^2) := by
  unfold lyV
  nlinarith [sq_nonneg (a - 193/483*b - 80/483*c), sq_nonneg (b + 5606/3949*c), sq_nonneg c]


lemma lyV_hasDeriv {g0 g1 g2 : ℝ → ℝ} {d0' d1 d2 : ℝ} {s : Set ℝ} {t : ℝ}
    (h0 : HasDerivWithinAt g0 d0' s t) (h1 : HasDerivWithinAt g1 d1 s t)
    (h2 : HasDerivWithinAt g2 d2 s t) :
    HasDerivWithinAt (fun t => lyV (g0 t) (g1 t) (g2 t)) (lyD (g0 t) (g1 t) (g2 t) d0' d1 d2) s t := by
  have := (((((((h0.pow 2).const_mul (117/100)).add ((h0.mul h1).const_mul (2*(193/100)))).add
    ((h0.mul h2).const_mul (2*(4/5)))).add ((h1.pow 2).const_mul (241/50))).add
    ((h1.mul h2).const_mul (2*(-9/10)))).add ((h2.pow 2).const_mul (117/25)))
  have hf : (fun t => lyV (g0 t) (g1 t) (g2 t)) = ((((((fun y => 117 / 100 * (g0 ^ 2) y) +
      fun y => 2 * (193 / 100) * (g0 * g1) y) + fun y => 2 * (4 / 5) * (g0 * g2) y) +
      fun y => 241 / 50 * (g1 ^ 2) y) + fun y => 2 * (-9 / 10) * (g1 * g2) y) +
      fun y => 117 / 25 * (g2 ^ 2) y) := by
    funext u; simp only [lyV, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring
  rw [hf]; refine this.congr_deriv ?_; simp only [lyD]; push_cast; ring

lemma ly_field (y : Fin 3 → ℝ)
    (hV : lyV (y 0 - xstar 0) (y 1 - xstar 1) (y 2 - xstar 2) ≤ 1/10^9) :
    field W0 d0 y 0 = -67/10*(y 0 - xstar 0) - 19/10*(y 1 - xstar 1) + 57/20*(y 2 - xstar 2) ∧
    field W0 d0 y 1 = 19/5*(y 0 - xstar 0) - 1/20*(y 1 - xstar 1) + 57/20*(y 2 - xstar 2) ∧
    field W0 d0 y 2 = -19/5*(y 1 - xstar 1) - 1/20*(y 2 - xstar 2) := by
  have hl := ly_lower (y 0 - xstar 0) (y 1 - xstar 1) (y 2 - xstar 2)
  have hb : ∀ u : ℝ, u^2 ≤ 2/10^8 → -3/20000 ≤ u ∧ u ≤ 3/20000 := fun u hu =>
    ⟨by nlinarith [sq_nonneg (u + 3/20000)], by nlinarith [sq_nonneg (u - 3/20000)]⟩
  obtain ⟨a1, a2⟩ := hb (y 0 - xstar 0) (by nlinarith [sq_nonneg (y 1 - xstar 1), sq_nonneg (y 2 - xstar 2)])
  obtain ⟨b1, b2⟩ := hb (y 1 - xstar 1) (by nlinarith [sq_nonneg (y 0 - xstar 0), sq_nonneg (y 2 - xstar 2)])
  obtain ⟨c1, c2⟩ := hb (y 2 - xstar 2) (by nlinarith [sq_nonneg (y 1 - xstar 1), sq_nonneg (y 0 - xstar 0)])
  simp only [xstar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at a1 a2 b1 b2 c1 c2 ⊢
  simp only [field, relu, W0, d0, Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.vecHead]
  refine ⟨?_, ?_, ?_⟩
  · rw [max_eq_left (by linarith)]; linarith
  · rw [max_eq_left (by linarith)]; linarith
  · rw [max_eq_left (by linarith)]; linarith


theorem sab_local_exp_stable : IsLocallyExpStable W0 d0 xstar := by
  refine ⟨1/200000, 19, 1/40, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x hx h0 t ht
  set N := ‖x 0 - xstar‖ with hN
  have hcoord : ∀ s i, |x s i - xstar i| ≤ ‖x s - xstar‖ := fun s i => by
    have := norm_le_pi_norm (x s - xstar) i
    simpa [Real.norm_eq_abs] using this
  let f : ℝ → ℝ := fun s => lyV (x s 0 - xstar 0) (x s 1 - xstar 1) (x s 2 - xstar 2)
  let f' : ℝ → ℝ := fun s => lyD (x s 0 - xstar 0) (x s 1 - xstar 1) (x s 2 - xstar 2)
    (field W0 d0 (x s) 0) (field W0 d0 (x s) 1) (field W0 d0 (x s) 2)
  have hfd : ∀ s, 0 ≤ s → HasDerivWithinAt f (f' s) (Set.Ici 0) s := fun s hs => by
    have hc := fun i => (hasDerivWithinAt_pi.1 (hx.2 s hs) i).sub_const (xstar i)
    exact lyV_hasDeriv (hc 0) (hc 1) (hc 2)
  set g0 := f 0 with hg0
  have hsq0 : ∀ i, (x 0 i - xstar i)^2 ≤ N^2 := fun i => by
    have := hcoord 0 i; have := abs_nonneg (x 0 i - xstar i)
    nlinarith [sq_abs (x 0 i - xstar i)]
  have hNn : 0 ≤ N := norm_nonneg _
  have hg0up : g0 ≤ 18 * N^2 := by
    have := ly_upper (x 0 0 - xstar 0) (x 0 1 - xstar 1) (x 0 2 - xstar 2)
    have := hsq0 0; have := hsq0 1; have := hsq0 2
    simp only [hg0, f]; linarith
  have hg0nn : 0 ≤ g0 := by
    have := ly_lower (x 0 0 - xstar 0) (x 0 1 - xstar 1) (x 0 2 - xstar 2)
    simp only [hg0, f]; nlinarith [sq_nonneg (x 0 0 - xstar 0), sq_nonneg (x 0 1 - xstar 1),
      sq_nonneg (x 0 2 - xstar 2)]
  have hg0small : g0 < 1/10^9 := by nlinarith
  -- comparison with a decaying boundary
  have hcmp : ∀ ε, 0 < ε → g0 + ε < 1/10^9 → f t ≤ (g0 + ε) * Real.exp (-(1/20) * t) := by
    intro ε hε hεs
    have hB : ∀ s, HasDerivAt (fun s => (g0 + ε) * Real.exp (-(1/20) * s))
        ((g0 + ε) * (Real.exp (-(1/20) * s) * (-(1/20)))) s := fun s => by
      have := (((hasDerivAt_id s).const_mul (-(1/20) : ℝ)).exp).const_mul (g0 + ε)
      simpa using this
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (f' := f') ?_ ?_ ?_ hB ?_
      ⟨ht, le_refl t⟩
    · exact fun s hs => (hfd s hs.1).continuousWithinAt.mono (fun u hu => hu.1)
    · exact fun s hs => (hfd s hs.1).mono (Set.Ici_subset_Ici.2 hs.1)
    · simp only [mul_zero, Real.exp_zero, mul_one]; linarith
    · intro s hs hfs
      have hE : Real.exp (-(1/20) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
      have hEp : 0 < Real.exp (-(1/20) * s) := Real.exp_pos _
      have hreg : lyV (x s 0 - xstar 0) (x s 1 - xstar 1) (x s 2 - xstar 2) ≤ 1/10^9 := by
        change f s ≤ _; rw [hfs]; nlinarith
      obtain ⟨e0, e1, e2⟩ := ly_field (x s) hreg
      have hdec := ly_decay (x s 0 - xstar 0) (x s 1 - xstar 1) (x s 2 - xstar 2)
      have hf's : f' s ≤ -(1/10) * f s := by simp only [f', f, e0, e1, e2]; exact hdec
      have hBpos : 0 < (g0 + ε) * Real.exp (-(1/20) * s) := mul_pos (by linarith) hEp
      rw [hfs] at hf's; nlinarith
  have hE : Real.exp (-(1/20) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hEp : 0 < Real.exp (-(1/20) * t) := Real.exp_pos _
  have hft : f t ≤ g0 * Real.exp (-(1/20) * t) := by
    apply le_of_forall_pos_le_add
    intro ε hε
    set ε' := min ε ((1/10^9 - g0)/2) with hε'
    have h1 : 0 < ε' := lt_min hε (by linarith)
    have h2 : ε' ≤ ε := min_le_left _ _
    have h3 : ε' ≤ (1/10^9 - g0)/2 := min_le_right _ _
    have := hcmp ε' h1 (by linarith)
    nlinarith
  -- convert to the sup norm
  have hlow := ly_lower (x t 0 - xstar 0) (x t 1 - xstar 1) (x t 2 - xstar 2)
  have hR : 0 ≤ 19 * Real.exp (-(1/40) * t) * N := by positivity
  have hRsq : (19 * Real.exp (-(1/40) * t) * N)^2 = 361 * N^2 * Real.exp (-(1/20) * t) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hsum : (x t 0 - xstar 0)^2 + (x t 1 - xstar 1)^2 + (x t 2 - xstar 2)^2
      ≤ (19 * Real.exp (-(1/40) * t) * N)^2 := by
    rw [hRsq]; have : f t = lyV (x t 0 - xstar 0) (x t 1 - xstar 1) (x t 2 - xstar 2) := rfl
    nlinarith
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hi : (x t i - xstar i)^2 ≤ (19 * Real.exp (-(1/40) * t) * N)^2 := by
    have q0 := sq_nonneg (x t 0 - xstar 0); have q1 := sq_nonneg (x t 1 - xstar 1)
    have q2 := sq_nonneg (x t 2 - xstar 2)
    fin_cases i
    · show (x t 0 - xstar 0)^2 ≤ _; linarith
    · show (x t 1 - xstar 1)^2 ≤ _; linarith
    · show (x t 2 - xstar 2)^2 ≤ _; linarith
  constructor <;> nlinarith [sq_nonneg (x t i - xstar i + 19 * Real.exp (-(1/40) * t) * N)]

end Sabau2026

theorem solution : Sabau2026.IsLocallyExpStable Sabau2026.W0 Sabau2026.d0 Sabau2026.xstar :=
  Sabau2026.sab_local_exp_stable
