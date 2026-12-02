-- Prove2me | solution 1 for LowTempGlauber.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:24:24.591295+00:00
-- url     : https://prove2.me/submissions/b6e68e98-1881-4097-b03e-04c476b9498f

import Mathlib
import Definitions.hex_3c.hex_ee.Def_LowTempGlauber_Gibbs

section
namespace LowTempGlauber.Dev.L15

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem Zt_pos (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (t : ℝ) : 0 < Zt w H t := by
  unfold Zt
  exact Finset.sum_pos (fun x _ => mul_pos (hw x) (Real.exp_pos _)) Finset.univ_nonempty

theorem Zt_shift_le (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (Hmax : ℝ) (hH : ∀ x, |H x| ≤ Hmax)
    (t j : ℝ) : Zt w H (t + j) ≤ Real.exp (|j| * Hmax) * Zt w H t := by
  unfold Zt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun x _ => ?_)
  have h1 : j * H x ≤ |j| * Hmax := by
    calc j * H x ≤ |j * H x| := le_abs_self _
      _ = |j| * |H x| := abs_mul _ _
      _ ≤ |j| * Hmax := mul_le_mul_of_nonneg_left (hH x) (abs_nonneg _)
  have : Real.exp ((t + j) * H x) = Real.exp (j * H x) * Real.exp (t * H x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]
  have := Real.exp_le_exp.mpr h1
  nlinarith [mul_pos (hw x) (Real.exp_pos (t * H x)), mul_le_mul_of_nonneg_left this (mul_pos (hw x) (Real.exp_pos (t * H x))).le]

theorem Zt_shift_ge (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (Hmax : ℝ) (hH : ∀ x, |H x| ≤ Hmax)
    (t j : ℝ) : Real.exp (-(|j| * Hmax)) * Zt w H t ≤ Zt w H (t + j) := by
  have h := Zt_shift_le w H hw Hmax hH (t + j) (-j)
  have e : t + j + -j = t := by ring
  rw [e, abs_neg] at h
  have hp := Real.exp_pos (|j| * Hmax)
  have : Real.exp (-(|j| * Hmax)) = (Real.exp (|j| * Hmax))⁻¹ := Real.exp_neg _
  rw [this, inv_mul_le_iff₀ hp]
  linarith

/-- f t = log Z_t -/
noncomputable def ft (w H : Ω → ℝ) (t : ℝ) : ℝ := Real.log (Zt w H t)

theorem ft_lip (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (Hmax : ℝ) (hH : ∀ x, |H x| ≤ Hmax)
    (t j : ℝ) : |ft w H (t + j) - ft w H t| ≤ |j| * Hmax := by
  have h1 := Zt_shift_le w H hw Hmax hH t j
  have h2 := Zt_shift_ge w H hw Hmax hH t j
  have p0 := Zt_pos w H hw t
  have p1 := Zt_pos w H hw (t + j)
  unfold ft
  rw [abs_le]
  constructor
  · have := Real.log_le_log (mul_pos (Real.exp_pos _) p0) h2
    rw [Real.log_mul (Real.exp_pos _).ne' p0.ne', Real.log_exp] at this
    linarith
  · have := Real.log_le_log p1 h1
    rw [Real.log_mul (Real.exp_pos _).ne' p0.ne', Real.log_exp] at this
    linarith

theorem muT_eq (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (t : ℝ) (x : Ω) :
    muT w H t x = w x * Real.exp (t * H x) * Real.exp (-ft w H t) := by
  unfold muT ft
  rw [Real.exp_neg, Real.exp_log (Zt_pos w H hw t)]
  field_simp

theorem muT_nonneg (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (t : ℝ) (x : Ω) : 0 ≤ muT w H t x := by
  rw [muT_eq w H hw]; exact (mul_pos (mul_pos (hw x) (Real.exp_pos _)) (Real.exp_pos _)).le

theorem muT_exp_sum (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (t c : ℝ) :
    ∑ x, muT w H t x * Real.exp (c * H x) = Real.exp (ft w H (t + c) - ft w H t) := by
  have h : ∀ x, muT w H t x * Real.exp (c * H x) = w x * Real.exp ((t + c) * H x) / Zt w H t := by
    intro x
    unfold muT
    have : Real.exp ((t + c) * H x) = Real.exp (t * H x) * Real.exp (c * H x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  simp only [h, ← Finset.sum_div]
  have : ∑ x, w x * Real.exp ((t + c) * H x) = Zt w H (t + c) := rfl
  rw [this, Real.exp_sub]
  unfold ft
  rw [Real.exp_log (Zt_pos w H hw _), Real.exp_log (Zt_pos w H hw _)]


/-- the product weight -/
noncomputable def qw (w H : Ω → ℝ) (t0 h : ℝ) (m : ℕ) (x : Fin m → Ω) : ℝ :=
  ∏ i : Fin m, muT w H (t0 + (i : ℕ) * h) (x i)

theorem qw_nonneg (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (t0 h : ℝ) (m : ℕ) (x : Fin m → Ω) :
    0 ≤ qw w H t0 h m x :=
  Finset.prod_nonneg (fun i _ => muT_nonneg w H hw _ _)

theorem prod_moment (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (t0 h : ℝ) (m : ℕ) (c : ℝ) :
    ∑ x : Fin m → Ω, qw w H t0 h m x * ∏ i : Fin m, Real.exp (c * H (x i)) =
      Real.exp (∑ i : Fin m, (ft w H (t0 + (i : ℕ) * h + c) - ft w H (t0 + (i : ℕ) * h))) := by
  classical
  have h1 : ∀ x : Fin m → Ω, qw w H t0 h m x * ∏ i : Fin m, Real.exp (c * H (x i)) =
      ∏ i : Fin m, (muT w H (t0 + (i : ℕ) * h) (x i) * Real.exp (c * H (x i))) := by
    intro x; unfold qw; rw [Finset.prod_mul_distrib]
  simp only [h1]
  have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Ω))
    (fun i y => muT w H (t0 + (i : ℕ) * h) y * Real.exp (c * H y))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp only [muT_exp_sum w H hw]
  rw [Real.exp_sum]

theorem qw_sum (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (t0 h : ℝ) (m : ℕ) :
    ∑ x : Fin m → Ω, qw w H t0 h m x = 1 := by
  have := prod_moment w H hw t0 h m 0
  simpa using this

theorem shift_pos (g : ℤ → ℝ) (p : ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (g ((i : ℤ) + p) - g i) =
      ∑ k ∈ Finset.range p, (g ((m : ℤ) + k) - g k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have := Finset.sum_range_sub (fun k : ℕ => g ((m : ℤ) + k)) p
    simp only [Nat.cast_succ] at *
    have e : ∀ k : ℕ, g (((m : ℤ) + 1) + k) = g ((m : ℤ) + ((k + 1 : ℕ) : ℤ)) := fun k => by
      congr 1; push_cast; ring
    simp only [e]
    have h2 : ∑ k ∈ Finset.range p, (g ((m : ℤ) + ((k + 1 : ℕ) : ℤ)) - g ((m : ℤ) + k)) =
        g ((m : ℤ) + p) - g (m : ℤ) := by simpa using this
    have h3 : ∑ k ∈ Finset.range p, (g ((m : ℤ) + ((k + 1 : ℕ) : ℤ)) - g k) =
        ∑ k ∈ Finset.range p, (g ((m : ℤ) + k) - g k) + (g ((m : ℤ) + p) - g (m : ℤ)) := by
      rw [← h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [h3]

theorem shift_neg (g : ℤ → ℝ) (p : ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (g ((i : ℤ) - p) - g i) =
      ∑ k ∈ Finset.range p, (g ((k : ℤ) - p) - g ((m : ℤ) - p + k)) := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_zero, Nat.cast_zero, zero_sub]
    refine (Finset.sum_eq_zero (fun k _ => ?_)).symm
    rw [show (-(p:ℤ) + k) = k - p by ring]; simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have := Finset.sum_range_sub (fun k : ℕ => g (((m : ℤ) - p) + k)) p
    have e : ∀ k : ℕ, g (((m + 1 : ℕ) : ℤ) - p + k) = g (((m : ℤ) - p) + ((k + 1 : ℕ) : ℤ)) := fun k => by
      congr 1; push_cast; ring
    simp only [e]
    have h2 : ∑ k ∈ Finset.range p, (g (((m : ℤ) - p) + ((k + 1 : ℕ) : ℤ)) - g (((m : ℤ) - p) + k)) =
        g (m : ℤ) - g ((m : ℤ) - p) := by
      have h4 : ((m : ℤ) - p) + (p : ℕ) = m := by push_cast; ring
      simpa [h4] using this
    have h3 : ∑ k ∈ Finset.range p, (g ((k : ℤ) - p) - g (((m : ℤ) - p) + ((k + 1 : ℕ) : ℤ))) =
        ∑ k ∈ Finset.range p, (g ((k : ℤ) - p) - g (((m : ℤ) - p) + k)) - (g (m : ℤ) - g ((m : ℤ) - p)) := by
      rw [← h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [h3]; push_cast; ring


theorem sum_k (p : ℕ) : ∑ k ∈ Finset.range p, (k : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem sum_pk (p : ℕ) : ∑ k ∈ Finset.range p, ((p : ℝ) - k) = (p : ℝ) * ((p : ℝ) + 1) / 2 := by
  rw [Finset.sum_sub_distrib, sum_k]; simp; ring

/-- g n = f(t0 + n h) -/
noncomputable def gg (w H : Ω → ℝ) (t0 h : ℝ) (n : ℤ) : ℝ := ft w H (t0 + (n : ℝ) * h)

theorem gg_lip (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (Hmax : ℝ) (hH : ∀ x, |H x| ≤ Hmax)
    (t0 h : ℝ) (hh : 0 ≤ h) (a b : ℤ) : gg w H t0 h a - gg w H t0 h b ≤ |(a : ℝ) - b| * h * Hmax := by
  have := ft_lip w H hw Hmax hH (t0 + (b : ℝ) * h) (((a : ℝ) - b) * h)
  have e : t0 + (b : ℝ) * h + ((a : ℝ) - b) * h = t0 + (a : ℝ) * h := by ring
  rw [e, abs_mul, abs_of_nonneg hh] at this
  unfold gg
  have := (abs_le.mp this).2
  linarith

/-- the log of U -/
noncomputable def aa (w H : Ω → ℝ) (t0 h : ℝ) (m : ℕ) (x : Fin m → Ω) : ℝ :=
  (ft w H t0 - ft w H (t0 + (m : ℝ) * h)) + h * ∑ i, H (x i)

theorem mom_gen (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (t0 h : ℝ) (m : ℕ) (r : ℝ) :
    ∑ x : Fin m → Ω, qw w H t0 h m x * Real.exp (r * aa w H t0 h m x) =
      Real.exp (r * (ft w H t0 - ft w H (t0 + (m : ℝ) * h)) +
        ∑ i : Fin m, (ft w H (t0 + (i : ℕ) * h + r * h) - ft w H (t0 + (i : ℕ) * h))) := by
  have h1 : ∀ x : Fin m → Ω, Real.exp (r * aa w H t0 h m x) =
      Real.exp (r * (ft w H t0 - ft w H (t0 + (m : ℝ) * h))) *
        ∏ i : Fin m, Real.exp ((r * h) * H (x i)) := by
    intro x
    unfold aa
    rw [← Real.exp_sum, ← Real.exp_add, mul_add, ← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  simp only [h1]
  have : ∀ x : Fin m → Ω, qw w H t0 h m x * (Real.exp (r * (ft w H t0 - ft w H (t0 + (m : ℝ) * h))) *
        ∏ i : Fin m, Real.exp ((r * h) * H (x i))) =
      Real.exp (r * (ft w H t0 - ft w H (t0 + (m : ℝ) * h))) *
        (qw w H t0 h m x * ∏ i : Fin m, Real.exp ((r * h) * H (x i))) := fun x => by ring
  simp only [this, ← Finset.mul_sum, prod_moment w H hw t0 h m (r * h), ← Real.exp_add]

theorem mom_pos (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (Hmax : ℝ) (hH : ∀ x, |H x| ≤ Hmax)
    (t0 h : ℝ) (hh : 0 ≤ h) (m p : ℕ) :
    ∑ x : Fin m → Ω, qw w H t0 h m x * Real.exp ((p : ℝ) * aa w H t0 h m x) ≤
      Real.exp (Hmax * h * ((p : ℝ) * ((p : ℝ) - 1))) := by
  rw [mom_gen w H hw t0 h m p]
  apply Real.exp_le_exp.mpr
  set g := gg w H t0 h with hg
  have e1 : ∀ i : Fin m, ft w H (t0 + (i : ℕ) * h + p * h) = g (((i : ℕ) : ℤ) + p) := fun i => by
    simp only [hg, gg]; congr 1; push_cast; ring
  have e2 : ∀ i : Fin m, ft w H (t0 + (i : ℕ) * h) = g ((i : ℕ) : ℤ) := fun i => by
    simp only [hg, gg]; congr 1
  have e3 : ft w H t0 = g 0 := by simp [hg, gg]
  have e4 : ft w H (t0 + (m : ℝ) * h) = g (m : ℤ) := by simp [hg, gg]
  simp only [e1, e2, e3, e4]
  rw [Fin.sum_univ_eq_sum_range (fun i => g ((i : ℤ) + p) - g (i : ℤ)) m, shift_pos g p m]
  have : (p : ℝ) * (g 0 - g m) = ∑ k ∈ Finset.range p, (g 0 - g m) := by simp [mul_sub]
  rw [this, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ k ∈ Finset.range p, (2 * (k : ℝ) * h * Hmax) := by
        apply Finset.sum_le_sum
        intro k _
        have a1 := gg_lip w H hw Hmax hH t0 h hh ((m : ℤ) + k) m
        have a2 := gg_lip w H hw Hmax hH t0 h hh 0 k
        have b1 : |(((m : ℤ) + k : ℤ) : ℝ) - ((m : ℤ) : ℝ)| = k := by
          push_cast; rw [add_sub_cancel_left]; exact abs_of_nonneg (Nat.cast_nonneg k)
        have b2 : |((0 : ℤ) : ℝ) - ((k : ℤ) : ℝ)| = k := by simp
        rw [b1] at a1; rw [b2] at a2
        simp only [hg]
        nlinarith
    _ = Hmax * h * ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_k]; ring

theorem mom_neg (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (Hmax : ℝ) (hH : ∀ x, |H x| ≤ Hmax)
    (t0 h : ℝ) (hh : 0 ≤ h) (m p : ℕ) :
    ∑ x : Fin m → Ω, qw w H t0 h m x * Real.exp (-(p : ℝ) * aa w H t0 h m x) ≤
      Real.exp (Hmax * h * ((p : ℝ) * ((p : ℝ) + 1))) := by
  rw [mom_gen w H hw t0 h m (-(p : ℝ))]
  apply Real.exp_le_exp.mpr
  set g := gg w H t0 h with hg
  have e1 : ∀ i : Fin m, ft w H (t0 + (i : ℕ) * h + -(p : ℝ) * h) = g (((i : ℕ) : ℤ) - p) := fun i => by
    simp only [hg, gg]; congr 1; push_cast; ring
  have e2 : ∀ i : Fin m, ft w H (t0 + (i : ℕ) * h) = g ((i : ℕ) : ℤ) := fun i => by
    simp only [hg, gg]; congr 1
  have e3 : ft w H t0 = g 0 := by simp [hg, gg]
  have e4 : ft w H (t0 + (m : ℝ) * h) = g (m : ℤ) := by simp [hg, gg]
  simp only [e1, e2, e3, e4]
  rw [Fin.sum_univ_eq_sum_range (fun i => g ((i : ℤ) - p) - g (i : ℤ)) m, shift_neg g p m]
  have : -(p : ℝ) * (g 0 - g m) = ∑ k ∈ Finset.range p, (g m - g 0) := by simp; ring
  rw [this, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ k ∈ Finset.range p, (2 * ((p : ℝ) - k) * h * Hmax) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkp : (k : ℝ) ≤ p := by exact_mod_cast (Finset.mem_range.mp hk).le
        have a1 := gg_lip w H hw Hmax hH t0 h hh (m : ℤ) ((m : ℤ) - p + k)
        have a2 := gg_lip w H hw Hmax hH t0 h hh ((k : ℤ) - p) 0
        have b1 : |((m : ℤ) : ℝ) - (((m : ℤ) - p + k : ℤ) : ℝ)| = (p : ℝ) - k := by
          push_cast
          rw [show (m : ℝ) - ((m : ℝ) - p + k) = (p : ℝ) - k by ring, abs_of_nonneg (by linarith)]
        have b2 : |(((k : ℤ) - p : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| = (p : ℝ) - k := by
          push_cast
          rw [show (k : ℝ) - p - 0 = -((p : ℝ) - k) by ring, abs_neg, abs_of_nonneg (by linarith)]
        rw [b1] at a1; rw [b2] at a2
        simp only [hg]
        nlinarith
    _ = Hmax * h * ((p : ℝ) * ((p : ℝ) + 1)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_pk]; ring


open MeasureTheory

theorem Wx_eq (w H : Ω → ℝ) (hw : ∀ x, 0 < w x) (t0 h : ℝ) (m : ℕ) (x : Fin m → Ω) :
    Zt w H t0 * ∏ i : Fin m, Real.exp (h * H (x i)) =
      Zt w H (t0 + (m : ℝ) * h) * Real.exp (aa w H t0 h m x) := by
  have h1 : Zt w H t0 = Real.exp (ft w H t0) := (Real.exp_log (Zt_pos w H hw _)).symm
  have h2 : Zt w H (t0 + (m : ℝ) * h) = Real.exp (ft w H (t0 + (m : ℝ) * h)) :=
    (Real.exp_log (Zt_pos w H hw _)).symm
  rw [h1, h2, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  unfold aa
  congr 1
  rw [← Finset.mul_sum]; ring

theorem tails_aux (L : ℝ) (hL : 1 ≤ L) (p : ℕ) (hp : 3 * L < p + 1) :
    Real.exp (2 * L) ≤ 2 * 2 ^ p ∧ Real.exp (2 * L) ≤ 4 ^ p := by
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have e2 : (2:ℝ) ^ p = Real.exp (p * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e4 : (4:ℝ) ^ p = Real.exp (2 * p * Real.log 2) := by
    have : (4:ℝ) = 2 ^ 2 := by norm_num
    rw [this, ← pow_mul, show 2 * p = p * 2 by ring, pow_mul, e2, ← Real.exp_nat_mul]
    push_cast; congr 1; ring
  constructor
  · have : (2:ℝ) * 2 ^ p = Real.exp ((p + 1) * Real.log 2) := by
      rw [e2, show ((p:ℝ) + 1) * Real.log 2 = Real.log 2 + p * Real.log 2 by ring, Real.exp_add,
        Real.exp_log (by norm_num)]
    rw [this]; apply Real.exp_le_exp.mpr
    nlinarith
  · rw [e4]; apply Real.exp_le_exp.mpr
    nlinarith

theorem hh_aux (Hmax h L : ℝ) (hH0 : 0 ≤ Hmax) (hL : 0 < L) (hh : 10 * Hmax * L ≤ 1 / h) :
    0 ≤ h ∧ Hmax * h * (10 * L) ≤ 1 := by
  rcases lt_trichotomy h 0 with hneg | hz | hpos
  · exfalso
    have : 1 / h < 0 := by rw [one_div]; exact inv_lt_zero.mpr hneg
    nlinarith [mul_nonneg hH0 hL.le]
  · subst hz; simp
  · refine ⟨hpos.le, ?_⟩
    rw [le_div_iff₀ hpos] at hh
    nlinarith

theorem p_aux (L : ℝ) (hL : 27 / 10 < L) (p : ℕ) (hp : (p : ℝ) ≤ 3 * L) :
    (p : ℝ) * ((p : ℝ) + 1) ≤ 10 * L ^ 2 := by
  by_cases h3 : 3 ≤ L
  · nlinarith
  · push_neg at h3
    have h9 : (p : ℝ) < 9 := by linarith
    have h9' : p < 9 := by exact_mod_cast h9
    have hp8 : (p : ℝ) ≤ 8 := by exact_mod_cast (show p ≤ 8 by omega)
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith

theorem tail_real {S : Type*} [Fintype S] (q : S → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (a : S → ℝ) (L δ : ℝ) (hδ : δ = 4 * Real.exp (-L)) (hL1 : 1 ≤ L) (p : ℕ) (hp1 : 1 ≤ p)
    (hp : 3 * L < p + 1)
    (m1 : ∑ x, q x * Real.exp ((p : ℝ) * a x) ≤ Real.exp L)
    (m2 : ∑ x, q x * Real.exp (-(p : ℝ) * a x) ≤ Real.exp L) :
    1 - δ ≤ ∑ x, q x * (if 1 / 2 ≤ Real.exp (a x) ∧ Real.exp (a x) ≤ 2 then 1 else 0) ∧
    ∑ x, q x * (if 4 < Real.exp (a x) then Real.exp (a x) else 0) ≤ δ := by
  obtain ⟨hA, hB⟩ := tails_aux L hL1 p hp
  have hEL : 0 < Real.exp L := Real.exp_pos L
  have hneg : Real.exp (-L) = (Real.exp L)⁻¹ := Real.exp_neg L
  have h2p : (0:ℝ) < 2 ^ p := by positivity
  have hexp2 : Real.exp (2 * L) = Real.exp L * Real.exp L := by
    rw [← Real.exp_add]; congr 1; ring
  constructor
  · have key : ∀ x, 1 - (if 1 / 2 ≤ Real.exp (a x) ∧ Real.exp (a x) ≤ 2 then (1:ℝ) else 0) ≤
        (Real.exp ((p : ℝ) * a x) + Real.exp (-(p : ℝ) * a x)) / 2 ^ p := by
      intro x
      have n1 : 0 ≤ Real.exp ((p : ℝ) * a x) := (Real.exp_pos _).le
      have n2 : 0 ≤ Real.exp (-(p : ℝ) * a x) := (Real.exp_pos _).le
      split_ifs with h
      · have : 0 ≤ (Real.exp ((p : ℝ) * a x) + Real.exp (-(p : ℝ) * a x)) / 2 ^ p := by positivity
        linarith
      · have hx : 2 < Real.exp (a x) ∨ Real.exp (a x) < 1 / 2 := by
          by_contra hc
          push_neg at hc
          exact h ⟨hc.2, hc.1⟩
        have e1 : Real.exp ((p : ℝ) * a x) = Real.exp (a x) ^ p := by rw [Real.exp_nat_mul]
        have e2 : Real.exp (-(p : ℝ) * a x) = (Real.exp (-a x)) ^ p := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [le_div_iff₀ h2p, sub_zero, one_mul]
        rcases hx with hx | hx
        · have : (2:ℝ) ^ p ≤ Real.exp (a x) ^ p := pow_le_pow_left₀ (by norm_num) hx.le p
          linarith
        · have h2 : (2:ℝ) ≤ Real.exp (-a x) := by
            rw [Real.exp_neg]; rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
          have : (2:ℝ) ^ p ≤ Real.exp (-a x) ^ p := pow_le_pow_left₀ (by norm_num) h2 p
          linarith
    have hsum : ∑ x, q x * (1 - (if 1 / 2 ≤ Real.exp (a x) ∧ Real.exp (a x) ≤ 2 then (1:ℝ) else 0)) ≤
        (Real.exp L + Real.exp L) / 2 ^ p := by
      calc _ ≤ ∑ x, q x * ((Real.exp ((p : ℝ) * a x) + Real.exp (-(p : ℝ) * a x)) / 2 ^ p) :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (key x) (hq0 x))
        _ = (∑ x, q x * Real.exp ((p : ℝ) * a x) + ∑ x, q x * Real.exp (-(p : ℝ) * a x)) / 2 ^ p := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl (fun x _ => by ring)
        _ ≤ _ := by gcongr
    have hfin : (Real.exp L + Real.exp L) / 2 ^ p ≤ δ := by
      rw [hδ, hneg, div_le_iff₀ h2p]
      have : 4 * (Real.exp L)⁻¹ * 2 ^ p = 4 * 2 ^ p / Real.exp L := by field_simp
      rw [this, le_div_iff₀ hEL]
      nlinarith
    have e : ∑ x, q x * (if 1 / 2 ≤ Real.exp (a x) ∧ Real.exp (a x) ≤ 2 then (1:ℝ) else 0) =
        1 - ∑ x, q x * (1 - (if 1 / 2 ≤ Real.exp (a x) ∧ Real.exp (a x) ≤ 2 then (1:ℝ) else 0)) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
    rw [e]; linarith
  · obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have h4k : (0:ℝ) < 4 ^ k := by positivity
    have key : ∀ x, (if 4 < Real.exp (a x) then Real.exp (a x) else 0) ≤
        Real.exp (((k + 1 : ℕ) : ℝ) * a x) / 4 ^ k := by
      intro x
      have n1 : 0 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * a x) := (Real.exp_pos _).le
      split_ifs with h
      · have e1 : Real.exp (((k + 1 : ℕ) : ℝ) * a x) = Real.exp (a x) ^ (k + 1) := by
          rw [Real.exp_nat_mul]
        rw [le_div_iff₀ h4k, e1, pow_succ]
        have : (4:ℝ) ^ k ≤ Real.exp (a x) ^ k := pow_le_pow_left₀ (by norm_num) h.le k
        nlinarith [Real.exp_pos (a x)]
      · positivity
    have hsum : ∑ x, q x * (if 4 < Real.exp (a x) then Real.exp (a x) else 0) ≤ Real.exp L / 4 ^ k := by
      calc _ ≤ ∑ x, q x * (Real.exp (((k + 1 : ℕ) : ℝ) * a x) / 4 ^ k) :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (key x) (hq0 x))
        _ = (∑ x, q x * Real.exp (((k + 1 : ℕ) : ℝ) * a x)) / 4 ^ k := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl (fun x _ => by ring)
        _ ≤ _ := by gcongr
    refine hsum.trans ?_
    rw [hδ, hneg, div_le_iff₀ h4k]
    have h4 : (4:ℝ) ^ (k + 1) = 4 * 4 ^ k := by ring
    have : 4 * (Real.exp L)⁻¹ * 4 ^ k = 4 * 4 ^ k / Real.exp L := by field_simp
    rw [this, le_div_iff₀ hEL]
    nlinarith

section meas
open Classical
variable {S : Type*} [Fintype S]

noncomputable def nu (c : S → ℝ) (W : S → ℝ) : Measure ℝ :=
  ∑ x : S, ENNReal.ofReal (c x) • Measure.dirac (W x)

theorem nu_apply (c W : S → ℝ) (T : Set ℝ) (hT : MeasurableSet T) :
    nu c W T = ∑ x : S, ENNReal.ofReal (c x) * (if W x ∈ T then 1 else 0) := by
  classical
  unfold nu
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Measure.smul_apply, Measure.dirac_apply' _ hT]
  simp [Set.indicator]

theorem nu_toReal (c W : S → ℝ) (hc : ∀ x, 0 ≤ c x) (T : Set ℝ) (hT : MeasurableSet T) :
    (nu c W T).toReal = ∑ x : S, c x * (if W x ∈ T then 1 else 0) := by
  classical
  rw [nu_apply c W T hT, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc x)]
    split_ifs <;> simp
  · intro x _
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    split_ifs <;> simp

theorem nu_integrable (c W : S → ℝ) (φ : ℝ → ℝ) :
    Integrable φ (nu c W) := by
  unfold nu
  rw [integrable_finsetSum_measure]
  intro x _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem nu_integral (c W : S → ℝ) (hc : ∀ x, 0 ≤ c x) (φ : ℝ → ℝ) :
    ∫ y, φ y ∂(nu c W) = ∑ x : S, c x * φ (W x) := by
  unfold nu
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc x)]
    rfl
  · intro x _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

end meas

end LowTempGlauber.Dev.L15

namespace LowTempGlauber

open MeasureTheory

theorem chk_lemma_15 {Ω : Type*} [Fintype Ω] [Nonempty Ω] (w H : Ω → ℝ) (hw : ∀ x, 0 < w x)
    (Hmax : ℝ) (hH : ∀ x, |H x| ≤ Hmax) (δ h : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hh : 10 * Hmax * Real.log (4 / δ) ≤ 1 / h) (t₀ : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    IsUpperTailed δ (Zt w H (t₀ + m * h))
      (∑ x : Fin m → Ω, ENNReal.ofReal (∏ i : Fin m, muT w H (t₀ + (i : ℕ) * h) (x i)) •
        Measure.dirac (Zt w H t₀ * ∏ i : Fin m, Real.exp (h * H (x i)))) := by
  classical
  obtain ⟨x0⟩ := ‹Nonempty Ω›
  have hH0 : 0 ≤ Hmax := (abs_nonneg _).trans (hH x0)
  set L := Real.log (4 / δ) with hL
  have h4δ : 16 < 4 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hL27 : 27 / 10 < L := by
    have h16 : Real.log 16 < L := Real.log_lt_log (by norm_num) h4δ
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨hh0, hh1⟩ := Dev.L15.hh_aux Hmax h L hH0 hLpos hh
  set p := ⌊3 * L⌋₊ with hp
  have hpL : (p : ℝ) ≤ 3 * L := Nat.floor_le (by linarith)
  have hpL1 : 3 * L < p + 1 := Nat.lt_floor_add_one _
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) < p := by linarith
    exact_mod_cast this.le
  have hpp := Dev.L15.p_aux L hL27 p hpL
  have hexpδ : Real.exp (-L) = δ / 4 := by
    rw [Real.exp_neg, hL, Real.exp_log (by positivity)]; field_simp
  have hδ' : δ = 4 * Real.exp (-L) := by rw [hexpδ]; ring
  have hHL : Hmax * h * (10 * L ^ 2) ≤ L := by nlinarith
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have hHh : 0 ≤ Hmax * h := mul_nonneg hH0 hh0
  have m1 : ∑ x : Fin m → Ω, Dev.L15.qw w H t₀ h m x * Real.exp ((p : ℝ) * Dev.L15.aa w H t₀ h m x) ≤
      Real.exp L := by
    refine (Dev.L15.mom_pos w H hw Hmax hH t₀ h hh0 m p).trans (Real.exp_le_exp.mpr ?_)
    have : (p : ℝ) * ((p : ℝ) - 1) ≤ 10 * L ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hHh]
  have m2 : ∑ x : Fin m → Ω, Dev.L15.qw w H t₀ h m x * Real.exp (-(p : ℝ) * Dev.L15.aa w H t₀ h m x) ≤
      Real.exp L := by
    refine (Dev.L15.mom_neg w H hw Hmax hH t₀ h hh0 m p).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left hpp hHh]
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨T1, T2⟩ := Dev.L15.tail_real (Dev.L15.qw w H t₀ h m) (Dev.L15.qw_nonneg w H hw t₀ h m)
    (Dev.L15.qw_sum w H hw t₀ h m) (Dev.L15.aa w H t₀ h m) L δ hδ' hL1 p hp1 hpL1 m1 m2
  -- the measure
  set Zm := Zt w H (t₀ + (m : ℝ) * h) with hZm
  have hZ0 : 0 < Zm := Dev.L15.Zt_pos w H hw _
  set Wf : (Fin m → Ω) → ℝ := fun x => Zt w H t₀ * ∏ i : Fin m, Real.exp (h * H (x i)) with hWf
  have hW : ∀ x, Wf x = Zm * Real.exp (Dev.L15.aa w H t₀ h m x) := fun x =>
    Dev.L15.Wx_eq w H hw t₀ h m x
  have hq0 := Dev.L15.qw_nonneg w H hw t₀ h m
  have hnu : (∑ x : Fin m → Ω, ENNReal.ofReal (∏ i : Fin m, muT w H (t₀ + (i : ℕ) * h) (x i)) •
        Measure.dirac (Zt w H t₀ * ∏ i : Fin m, Real.exp (h * H (x i)))) =
      Dev.L15.nu (Dev.L15.qw w H t₀ h m) Wf := rfl
  rw [hnu]
  refine ⟨hδ0, hδ1, ?_, ?_, Dev.L15.nu_integrable _ _ _, ?_, ?_, ?_⟩
  · constructor
    have := Dev.L15.nu_apply (Dev.L15.qw w H t₀ h m) Wf Set.univ MeasurableSet.univ
    rw [this]
    simp only [Set.mem_univ, if_true, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hq0 x), Dev.L15.qw_sum w H hw t₀ h m]
    simp
  · rw [Dev.L15.nu_apply _ _ _ measurableSet_Iio]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    have : ¬ (Wf x ∈ Set.Iio (0:ℝ)) := by
      rw [hW]; simp only [Set.mem_Iio, not_lt]
      exact (mul_pos hZ0 (Real.exp_pos _)).le
    simp [this]
  · rw [Dev.L15.nu_integral _ _ hq0]
    have h1 := Dev.L15.mom_gen w H hw t₀ h m 1
    have h2 : ∑ i : Fin m, (Dev.L15.ft w H (t₀ + (i : ℕ) * h + 1 * h) - Dev.L15.ft w H (t₀ + (i : ℕ) * h)) =
        Dev.L15.ft w H (t₀ + (m : ℝ) * h) - Dev.L15.ft w H t₀ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => Dev.L15.ft w H (t₀ + (i : ℕ) * h + 1 * h) - Dev.L15.ft w H (t₀ + (i : ℕ) * h)) m]
      have := Finset.sum_range_sub (fun i : ℕ => Dev.L15.ft w H (t₀ + (i : ℝ) * h)) m
      simp only [Nat.cast_zero, zero_mul, add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 2
      push_cast; ring
    rw [h2] at h1
    simp only [one_mul] at h1
    have h3 : (1 : ℝ) * (Dev.L15.ft w H t₀ - Dev.L15.ft w H (t₀ + (m : ℝ) * h)) +
        (Dev.L15.ft w H (t₀ + (m : ℝ) * h) - Dev.L15.ft w H t₀) = 0 := by ring
    simp only [one_mul] at h3
    rw [h3, Real.exp_zero] at h1 
    have : ∑ x, Dev.L15.qw w H t₀ h m x * Wf x = Zm * ∑ x, Dev.L15.qw w H t₀ h m x * Real.exp (Dev.L15.aa w H t₀ h m x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by rw [hW]; ring)
    rw [this, h1, mul_one]
  · rw [Dev.L15.nu_toReal _ _ hq0 _ measurableSet_Icc]
    refine T1.trans (le_of_eq (Finset.sum_congr rfl (fun x _ => ?_)))
    congr 1
    rw [hW]
    have hE := Real.exp_pos (Dev.L15.aa w H t₀ h m x)
    have : (Zm / 2 ≤ Zm * Real.exp (Dev.L15.aa w H t₀ h m x) ∧
        Zm * Real.exp (Dev.L15.aa w H t₀ h m x) ≤ 2 * Zm) ↔
        (1 / 2 ≤ Real.exp (Dev.L15.aa w H t₀ h m x) ∧ Real.exp (Dev.L15.aa w H t₀ h m x) ≤ 2) := by
      constructor
      · rintro ⟨a, b⟩; constructor <;> nlinarith
      · rintro ⟨a, b⟩; constructor <;> nlinarith
    simp only [Set.mem_Icc]
    exact if_congr this.symm rfl rfl
  · have hmeas : MeasurableSet (Set.Ioi (4 * Zm)) := measurableSet_Ioi
    rw [← integral_indicator hmeas, Dev.L15.nu_integral _ _ hq0]
    have : ∀ x, Dev.L15.qw w H t₀ h m x * (Set.Ioi (4 * Zm)).indicator (fun y => y) (Wf x) =
        Zm * (Dev.L15.qw w H t₀ h m x * (if 4 < Real.exp (Dev.L15.aa w H t₀ h m x) then
          Real.exp (Dev.L15.aa w H t₀ h m x) else 0)) := by
      intro x
      rw [hW]
      have hE := Real.exp_pos (Dev.L15.aa w H t₀ h m x)
      by_cases hc : 4 < Real.exp (Dev.L15.aa w H t₀ h m x)
      · have : Zm * Real.exp (Dev.L15.aa w H t₀ h m x) ∈ Set.Ioi (4 * Zm) := by
          simp only [Set.mem_Ioi]; nlinarith
        simp [Set.indicator_of_mem this, hc]; ring
      · have : Zm * Real.exp (Dev.L15.aa w H t₀ h m x) ∉ Set.Ioi (4 * Zm) := by
          simp only [Set.mem_Ioi, not_lt]; nlinarith
        simp [Set.indicator_of_notMem this, hc]
    simp only [this, ← Finset.mul_sum]
    nlinarith

end LowTempGlauber
end

theorem solution : type_of% @LowTempGlauber.chk_lemma_15 := @LowTempGlauber.chk_lemma_15
