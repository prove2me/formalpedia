-- Prove2me | solution 1 for LL_PintzG1201.leaf_left_to_zero
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T01:29:48.652646+00:00
-- url     : https://prove2.me/submissions/c91b5011-b1a4-4334-aff0-0d4d34f14d61

import Mathlib
import Definitions.hex_62.hex_65.Def_LL_PintzG1201_gP
import Definitions.hex_1d.hex_57.Def_LL_PintzG1201_Gc
import Definitions.hex_0e.hex_43.Def_LL_PintzG1201_GR

open LL_PintzG1201

namespace PZL

noncomputable section

lemma gP_expanded (u : ℝ) :
    gP u = (32 - 40 * u ^ 2 + 20 * u ^ 3 - u ^ 5) / 30 := by
  unfold gP; ring

lemma gP_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : 0 ≤ gP u := by
  unfold gP
  have h1 : 0 ≤ (2 - u) ^ 3 := pow_nonneg (by linarith) 3
  have h2 : 0 ≤ 4 + 6 * u + u ^ 2 := by nlinarith only [hu0]
  positivity

@[fun_prop] lemma continuous_gP : Continuous gP := by
  have : gP = fun u => (2 - u) ^ 3 * (4 + 6 * u + u ^ 2) / 30 := by funext u; rfl
  rw [this]; fun_prop

lemma int_gP : ∫ u in (0:ℝ)..2, gP u = 8 / 9 := by
  have : (fun u => gP u) = fun u : ℝ => (32 - 40 * u ^ 2 + 20 * u ^ 3 - u ^ 5) / 30 := by
    funext u; exact gP_expanded u
  rw [this]
  simp only [intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  all_goals first
    | exact (by fun_prop : Continuous fun u : ℝ => _).intervalIntegrable _ _
    | (apply Continuous.intervalIntegrable; fun_prop)

lemma GR_zero : GR 0 = 8 / 9 := by
  unfold GR; simpa using int_gP

lemma GR_pos (a : ℝ) : 0 < GR a := by
  unfold GR
  have hcont : ContinuousOn (fun u : ℝ => Real.exp (-a * u) * gP u) (Set.Icc 0 2) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_gP).continuousOn
  have hnn : ∀ u ∈ Set.Ioc (0 : ℝ) 2, 0 ≤ Real.exp (-a * u) * gP u := fun u hu =>
    mul_nonneg (Real.exp_pos _).le (gP_nonneg hu.1.le hu.2)
  have hpos0 : 0 < Real.exp (-a * 0) * gP 0 := by
    unfold gP; norm_num
  exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 2) hcont hnn
    ⟨0, Set.left_mem_Icc.mpr (by norm_num), hpos0⟩

lemma Gc_re_eq (a t : ℝ) :
    (Gc ((a : ℂ) + (t : ℂ) * Complex.I)).re =
      ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * Real.cos (t * u) * gP u := by
  unfold Gc
  have hcont : Continuous (fun u : ℝ =>
      Complex.exp (-((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) * (gP u : ℂ)) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp continuous_gP)
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 2)
  change Complex.reCLM (∫ u in (0 : ℝ)..2,
    Complex.exp (-((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) * (gP u : ℂ)) = _
  rw [← hcomm]
  congr 1
  ext u
  change (Complex.exp (-((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) * (gP u : ℂ)).re = _
  have harg : -((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ) =
      ((-a * u : ℝ) : ℂ) + ((-t * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [Complex.exp_re]
  simp [Real.cos_neg]

def c0 (s : ℝ) : ℝ := ∫ u in (0:ℝ)..2, Real.cos (s * u) * gP u

def ff (s u : ℝ) : ℝ := ((8 / 9) * Real.cos (s * u) - c0 s) * gP u

@[fun_prop] lemma cont_ff (s : ℝ) : Continuous (ff s) := by
  unfold ff; exact ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).sub continuous_const).mul continuous_gP

lemma int_ff (s : ℝ) : ∫ u in (0:ℝ)..2, ff s u = 0 := by
  unfold ff
  have : (fun u => ((8 / 9) * Real.cos (s * u) - c0 s) * gP u) =
      fun u => (8 / 9) * (Real.cos (s * u) * gP u) - c0 s * gP u := by funext u; ring
  rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_gP]
  · unfold c0; ring
  · exact (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_gP)).intervalIntegrable _ _
  · exact (continuous_const.mul continuous_gP).intervalIntegrable _ _

lemma key (b s : ℝ) :
    (8 / 9) * (∫ u in (0:ℝ)..2, Real.exp (b * u) * Real.cos (s * u) * gP u) - c0 s * GR (-b) =
      - Real.exp (2 * b) * ∫ u in (0:ℝ)..2, (1 - Real.exp (-(b * (2 - u)))) * ff s u := by
  have hc : Continuous fun u : ℝ => Real.exp (b * u) := by fun_prop
  have e1 : (8 / 9) * (∫ u in (0:ℝ)..2, Real.exp (b * u) * Real.cos (s * u) * gP u) - c0 s * GR (-b) =
      ∫ u in (0:ℝ)..2, Real.exp (b * u) * ff s u := by
    unfold GR ff
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · congr 1; funext u; simp only [neg_neg]; ring
    · exact (continuous_const.mul ((hc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul continuous_gP)).intervalIntegrable _ _
    · exact (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_gP)).intervalIntegrable _ _
  rw [e1]
  have e2 : (fun u => Real.exp (b * u) * ff s u) =
      fun u => Real.exp (2 * b) * ff s u - Real.exp (2 * b) * ((1 - Real.exp (-(b * (2 - u)))) * ff s u) := by
    funext u
    have : Real.exp (2 * b) * Real.exp (-(b * (2 - u))) = Real.exp (b * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (-(ff s u)) * this
  rw [e2, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_ff]
  · ring
  · exact (continuous_const.mul (cont_ff s)).intervalIntegrable _ _
  · exact (continuous_const.mul ((continuous_const.sub (by fun_prop)).mul (cont_ff s))).intervalIntegrable _ _

end
end PZL

namespace PZL
noncomputable section
open Finset

def Pt (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (n + 1), (-x) ^ k / (k.factorial : ℝ)

lemma Pt_succ (n : ℕ) (x : ℝ) : Pt (n + 1) x = Pt n x + (-x) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  unfold Pt; rw [sum_range_succ]

lemma hasDerivAt_mon (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (-y) ^ (m + 1) / ((m + 1).factorial : ℝ)) (-((-x) ^ m / (m.factorial : ℝ))) x := by
  have h1 : HasDerivAt (fun y : ℝ => (-y) ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * (-x) ^ m * (-1)) x :=
    ((hasDerivAt_pow (m + 1) (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by simp)
  have h2 := h1.div_const ((m + 1).factorial : ℝ)
  refine h2.congr_deriv ?_
  rw [Nat.factorial_succ]; push_cast
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma hasDerivAt_Pt (n : ℕ) (x : ℝ) : HasDerivAt (Pt (n + 1)) (-(Pt n x)) x := by
  induction n with
  | zero =>
    have : Pt 1 = fun y => 1 - y := by funext y; simp [Pt, sum_range_succ]; try ring
    rw [this]
    exact ((hasDerivAt_id x).const_sub 1).congr_deriv (by simp [Pt])
  | succ n ih =>
    have e : Pt (n + 2) = fun y => Pt (n + 1) y + (-y) ^ (n + 2) / ((n + 2).factorial : ℝ) := by
      funext y; exact Pt_succ (n + 1) y
    rw [e]
    exact (ih.add (hasDerivAt_mon (n + 1) x)).congr_deriv (by rw [Pt_succ]; ring)

def Rt (n : ℕ) (x : ℝ) : ℝ := Real.exp (-x) - Pt n x

lemma hasDerivAt_Rt (n : ℕ) (x : ℝ) : HasDerivAt (Rt (n + 1)) (-(Rt n x)) x := by
  have h1 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  show HasDerivAt (fun y => Real.exp (-y) - Pt (n + 1) y) _ x
  exact (h1.sub (hasDerivAt_Pt n x)).congr_deriv (by unfold Rt; ring)

lemma Rt_bound (n : ℕ) : ∀ x : ℝ, 0 ≤ x → |Rt n x| ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  induction n with
  | zero =>
    intro x hx
    have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    simp only [Rt, Pt, zero_add, range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_one, Nat.factorial_one]
    rw [abs_le]; constructor <;> linarith
  | succ n ih =>
    intro x hx
    set c : ℝ := ((n + 2).factorial : ℝ)
    have hcont : Continuous (Rt (n + 1)) := by
      unfold Rt Pt; fun_prop
    have hmon : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        MonotoneOn (fun y => y ^ (n + 2) / c + σ * Rt (n + 1) y) (Set.Ici 0) := by
      intro σ hσ
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => y ^ (n + 1) / ((n + 1).factorial : ℝ) - σ * Rt n y)
        (convex_Ici 0)
      · exact (((continuous_pow _).div_const _).add (continuous_const.mul hcont)).continuousOn
      · intro y _
        apply HasDerivAt.hasDerivWithinAt
        have h1 : HasDerivAt (fun y : ℝ => y ^ (n + 2) / c) (y ^ (n + 1) / ((n + 1).factorial : ℝ)) y := by
          refine ((hasDerivAt_pow (n + 2) y).div_const c).congr_deriv ?_
          simp only [c]
          rw [show n + 2 - 1 = n + 1 by omega, Nat.factorial_succ (n + 1)]; push_cast
          have : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
          field_simp; ring
        exact (h1.add ((hasDerivAt_Rt n y).const_mul σ)).congr_deriv (by ring)
      · intro y hy
        rw [interior_Ici] at hy
        have := ih y (le_of_lt hy)
        rw [abs_le] at this
        rcases hσ with rfl | rfl <;> linarith [this.1, this.2]
    have hR0 : Rt (n + 1) 0 = 0 := by
      unfold Rt Pt; rw [sum_range_succ']; simp
    have hp := hmon 1 (Or.inl rfl) (Set.mem_Ici.2 le_rfl) hx hx
    have hm := hmon (-1) (Or.inr rfl) (Set.mem_Ici.2 le_rfl) hx hx
    have hz : (0:ℝ) ^ (n + 2) / c = 0 := by simp
    simp only [] at hp hm
    show |Rt (n + 1) x| ≤ x ^ (n + 2) / c
    rw [abs_le]; constructor <;> linarith

end
end PZL

namespace PZL
noncomputable section
open Finset

/-- integrate a bound: F 0 = 0, F' = G, |G| ≤ y^m/m! on [0,∞) ⇒ |F x| ≤ x^(m+1)/(m+1)! -/
lemma integ_bound (F G : ℝ → ℝ) (m : ℕ) (hF0 : F 0 = 0) (hd : ∀ y, HasDerivAt F (G y) y)
    (hG : ∀ y, 0 ≤ y → |G y| ≤ y ^ m / (m.factorial : ℝ)) :
    ∀ x, 0 ≤ x → |F x| ≤ x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  intro x hx
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have hmon : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      MonotoneOn (fun y => y ^ (m + 1) / ((m + 1).factorial : ℝ) + σ * F y) (Set.Ici 0) := by
    intro σ hσ
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => y ^ m / (m.factorial : ℝ) + σ * G y)
      (convex_Ici 0)
    · exact (((continuous_pow _).div_const _).add (continuous_const.mul hcont)).continuousOn
    · intro y _
      apply HasDerivAt.hasDerivWithinAt
      have h1 : HasDerivAt (fun y : ℝ => y ^ (m + 1) / ((m + 1).factorial : ℝ)) (y ^ m / (m.factorial : ℝ)) y := by
        refine ((hasDerivAt_pow (m + 1) y).div_const _).congr_deriv ?_
        rw [show m + 1 - 1 = m by omega, Nat.factorial_succ]; push_cast
        have : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      exact (h1.add ((hd y).const_mul σ))
    · intro y hy
      rw [interior_Ici] at hy
      have := hG y (le_of_lt hy)
      rw [abs_le] at this
      rcases hσ with rfl | rfl <;> linarith [this.1, this.2]
  have hp := hmon 1 (Or.inl rfl) (Set.mem_Ici.2 le_rfl) hx hx
  have hm := hmon (-1) (Or.inr rfl) (Set.mem_Ici.2 le_rfl) hx hx
  simp only [hF0, mul_zero, add_zero] at hp hm
  have hz : (0:ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) = 0 := by simp
  rw [hz] at hp hm
  rw [abs_le]; constructor <;> linarith

def Cs (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)
def Sn (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

lemma hasDerivAt_Sn (n : ℕ) (x : ℝ) : HasDerivAt (Sn n) (Cs n x) x := by
  unfold Sn Cs
  have := HasDerivAt.fun_sum (u := range n) (A := fun k y => (-1 : ℝ) ^ k * y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
    (A' := fun k => (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) (x := x) (fun k _ => by
      refine (((hasDerivAt_pow (2 * k + 1) x).const_mul _).div_const _).congr_deriv ?_
      rw [show 2 * k + 1 - 1 = 2 * k by omega, Nat.factorial_succ]; push_cast
      have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
      field_simp)
  simpa using this

lemma hasDerivAt_Cs (n : ℕ) (x : ℝ) : HasDerivAt (Cs (n + 1)) (-(Sn n x)) x := by
  have e : Cs (n + 1) = fun y => 1 + ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * y ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) := by
    funext y; unfold Cs; rw [sum_range_succ']; simp; ring
  rw [e]
  have := HasDerivAt.fun_sum (u := range n) (A := fun k y => (-1 : ℝ) ^ (k + 1) * y ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ))
    (A' := fun k => -((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) (x := x) (fun k _ => by
      refine (((hasDerivAt_pow (2 * k + 2) x).const_mul _).div_const _).congr_deriv ?_
      rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      have : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp; ring)
  refine ((hasDerivAt_const x (1:ℝ)).add this).congr_deriv ?_
  unfold Sn; rw [← sum_neg_distrib]; simp

lemma trig_taylor (n : ℕ) : ∀ x : ℝ, 0 ≤ x →
    |Real.cos x - Cs n x| ≤ x ^ (2 * n) / ((2 * n).factorial : ℝ) ∧
    |Real.sin x - Sn n x| ≤ x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  induction n with
  | zero =>
    intro x hx
    simp only [Cs, Sn, range_zero, sum_empty, sub_zero, mul_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one]
    exact ⟨by rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos x, Real.cos_le_one x],
      by rw [abs_le]; constructor <;> linarith [Real.sin_le hx, Real.neg_one_le_sin x, Real.sin_le_one x,
        show -x ≤ Real.sin x from by
          rcases le_or_gt x 1 with h | h
          · have := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three]); linarith
          · linarith [Real.neg_one_le_sin x]]⟩
  | succ n ih =>
    intro x hx
    -- sin bound at level n from cos bound at level n
    have hsin : ∀ y, 0 ≤ y → |Real.sin y - Sn n y| ≤ y ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
      fun y hy => (ih y hy).2
    have hcos2 := integ_bound (fun y => Real.cos y - Cs (n + 1) y) (fun y => -(Real.sin y - Sn n y)) (2 * n + 1)
      (by simp [Cs, sum_range_succ'])
      (fun y => by
        have := (Real.hasDerivAt_cos y).sub (hasDerivAt_Cs n y)
        exact this.congr_deriv (by ring))
      (fun y hy => by rw [abs_neg]; exact hsin y hy) x hx
    have hcos2' : ∀ y, 0 ≤ y → |Real.cos y - Cs (n + 1) y| ≤ y ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
      intro y hy
      have := integ_bound (fun y => Real.cos y - Cs (n + 1) y) (fun y => -(Real.sin y - Sn n y)) (2 * n + 1)
        (by simp [Cs, sum_range_succ'])
        (fun y => ((Real.hasDerivAt_cos y).sub (hasDerivAt_Cs n y)).congr_deriv (by ring))
        (fun y hy => by rw [abs_neg]; exact hsin y hy) y hy
      rwa [show 2 * n + 1 + 1 = 2 * (n + 1) by ring] at this
    refine ⟨hcos2' x hx, ?_⟩
    have := integ_bound (fun y => Real.sin y - Sn (n + 1) y) (fun y => Real.cos y - Cs (n + 1) y) (2 * (n + 1))
      (by simp [Sn])
      (fun y => (Real.hasDerivAt_sin y).sub (hasDerivAt_Sn (n + 1) y))
      hcos2' x hx
    exact this

end
end PZL

namespace PZL
noncomputable section
open Finset

def Mc (n : ℕ) (s : ℝ) : ℝ := ∫ u in (0:ℝ)..2, u ^ n * Real.cos (s * u)
def Ms (n : ℕ) (s : ℝ) : ℝ := ∫ u in (0:ℝ)..2, u ^ n * Real.sin (s * u)

lemma Mc_zero {s : ℝ} (hs : s ≠ 0) : Mc 0 s = Real.sin (2 * s) / s := by
  unfold Mc
  have : ∀ u ∈ Set.uIcc (0:ℝ) 2, HasDerivAt (fun u => Real.sin (s * u) / s) (u ^ 0 * Real.cos (s * u)) u := by
    intro u _
    have := ((Real.hasDerivAt_sin (s * u)).comp u ((hasDerivAt_id u).const_mul s)).div_const s
    refine this.congr_deriv ?_
    field_simp; try simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  rw [mul_comm s 2]

lemma Ms_zero {s : ℝ} (hs : s ≠ 0) : Ms 0 s = (1 - Real.cos (2 * s)) / s := by
  unfold Ms
  have : ∀ u ∈ Set.uIcc (0:ℝ) 2, HasDerivAt (fun u => -Real.cos (s * u) / s) (u ^ 0 * Real.sin (s * u)) u := by
    intro u _
    have := (((Real.hasDerivAt_cos (s * u)).comp u ((hasDerivAt_id u).const_mul s)).neg).div_const s
    refine this.congr_deriv ?_
    field_simp; try simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this (by apply Continuous.intervalIntegrable; fun_prop)]
  simp
  rw [mul_comm s 2]; ring

lemma Mc_succ {s : ℝ} (hs : s ≠ 0) (n : ℕ) :
    Mc (n + 1) s = (2 ^ (n + 1) * Real.sin (2 * s) - (n + 1) * Ms n s) / s := by
  unfold Mc Ms
  -- d/du [u^(n+1) sin(su)/s] = (n+1) u^n sin(su)/s + u^(n+1) cos(su)
  have hd : ∀ u ∈ Set.uIcc (0:ℝ) 2, HasDerivAt (fun u => u ^ (n + 1) * Real.sin (s * u) / s)
      (u ^ (n + 1) * Real.cos (s * u) + (n + 1) / s * (u ^ n * Real.sin (s * u))) u := by
    intro u _
    have h1 := hasDerivAt_pow (n + 1) u
    have h2 := (Real.hasDerivAt_sin (s * u)).comp u ((hasDerivAt_id u).const_mul s)
    refine ((h1.mul h2).div_const s).congr_deriv ?_
    simp; field_simp; ring
  have hi : IntervalIntegrable (fun u => u ^ (n + 1) * Real.cos (s * u) + (n + 1) / s * (u ^ n * Real.sin (s * u)))
      MeasureTheory.volume 0 2 := by apply Continuous.intervalIntegrable; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul] at this
  simp at this
  field_simp
  field_simp at this
  linarith

lemma Ms_succ {s : ℝ} (hs : s ≠ 0) (n : ℕ) :
    Ms (n + 1) s = (-(2 ^ (n + 1) * Real.cos (2 * s)) + (n + 1) * Mc n s) / s := by
  unfold Mc Ms
  have hd : ∀ u ∈ Set.uIcc (0:ℝ) 2, HasDerivAt (fun u => -(u ^ (n + 1) * Real.cos (s * u)) / s)
      (u ^ (n + 1) * Real.sin (s * u) - (n + 1) / s * (u ^ n * Real.cos (s * u))) u := by
    intro u _
    have h1 := hasDerivAt_pow (n + 1) u
    have h2 := (Real.hasDerivAt_cos (s * u)).comp u ((hasDerivAt_id u).const_mul s)
    refine ((h1.mul h2).neg.div_const s).congr_deriv ?_
    simp; field_simp; ring
  have hi : IntervalIntegrable (fun u => u ^ (n + 1) * Real.sin (s * u) - (n + 1) / s * (u ^ n * Real.cos (s * u)))
      MeasureTheory.volume 0 2 := by apply Continuous.intervalIntegrable; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul] at this
  simp at this
  field_simp
  field_simp at this
  linarith

end
end PZL

namespace PZL
noncomputable section
open Finset

def hP (w : ℝ) : ℝ := w ^ 3 * (20 - 10 * w + w ^ 2) / 30

lemma gP_sub (w : ℝ) : gP (2 - w) = hP w := by unfold gP hP; ring

def psi (k : ℕ) (u : ℝ) : ℝ := (2 - u) ^ k * gP u

@[fun_prop] lemma cont_psi (k : ℕ) : Continuous (psi k) := by unfold psi; exact (by fun_prop : Continuous fun u : ℝ => (2 - u) ^ k).mul continuous_gP

lemma psi_nonneg (k : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) : 0 ≤ psi k u :=
  mul_nonneg (pow_nonneg (by linarith) k) (gP_nonneg h0 h2)

def Ak (k : ℕ) (s : ℝ) : ℝ := ∫ u in (0:ℝ)..2, psi k u * Real.cos (s * u)
def Bk (k : ℕ) (s : ℝ) : ℝ := ∫ u in (0:ℝ)..2, psi k u * u * Real.sin (s * u)

lemma sub_int (F : ℝ → ℝ) : ∫ u in (0:ℝ)..2, F u = ∫ w in (0:ℝ)..2, F (2 - w) := by
  rw [intervalIntegral.integral_comp_sub_left]; norm_num

lemma ci {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f MeasureTheory.volume a b :=
  hf.intervalIntegrable a b

lemma Ak_eq (k : ℕ) (s : ℝ) : Ak k s =
    Real.cos (2 * s) * ((20 * Mc (k + 3) s - 10 * Mc (k + 4) s + Mc (k + 5) s) / 30) +
    Real.sin (2 * s) * ((20 * Ms (k + 3) s - 10 * Ms (k + 4) s + Ms (k + 5) s) / 30) := by
  unfold Ak Mc Ms
  rw [sub_int]
  have e : (fun w => psi k (2 - w) * Real.cos (s * (2 - w))) = fun w =>
      Real.cos (2 * s) / 30 * (20 * (w ^ (k + 3) * Real.cos (s * w)) - 10 * (w ^ (k + 4) * Real.cos (s * w)) +
        w ^ (k + 5) * Real.cos (s * w)) +
      Real.sin (2 * s) / 30 * (20 * (w ^ (k + 3) * Real.sin (s * w)) - 10 * (w ^ (k + 4) * Real.sin (s * w)) +
        w ^ (k + 5) * Real.sin (s * w)) := by
    funext w
    rw [show s * (2 - w) = 2 * s - s * w by ring, Real.cos_sub]
    unfold psi; rw [gP_sub]; unfold hP; ring
  rw [e]
  rw [intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma Bk_eq (k : ℕ) (s : ℝ) : Bk k s =
    Real.sin (2 * s) * ((40 * Mc (k + 3) s - 40 * Mc (k + 4) s + 12 * Mc (k + 5) s - Mc (k + 6) s) / 30) -
    Real.cos (2 * s) * ((40 * Ms (k + 3) s - 40 * Ms (k + 4) s + 12 * Ms (k + 5) s - Ms (k + 6) s) / 30) := by
  unfold Bk Mc Ms
  rw [sub_int]
  have e : (fun w => psi k (2 - w) * (2 - w) * Real.sin (s * (2 - w))) = fun w =>
      Real.sin (2 * s) / 30 * (40 * (w ^ (k + 3) * Real.cos (s * w)) - 40 * (w ^ (k + 4) * Real.cos (s * w)) +
        12 * (w ^ (k + 5) * Real.cos (s * w)) - w ^ (k + 6) * Real.cos (s * w)) -
      Real.cos (2 * s) / 30 * (40 * (w ^ (k + 3) * Real.sin (s * w)) - 40 * (w ^ (k + 4) * Real.sin (s * w)) +
        12 * (w ^ (k + 5) * Real.sin (s * w)) - w ^ (k + 6) * Real.sin (s * w)) := by
    funext w
    rw [show s * (2 - w) = 2 * s - s * w by ring, Real.sin_sub]
    unfold psi; rw [gP_sub]; unfold hP; ring
  rw [e]
  rw [intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma int_pow2 (n : ℕ) : ∫ w in (0:ℝ)..2, w ^ n = 2 ^ (n + 1) / (n + 1) := by
  rw [integral_pow]; simp

/-- ∫ psi k = W k -/
def Wk (k : ℕ) : ℝ := (20 * (2 ^ (k + 4) / (k + 4)) - 10 * (2 ^ (k + 5) / (k + 5)) + 2 ^ (k + 6) / (k + 6)) / 30

lemma int_psi (k : ℕ) : ∫ u in (0:ℝ)..2, psi k u = Wk k := by
  rw [sub_int]
  have e : (fun w => psi k (2 - w)) = fun w => (20 * w ^ (k + 3) - 10 * w ^ (k + 4) + w ^ (k + 5)) / 30 := by
    funext w; unfold psi; rw [gP_sub]; unfold hP; ring
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_pow2, int_pow2, int_pow2]
  unfold Wk; push_cast; ring

/-- ∫ psi k u * u^2 and u^3 -/
def W2 (k : ℕ) : ℝ := (80 * (2 ^ (k + 4) / (k + 4)) - 120 * (2 ^ (k + 5) / (k + 5)) + 64 * (2 ^ (k + 6) / (k + 6))
  - 14 * (2 ^ (k + 7) / (k + 7)) + 2 ^ (k + 8) / (k + 8)) / 30
def W3 (k : ℕ) : ℝ := (160 * (2 ^ (k + 4) / (k + 4)) - 320 * (2 ^ (k + 5) / (k + 5)) + 248 * (2 ^ (k + 6) / (k + 6))
  - 92 * (2 ^ (k + 7) / (k + 7)) + 16 * (2 ^ (k + 8) / (k + 8)) - 2 ^ (k + 9) / (k + 9)) / 30

lemma int_psi2 (k : ℕ) : ∫ u in (0:ℝ)..2, psi k u * u ^ 2 = W2 k := by
  rw [sub_int]
  have e : (fun w => psi k (2 - w) * (2 - w) ^ 2) = fun w => (80 * w ^ (k + 3) - 120 * w ^ (k + 4) + 64 * w ^ (k + 5)
      - 14 * w ^ (k + 6) + w ^ (k + 7)) / 30 := by
    funext w; unfold psi; rw [gP_sub]; unfold hP; ring
  rw [e, intervalIntegral.integral_div,
    intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, int_pow2]
  unfold W2; push_cast; ring

lemma int_psi3 (k : ℕ) : ∫ u in (0:ℝ)..2, psi k u * u ^ 3 = W3 k := by
  rw [sub_int]
  have e : (fun w => psi k (2 - w) * (2 - w) ^ 3) = fun w => (160 * w ^ (k + 3) - 320 * w ^ (k + 4) + 248 * w ^ (k + 5)
      - 92 * w ^ (k + 6) + 16 * w ^ (k + 7) - w ^ (k + 8)) / 30 := by
    funext w; unfold psi; rw [gP_sub]; unfold hP; ring
  rw [e, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
    intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, int_pow2]
  unfold W3; push_cast; ring

lemma cos_sub_one_le (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  rw [abs_le]; constructor <;> linarith [Real.one_sub_sq_div_two_le_cos (x := x), Real.cos_le_one x, sq_nonneg x]

lemma sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
    rcases h.eq_or_lt with h0 | h0
    · subst h0; simp
    · rw [abs_le]; constructor <;> linarith [Real.sin_le h, Real.sin_gt_sub_cube h0]
  · rw [abs_of_neg h]
    have h1 := Real.sin_le (x := -x) (by linarith)
    have h2 := Real.sin_gt_sub_cube (x := -x) (by linarith)
    rw [Real.sin_neg] at h1 h2
    rw [abs_le]; constructor <;> nlinarith

/-- second-order expansion of a cosine transform of a nonnegative weight -/
lemma expand (k : ℕ) (c δ : ℝ) :
    |Ak k (c + δ) - (Ak k c - δ * Bk k c)| ≤ δ ^ 2 / 2 * W2 k + |δ| ^ 3 / 6 * W3 k := by
  have hdiff : Ak k (c + δ) - (Ak k c - δ * Bk k c) =
      ∫ u in (0:ℝ)..2, psi k u * (Real.cos (c * u) * (Real.cos (δ * u) - 1) - Real.sin (c * u) * (Real.sin (δ * u) - δ * u)) := by
    unfold Ak Bk
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _),
      ← intervalIntegral.integral_sub (ci (by fun_prop) _ _) (ci (by fun_prop) _ _)]
    · congr 1; funext u
      rw [show (c + δ) * u = c * u + δ * u by ring, Real.cos_add]; ring
    all_goals exact ci ((cont_psi k).mul (by fun_prop)) _ _
  rw [hdiff]
  have hW : δ ^ 2 / 2 * W2 k + |δ| ^ 3 / 6 * W3 k =
      ∫ u in (0:ℝ)..2, psi k u * (δ ^ 2 / 2 * u ^ 2 + |δ| ^ 3 / 6 * u ^ 3) := by
    rw [← int_psi2, ← int_psi3, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ci (by fun_prop) _ _) (ci (by fun_prop) _ _)]
    · congr 1; funext u; ring
    all_goals exact ci (by have := cont_psi k; fun_prop) _ _
  rw [hW]
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) ?_
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact ci (by have := cont_psi k; fun_prop) _ _
  · exact ci (by have := cont_psi k; fun_prop) _ _
  · intro u hu
    have hp := psi_nonneg k hu.1 hu.2
    rw [abs_mul, abs_of_nonneg hp]
    apply mul_le_mul_of_nonneg_left _ hp
    have h1 := cos_sub_one_le (δ * u)
    have h2 := sin_sub_le (δ * u)
    have hc := Real.abs_cos_le_one (c * u)
    have hs := Real.abs_sin_le_one (c * u)
    calc |Real.cos (c * u) * (Real.cos (δ * u) - 1) - Real.sin (c * u) * (Real.sin (δ * u) - δ * u)|
        ≤ |Real.cos (c * u)| * |Real.cos (δ * u) - 1| + |Real.sin (c * u)| * |Real.sin (δ * u) - δ * u| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ 1 * ((δ * u) ^ 2 / 2) + 1 * (|δ * u| ^ 3 / 6) := by
          gcongr
      _ = _ := by rw [abs_mul, abs_of_nonneg hu.1]; ring

def mk (k : ℕ) (s : ℝ) : ℝ := ∫ u in (0:ℝ)..2, (2 - u) ^ k * ff s u

lemma c0_eq (s : ℝ) : c0 s = Ak 0 s := by
  unfold c0 Ak psi; congr 1; funext u; ring

lemma mk_eq (k : ℕ) (s : ℝ) : mk k s = 8 / 9 * Ak k s - Ak 0 s * Wk k := by
  rw [← int_psi, ← c0_eq]
  unfold mk ff Ak
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (ci (by have := cont_psi k; fun_prop) _ _) (ci (by have := cont_psi k; fun_prop) _ _)]
  congr 1; funext u; unfold psi; ring

end
end PZL

namespace PZL
noncomputable section
open Finset

def beta (i : ℕ) (s : ℝ) : ℝ :=
  match i with
  | 0 => (1:ℝ) * mk 1 s - (0:ℝ)
  | 1 => (1:ℝ) * mk 1 s + (-5/96:ℝ) * mk 2 s - (0:ℝ)
  | 2 => (1:ℝ) * mk 1 s + (-5/48:ℝ) * mk 2 s + (25/6336:ℝ) * mk 3 s - (0:ℝ)
  | 3 => (1:ℝ) * mk 1 s + (-5/32:ℝ) * mk 2 s + (25/2112:ℝ) * mk 3 s + (-25/67584:ℝ) * mk 4 s - (0:ℝ)
  | 4 => (1:ℝ) * mk 1 s + (-5/24:ℝ) * mk 2 s + (25/1056:ℝ) * mk 3 s + (-25/16896:ℝ) * mk 4 s + (25/608256:ℝ) * mk 5 s - (0:ℝ)
  | 5 => (1:ℝ) * mk 1 s + (-25/96:ℝ) * mk 2 s + (125/3168:ℝ) * mk 3 s + (-125/33792:ℝ) * mk 4 s + (125/608256:ℝ) * mk 5 s + (-625/116785152:ℝ) * mk 6 s - (0:ℝ)
  | 6 => (1:ℝ) * mk 1 s + (-5/16:ℝ) * mk 2 s + (125/2112:ℝ) * mk 3 s + (-125/16896:ℝ) * mk 4 s + (125/202752:ℝ) * mk 5 s + (-625/19464192:ℝ) * mk 6 s + (3125/3814981632:ℝ) * mk 7 s - (0:ℝ)
  | 7 => (1:ℝ) * mk 1 s + (-35/96:ℝ) * mk 2 s + (175/2112:ℝ) * mk 3 s + (-875/67584:ℝ) * mk 4 s + (875/608256:ℝ) * mk 5 s + (-4375/38928384:ℝ) * mk 6 s + (3125/544997376:ℝ) * mk 7 s + (-15625/104639496192:ℝ) * mk 8 s - (0:ℝ)
  | 8 => (1:ℝ) * mk 1 s + (-5/12:ℝ) * mk 2 s + (175/1584:ℝ) * mk 3 s + (-175/8448:ℝ) * mk 4 s + (875/304128:ℝ) * mk 5 s + (-4375/14598144:ℝ) * mk 6 s + (3125/136249344:ℝ) * mk 7 s + (-15625/13079937024:ℝ) * mk 8 s + (15625/470877732864:ℝ) * mk 9 s - (0:ℝ)
  | 9 => (1:ℝ) * mk 1 s + (-15/32:ℝ) * mk 2 s + (25/176:ℝ) * mk 3 s + (-175/5632:ℝ) * mk 4 s + (175/33792:ℝ) * mk 5 s + (-4375/6488064:ℝ) * mk 6 s + (3125/45416448:ℝ) * mk 7 s + (-15625/2906652672:ℝ) * mk 8 s + (15625/52319748096:ℝ) * mk 9 s + (-15625/1674231939072:ℝ) * mk 10 s - (0:ℝ)
  | 10 => (1:ℝ) * mk 1 s + (-25/48:ℝ) * mk 2 s + (125/704:ℝ) * mk 3 s + (-125/2816:ℝ) * mk 4 s + (875/101376:ℝ) * mk 5 s + (-4375/3244032:ℝ) * mk 6 s + (15625/90832896:ℝ) * mk 7 s + (-78125/4359979008:ℝ) * mk 8 s + (78125/52319748096:ℝ) * mk 9 s + (-78125/837115969536:ℝ) * mk 10 s - (78125/34143234048:ℝ)
  | 11 => (1:ℝ) * mk 1 s + (-55/96:ℝ) * mk 2 s + (125/576:ℝ) * mk 3 s + (-125/2048:ℝ) * mk 4 s + (125/9216:ℝ) * mk 5 s + (-4375/1769472:ℝ) * mk 6 s + (3125/8257536:ℝ) * mk 7 s + (-78125/1585446912:ℝ) * mk 8 s + (78125/14269022208:ℝ) * mk 9 s + (-78125/152202903552:ℝ) * mk 10 s - (78125/3103930368:ℝ)
  | 12 => (1:ℝ) * mk 1 s + (-5/8:ℝ) * mk 2 s + (25/96:ℝ) * mk 3 s + (-125/1536:ℝ) * mk 4 s + (125/6144:ℝ) * mk 5 s + (-625/147456:ℝ) * mk 6 s + (3125/4128768:ℝ) * mk 7 s + (-15625/132120576:ℝ) * mk 8 s + (78125/4756340736:ℝ) * mk 9 s + (-78125/38050725888:ℝ) * mk 10 s - (78125/517321728:ℝ)
  | _ => 0

def bern (i : ℕ) (b : ℝ) : ℝ := (Nat.choose 12 i : ℝ) * (4 * b / 5) ^ i * (1 - 4 * b / 5) ^ (12 - i)

lemma bern_id (b s : ℝ) :
    (-((-b) ^ 1 / (1:ℝ))) * mk 1 s + (-((-b) ^ 2 / (2:ℝ))) * mk 2 s + (-((-b) ^ 3 / (6:ℝ))) * mk 3 s + (-((-b) ^ 4 / (24:ℝ))) * mk 4 s + (-((-b) ^ 5 / (120:ℝ))) * mk 5 s + (-((-b) ^ 6 / (720:ℝ))) * mk 6 s + (-((-b) ^ 7 / (5040:ℝ))) * mk 7 s + (-((-b) ^ 8 / (40320:ℝ))) * mk 8 s + (-((-b) ^ 9 / (362880:ℝ))) * mk 9 s + (-((-b) ^ 10 / (3628800:ℝ))) * mk 10 s - b ^ 11 * (1024/63149625:ℝ) =
    b * (bern 0 b * beta 0 s + bern 1 b * beta 1 s + bern 2 b * beta 2 s + bern 3 b * beta 3 s + bern 4 b * beta 4 s + bern 5 b * beta 5 s + bern 6 b * beta 6 s + bern 7 b * beta 7 s + bern 8 b * beta 8 s + bern 9 b * beta 9 s + bern 10 b * beta 10 s + bern 11 b * beta 11 s + bern 12 b * beta 12 s) := by
  simp only [bern, beta]
  norm_num [Nat.choose]
  ring

end
end PZL

namespace PZL
noncomputable section
open Finset

lemma gP_le_m {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : gP u ≤ 16 / 15 := by
  rw [gP_expanded]
  have h : 0 ≤ u ^ 2 * ((2 - u) * 20 + u ^ 3) := by
    have h1 : 0 ≤ 2 - u := by linarith
    positivity
  linarith

lemma abs_c0 (s : ℝ) : |c0 s| ≤ 8 / 9 := by
  unfold c0
  rw [← int_gP]
  refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) ?_
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact ci (by fun_prop) _ _
  · exact ci continuous_gP _ _
  · intro u hu
    rw [abs_mul, abs_of_nonneg (gP_nonneg hu.1 hu.2)]
    exact mul_le_of_le_one_left (gP_nonneg hu.1 hu.2) (Real.abs_cos_le_one _)

lemma abs_ff (s : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : |ff s u| ≤ 256 / 135 := by
  unfold ff
  rw [abs_mul, abs_of_nonneg (gP_nonneg hu0 hu2)]
  have h1 : |8 / 9 * Real.cos (s * u) - c0 s| ≤ 16 / 9 := by
    have := abs_c0 s
    have := Real.abs_cos_le_one (s * u)
    rw [abs_le] at *
    constructor <;> nlinarith
  have h2 := gP_le_m hu0 hu2
  calc |8 / 9 * Real.cos (s * u) - c0 s| * gP u ≤ 16 / 9 * (16 / 15) :=
        mul_le_mul h1 h2 (gP_nonneg hu0 hu2) (by norm_num)
    _ = 256 / 135 := by norm_num

lemma J_lower (b s : ℝ) (hb : 0 ≤ b) :
    (-((-b) ^ 1 / (1:ℝ))) * mk 1 s + (-((-b) ^ 2 / (2:ℝ))) * mk 2 s + (-((-b) ^ 3 / (6:ℝ))) * mk 3 s + (-((-b) ^ 4 / (24:ℝ))) * mk 4 s + (-((-b) ^ 5 / (120:ℝ))) * mk 5 s + (-((-b) ^ 6 / (720:ℝ))) * mk 6 s + (-((-b) ^ 7 / (5040:ℝ))) * mk 7 s + (-((-b) ^ 8 / (40320:ℝ))) * mk 8 s + (-((-b) ^ 9 / (362880:ℝ))) * mk 9 s + (-((-b) ^ 10 / (3628800:ℝ))) * mk 10 s - b ^ 11 * (1024/63149625:ℝ) ≤
      ∫ u in (0:ℝ)..2, (1 - Real.exp (-(b * (2 - u)))) * ff s u := by
  have hcf := cont_ff s
  have h1 : ∀ u : ℝ, 1 - Real.exp (-(b * (2 - u))) =
      (∑ k ∈ range 10, (-((-b) ^ (k + 1) / ((k + 1).factorial : ℝ))) * (2 - u) ^ (k + 1)) - Rt 10 (b * (2 - u)) := by
    intro u
    unfold Rt Pt
    rw [sum_range_succ' _ 10]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have : ∀ k ∈ range 10, (-(b * (2 - u))) ^ (k + 1) / ((k + 1).factorial : ℝ) =
        -(-((-b) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (2 - u) ^ (k + 1)) := by
      intro k _; rw [show -(b * (2 - u)) = (-b) * (2 - u) by ring, mul_pow]; ring
    rw [sum_congr rfl this, sum_neg_distrib]; ring
  have hR : Continuous fun u : ℝ => Rt 10 (b * (2 - u)) := by unfold Rt Pt; fun_prop
  have hsplit : ∫ u in (0:ℝ)..2, (1 - Real.exp (-(b * (2 - u)))) * ff s u =
      (∑ k ∈ range 10, (-((-b) ^ (k + 1) / ((k + 1).factorial : ℝ))) * mk (k + 1) s) -
        ∫ u in (0:ℝ)..2, Rt 10 (b * (2 - u)) * ff s u := by
    simp_rw [h1, sub_mul, Finset.sum_mul]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_finset_sum]
    · congr 1
      apply sum_congr rfl; intro k _
      unfold mk
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext u; ring
    · intro k _; apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  have hrem : |∫ u in (0:ℝ)..2, Rt 10 (b * (2 - u)) * ff s u| ≤ b ^ 11 * (1024/63149625:ℝ) := by
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) ?_
    have hbound : ∫ u in (0:ℝ)..2, (b * (2 - u)) ^ 11 / ((11).factorial : ℝ) * (256 / 135) = b ^ 11 * (1024/63149625:ℝ) := by
      have e : (fun u : ℝ => (b * (2 - u)) ^ 11 / ((11).factorial : ℝ) * (256 / 135)) =
          fun u => (b ^ 11 / ((11).factorial : ℝ) * (256 / 135)) * (2 - u) ^ 11 := by funext u; ring
      rw [e, intervalIntegral.integral_const_mul, sub_int (fun u => (2 - u) ^ 11)]
      simp only [sub_sub_cancel]
      rw [int_pow2]; norm_num [Nat.factorial]; ring
    rw [← hbound]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact ci (by have := hR.mul hcf; fun_prop) _ _
    · exact ci (by fun_prop) _ _
    · intro u hu
      have hx : 0 ≤ b * (2 - u) := mul_nonneg hb (by linarith [hu.2])
      rw [abs_mul]
      exact mul_le_mul (Rt_bound 10 _ hx) (abs_ff s hu.1 hu.2) (abs_nonneg _) (by positivity)
  rw [hsplit]
  have hsum : (∑ k ∈ range 10, (-((-b) ^ (k + 1) / ((k + 1).factorial : ℝ))) * mk (k + 1) s) =
      (-((-b) ^ 1 / (1:ℝ))) * mk 1 s + (-((-b) ^ 2 / (2:ℝ))) * mk 2 s + (-((-b) ^ 3 / (6:ℝ))) * mk 3 s + (-((-b) ^ 4 / (24:ℝ))) * mk 4 s + (-((-b) ^ 5 / (120:ℝ))) * mk 5 s + (-((-b) ^ 6 / (720:ℝ))) * mk 6 s + (-((-b) ^ 7 / (5040:ℝ))) * mk 7 s + (-((-b) ^ 8 / (40320:ℝ))) * mk 8 s + (-((-b) ^ 9 / (362880:ℝ))) * mk 9 s + (-((-b) ^ 10 / (3628800:ℝ))) * mk 10 s := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  rw [hsum]
  have := (abs_le.1 hrem).2
  linarith

lemma J_nonneg (b s : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ 5 / 4) (hβ : ∀ i ≤ 12, 0 ≤ beta i s) :
    0 ≤ ∫ u in (0:ℝ)..2, (1 - Real.exp (-(b * (2 - u)))) * ff s u := by
  refine le_trans ?_ (J_lower b s hb0)
  rw [bern_id]
  have hy0 : 0 ≤ 4 * b / 5 := by positivity
  have hy1 : 0 ≤ 1 - 4 * b / 5 := by linarith
  have hB : ∀ i, 0 ≤ bern i b := fun i => by unfold bern; positivity
  apply mul_nonneg hb0
  have := fun i (h : i ≤ 12) => mul_nonneg (hB i) (hβ i h)
  linarith [this 0 (by norm_num), this 1 (by norm_num), this 2 (by norm_num), this 3 (by norm_num),
    this 4 (by norm_num), this 5 (by norm_num), this 6 (by norm_num), this 7 (by norm_num),
    this 8 (by norm_num), this 9 (by norm_num), this 10 (by norm_num), this 11 (by norm_num),
    this 12 (by norm_num)]

end
end PZL

namespace PZL
noncomputable section

lemma final_of_cells (hcells : ∀ s : ℝ, Real.pi / 2 < s → s < 8 → ∀ i ≤ 12, 0 ≤ beta i s)
    (b t : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ 5 / 4)
    (ht1 : Real.pi / 2 < |t|) (ht8 : |t| < 8) :
    (Gc (((-b : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re / GR (-b) ≤
      (Gc (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re / GR 0 := by
  set s := |t| with hs
  have hcos : ∀ u : ℝ, Real.cos (t * u) = Real.cos (s * u) := fun u => by
    rcases le_total 0 t with h | h
    · rw [hs, abs_of_nonneg h]
    · rw [hs, abs_of_nonpos h, neg_mul, Real.cos_neg]
  have h0 : (Gc (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re = c0 s := by
    rw [Gc_re_eq]; unfold c0; congr 1; funext u; rw [hcos u]; simp
  have hb' : (Gc (((-b : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
      ∫ u in (0:ℝ)..2, Real.exp (b * u) * Real.cos (s * u) * gP u := by
    rw [Gc_re_eq]; congr 1; funext u; rw [hcos u, neg_neg]
  rw [h0, hb', GR_zero, div_le_div_iff₀ (GR_pos _) (by norm_num)]
  have hk := key b s
  have hJ := J_nonneg b s hb0 hb (hcells s ht1 ht8)
  have he := Real.exp_pos (2 * b)
  nlinarith [mul_nonneg he.le hJ]

end
end PZL

namespace PZL
noncomputable section
open Finset

lemma trig_base (x C S eC eS : ℝ) (hx : 0 ≤ x)
    (hC : |Cs 13 x - C| + x ^ 26 / ((26).factorial : ℝ) ≤ eC)
    (hS : |Sn 13 x - S| + x ^ 27 / ((27).factorial : ℝ) ≤ eS) :
    |Real.cos x - C| ≤ eC ∧ |Real.sin x - S| ≤ eS := by
  have h := trig_taylor 13 x hx
  constructor
  · calc |Real.cos x - C| ≤ |Real.cos x - Cs 13 x| + |Cs 13 x - C| := abs_sub_le _ _ _
      _ ≤ _ := by have := h.1; norm_num at this ⊢; linarith
  · calc |Real.sin x - S| ≤ |Real.sin x - Sn 13 x| + |Sn 13 x - S| := abs_sub_le _ _ _
      _ ≤ _ := by have := h.2; norm_num at this ⊢; linarith

lemma ab_mul (X Y x y eX eY : ℝ) (hX : |X - x| ≤ eX) (hY : |Y - y| ≤ eY) :
    |X * Y - x * y| ≤ |x| * eY + |y| * eX + eX * eY := by
  have e : X * Y - x * y = x * (Y - y) + y * (X - x) + (X - x) * (Y - y) := by ring
  rw [e]
  calc _ ≤ |x * (Y - y)| + |y * (X - x)| + |(X - x) * (Y - y)| := abs_add_three _ _ _
    _ = |x| * |Y - y| + |y| * |X - x| + |X - x| * |Y - y| := by simp [abs_mul]
    _ ≤ _ := by
      have a1 := abs_nonneg x; have a2 := abs_nonneg y
      have a3 := abs_nonneg (X - x); have a4 := abs_nonneg (Y - y)
      nlinarith [mul_le_mul_of_nonneg_left hY a1, mul_le_mul_of_nonneg_left hX a2,
        mul_le_mul hX hY a4 (le_trans a3 hX)]

lemma dbl (y C S eC eS C' S' eC' eS' : ℝ) (h1 : |Real.cos y - C| ≤ eC) (h2 : |Real.sin y - S| ≤ eS)
    (hc : 2 * (|C| * eC + |C| * eC + eC * eC) + |2 * (C * C) - 1 - C'| ≤ eC')
    (hs : 2 * (|S| * eC + |C| * eS + eS * eC) + |2 * (S * C) - S'| ≤ eS') :
    |Real.cos (2 * y) - C'| ≤ eC' ∧ |Real.sin (2 * y) - S'| ≤ eS' := by
  constructor
  · have p := ab_mul _ _ _ _ _ _ h1 h1
    rw [Real.cos_two_mul]
    calc |2 * Real.cos y ^ 2 - 1 - C'| ≤ |2 * (Real.cos y * Real.cos y - C * C)| + |2 * (C * C) - 1 - C'| := by
          have : 2 * Real.cos y ^ 2 - 1 - C' = 2 * (Real.cos y * Real.cos y - C * C) + (2 * (C * C) - 1 - C') := by ring
          rw [this]; exact abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; norm_num; linarith
  · have p := ab_mul _ _ _ _ _ _ h2 h1
    rw [Real.sin_two_mul]
    have : 2 * Real.sin y * Real.cos y - S' = 2 * (Real.sin y * Real.cos y - S * C) + (2 * (S * C) - S') := by ring
    rw [this]
    calc _ ≤ |2 * (Real.sin y * Real.cos y - S * C)| + |2 * (S * C) - S'| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; norm_num; linarith

lemma mc0 (c S eS x e : ℝ) (hc : 0 < c) (hS : |Real.sin (2 * c) - S| ≤ eS)
    (h : eS / c + |S / c - x| ≤ e) : |Mc 0 c - x| ≤ e := by
  rw [Mc_zero hc.ne']
  have : Real.sin (2 * c) / c - x = (Real.sin (2 * c) - S) / c + (S / c - x) := by field_simp; ring
  rw [this]
  calc _ ≤ |(Real.sin (2 * c) - S) / c| + |S / c - x| := abs_add_le _ _
    _ ≤ eS / c + |S / c - x| := by
        rw [abs_div, abs_of_pos hc]; gcongr
    _ ≤ e := h

lemma ms0 (c C eC x e : ℝ) (hc : 0 < c) (hC : |Real.cos (2 * c) - C| ≤ eC)
    (h : eC / c + |(1 - C) / c - x| ≤ e) : |Ms 0 c - x| ≤ e := by
  rw [Ms_zero hc.ne']
  have : (1 - Real.cos (2 * c)) / c - x = -((Real.cos (2 * c) - C) / c) + ((1 - C) / c - x) := by field_simp; ring
  rw [this]
  calc _ ≤ |-((Real.cos (2 * c) - C) / c)| + |(1 - C) / c - x| := abs_add_le _ _
    _ ≤ eC / c + |(1 - C) / c - x| := by
        rw [abs_neg, abs_div, abs_of_pos hc]; gcongr
    _ ≤ e := h

lemma mcs (n : ℕ) (c S eS y ey x e : ℝ) (hc : 0 < c) (hS : |Real.sin (2 * c) - S| ≤ eS)
    (hy : |Ms n c - y| ≤ ey)
    (h : (2 ^ (n + 1) * eS + (n + 1) * ey) / c + |(2 ^ (n + 1) * S - (n + 1) * y) / c - x| ≤ e) :
    |Mc (n + 1) c - x| ≤ e := by
  rw [Mc_succ hc.ne']
  have : (2 ^ (n + 1) * Real.sin (2 * c) - (↑n + 1) * Ms n c) / c - x =
      (2 ^ (n + 1) * (Real.sin (2 * c) - S) - (n + 1) * (Ms n c - y)) / c +
        ((2 ^ (n + 1) * S - (n + 1) * y) / c - x) := by field_simp; ring
  rw [this]
  refine le_trans (abs_add_le _ _) (le_trans ?_ h)
  gcongr
  rw [abs_div, abs_of_pos hc]
  gcongr
  calc _ ≤ |2 ^ (n + 1) * (Real.sin (2 * c) - S)| + |(n + 1) * (Ms n c - y)| := abs_sub _ _
    _ = 2 ^ (n + 1) * |Real.sin (2 * c) - S| + (n + 1) * |Ms n c - y| := by
        rw [abs_mul, abs_mul, abs_of_pos (pow_pos two_pos _), abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]
    _ ≤ _ := by gcongr

lemma msc (n : ℕ) (c C eC y ey x e : ℝ) (hc : 0 < c) (hC : |Real.cos (2 * c) - C| ≤ eC)
    (hy : |Mc n c - y| ≤ ey)
    (h : (2 ^ (n + 1) * eC + (n + 1) * ey) / c + |(-(2 ^ (n + 1) * C) + (n + 1) * y) / c - x| ≤ e) :
    |Ms (n + 1) c - x| ≤ e := by
  rw [Ms_succ hc.ne']
  have : (-(2 ^ (n + 1) * Real.cos (2 * c)) + (↑n + 1) * Mc n c) / c - x =
      (-(2 ^ (n + 1) * (Real.cos (2 * c) - C)) + (n + 1) * (Mc n c - y)) / c +
        ((-(2 ^ (n + 1) * C) + (n + 1) * y) / c - x) := by field_simp; ring
  rw [this]
  refine le_trans (abs_add_le _ _) (le_trans ?_ h)
  gcongr
  rw [abs_div, abs_of_pos hc]
  gcongr
  calc _ ≤ |-(2 ^ (n + 1) * (Real.cos (2 * c) - C))| + |(n + 1) * (Mc n c - y)| := abs_add_le _ _
    _ = 2 ^ (n + 1) * |Real.cos (2 * c) - C| + (n + 1) * |Mc n c - y| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (pow_pos two_pos _), abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]
    _ ≤ _ := by gcongr

lemma lin_abs {X x e : ℝ} (h : |X - x| ≤ e) : x - e ≤ X ∧ X ≤ x + e := by
  rw [abs_le] at h; constructor <;> linarith

end
end PZL

namespace PZL
noncomputable section
open Finset

lemma Ak_num (k : ℕ) (c C S eC eS x3 x4 x5 y3 y4 y5 e3 e4 e5 f3 f4 f5 a e : ℝ)
    (hC : |Real.cos (2 * c) - C| ≤ eC) (hS : |Real.sin (2 * c) - S| ≤ eS)
    (h3 : |Mc (k + 3) c - x3| ≤ e3) (h4 : |Mc (k + 4) c - x4| ≤ e4) (h5 : |Mc (k + 5) c - x5| ≤ e5)
    (g3 : |Ms (k + 3) c - y3| ≤ f3) (g4 : |Ms (k + 4) c - y4| ≤ f4) (g5 : |Ms (k + 5) c - y5| ≤ f5)
    (h : |C| * ((20 * e3 + 10 * e4 + e5) / 30) + |(20 * x3 - 10 * x4 + x5) / 30| * eC + eC * ((20 * e3 + 10 * e4 + e5) / 30)
      + (|S| * ((20 * f3 + 10 * f4 + f5) / 30) + |(20 * y3 - 10 * y4 + y5) / 30| * eS + eS * ((20 * f3 + 10 * f4 + f5) / 30))
      + |C * ((20 * x3 - 10 * x4 + x5) / 30) + S * ((20 * y3 - 10 * y4 + y5) / 30) - a| ≤ e) :
    |Ak k c - a| ≤ e := by
  rw [Ak_eq]
  have hp : |(20 * Mc (k + 3) c - 10 * Mc (k + 4) c + Mc (k + 5) c) / 30 - (20 * x3 - 10 * x4 + x5) / 30|
      ≤ (20 * e3 + 10 * e4 + e5) / 30 := by
    rw [abs_le] at h3 h4 h5 ⊢; constructor <;> linarith
  have hq : |(20 * Ms (k + 3) c - 10 * Ms (k + 4) c + Ms (k + 5) c) / 30 - (20 * y3 - 10 * y4 + y5) / 30|
      ≤ (20 * f3 + 10 * f4 + f5) / 30 := by
    rw [abs_le] at g3 g4 g5 ⊢; constructor <;> linarith
  have p1 := ab_mul _ _ _ _ _ _ hC hp
  have p2 := ab_mul _ _ _ _ _ _ hS hq
  have p3 := abs_nonneg (C * ((20 * x3 - 10 * x4 + x5) / 30) + S * ((20 * y3 - 10 * y4 + y5) / 30) - a)
  have p4 := le_abs_self (C * ((20 * x3 - 10 * x4 + x5) / 30) + S * ((20 * y3 - 10 * y4 + y5) / 30) - a)
  have p5 := neg_abs_le (C * ((20 * x3 - 10 * x4 + x5) / 30) + S * ((20 * y3 - 10 * y4 + y5) / 30) - a)
  rw [abs_le] at p1 p2 ⊢; constructor <;> linarith

lemma Bk_num (k : ℕ) (c C S eC eS x3 x4 x5 x6 y3 y4 y5 y6 e3 e4 e5 e6 f3 f4 f5 f6 a e : ℝ)
    (hC : |Real.cos (2 * c) - C| ≤ eC) (hS : |Real.sin (2 * c) - S| ≤ eS)
    (h3 : |Mc (k + 3) c - x3| ≤ e3) (h4 : |Mc (k + 4) c - x4| ≤ e4) (h5 : |Mc (k + 5) c - x5| ≤ e5)
    (h6 : |Mc (k + 6) c - x6| ≤ e6)
    (g3 : |Ms (k + 3) c - y3| ≤ f3) (g4 : |Ms (k + 4) c - y4| ≤ f4) (g5 : |Ms (k + 5) c - y5| ≤ f5)
    (g6 : |Ms (k + 6) c - y6| ≤ f6)
    (h : |S| * ((40 * e3 + 40 * e4 + 12 * e5 + e6) / 30) + |(40 * x3 - 40 * x4 + 12 * x5 - x6) / 30| * eS
        + eS * ((40 * e3 + 40 * e4 + 12 * e5 + e6) / 30)
      + (|C| * ((40 * f3 + 40 * f4 + 12 * f5 + f6) / 30) + |(40 * y3 - 40 * y4 + 12 * y5 - y6) / 30| * eC
        + eC * ((40 * f3 + 40 * f4 + 12 * f5 + f6) / 30))
      + |S * ((40 * x3 - 40 * x4 + 12 * x5 - x6) / 30) - C * ((40 * y3 - 40 * y4 + 12 * y5 - y6) / 30) - a| ≤ e) :
    |Bk k c - a| ≤ e := by
  rw [Bk_eq]
  have hp : |(40 * Mc (k + 3) c - 40 * Mc (k + 4) c + 12 * Mc (k + 5) c - Mc (k + 6) c) / 30
      - (40 * x3 - 40 * x4 + 12 * x5 - x6) / 30| ≤ (40 * e3 + 40 * e4 + 12 * e5 + e6) / 30 := by
    rw [abs_le] at h3 h4 h5 h6 ⊢; constructor <;> linarith
  have hq : |(40 * Ms (k + 3) c - 40 * Ms (k + 4) c + 12 * Ms (k + 5) c - Ms (k + 6) c) / 30
      - (40 * y3 - 40 * y4 + 12 * y5 - y6) / 30| ≤ (40 * f3 + 40 * f4 + 12 * f5 + f6) / 30 := by
    rw [abs_le] at g3 g4 g5 g6 ⊢; constructor <;> linarith
  have p1 := ab_mul _ _ _ _ _ _ hS hp
  have p2 := ab_mul _ _ _ _ _ _ hC hq
  have p4 := le_abs_self (S * ((40 * x3 - 40 * x4 + 12 * x5 - x6) / 30) - C * ((40 * y3 - 40 * y4 + 12 * y5 - y6) / 30) - a)
  have p5 := neg_abs_le (S * ((40 * x3 - 40 * x4 + 12 * x5 - x6) / 30) - C * ((40 * y3 - 40 * y4 + 12 * y5 - y6) / 30) - a)
  rw [abs_le] at p1 p2 ⊢; constructor <;> linarith

lemma cellk (k : ℕ) (c s h α β ea eb ε : ℝ) (hs : |s - c| ≤ h)
    (ha : |Ak k c - α| ≤ ea) (hb : |Bk k c - β| ≤ eb) (hW2 : 0 ≤ W2 k) (hW3 : 0 ≤ W3 k)
    (hε : h ^ 2 / 2 * W2 k + h ^ 3 / 6 * W3 k + ea + h * eb ≤ ε) :
    α - (s - c) * β - ε ≤ Ak k s ∧ Ak k s ≤ α - (s - c) * β + ε := by
  have e := expand k c (s - c)
  rw [show c + (s - c) = s by ring] at e
  have h0 : 0 ≤ h := le_trans (abs_nonneg _) hs
  have d2 : (s - c) ^ 2 ≤ h ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have d3 : |s - c| ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hs 3
  have q2 : (s - c) ^ 2 / 2 * W2 k ≤ h ^ 2 / 2 * W2 k := by gcongr
  have q3 : |s - c| ^ 3 / 6 * W3 k ≤ h ^ 3 / 6 * W3 k := by gcongr
  have pb : |s - c| * |Bk k c - β| ≤ h * eb := mul_le_mul hs hb (abs_nonneg _) h0
  have pb' : |(s - c) * (Bk k c - β)| ≤ h * eb := by rw [abs_mul]; exact pb
  rw [abs_le] at e ha pb'
  constructor <;> nlinarith

end
end PZL

namespace PZL
open Finset

def rnd (x : ℚ) : ℚ := ((x * 2 ^ 120).floor : ℚ) / 2 ^ 120
def rup (x : ℚ) : ℚ := -(((-x) * 2 ^ 120).floor : ℚ) / 2 ^ 120
def qabs (x : ℚ) : ℚ := if x < 0 then -x else x

def CsQ (n : ℕ) (x : ℚ) : ℚ := ∑ k ∈ range n, (-1 : ℚ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℚ)
def SnQ (n : ℕ) (x : ℚ) : ℚ := ∑ k ∈ range n, (-1 : ℚ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℚ)

/-- (C, S, eC, eS) -/
def trig0 (x : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (rnd (CsQ 13 x), rnd (SnQ 13 x),
   rup (qabs (CsQ 13 x - rnd (CsQ 13 x)) + x ^ 26 / ((26).factorial : ℚ)),
   rup (qabs (SnQ 13 x - rnd (SnQ 13 x)) + x ^ 27 / ((27).factorial : ℚ)))

def dblS (t : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (rnd (2 * (t.1 * t.1) - 1), rnd (2 * (t.2.1 * t.1)),
   rup (2 * (qabs t.1 * t.2.2.1 + qabs t.1 * t.2.2.1 + t.2.2.1 * t.2.2.1)
      + qabs (2 * (t.1 * t.1) - 1 - rnd (2 * (t.1 * t.1) - 1))),
   rup (2 * (qabs t.2.1 * t.2.2.1 + qabs t.1 * t.2.2.2 + t.2.2.2 * t.2.2.1)
      + qabs (2 * (t.2.1 * t.1) - rnd (2 * (t.2.1 * t.1)))))

def trigT (c : ℚ) : ℚ × ℚ × ℚ × ℚ := dblS (dblS (dblS (dblS (trig0 (c / 8)))))

/-- moments (x, e, y, f): Mc ≈ x ± e, Ms ≈ y ± f -/
def momS (c : ℚ) (t : ℚ × ℚ × ℚ × ℚ) : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => (rnd (t.2.1 / c), rup (t.2.2.2 / c + qabs (t.2.1 / c - rnd (t.2.1 / c))),
          rnd ((1 - t.1) / c), rup (t.2.2.1 / c + qabs ((1 - t.1) / c - rnd ((1 - t.1) / c))))
  | n + 1 =>
    let m := momS c t n
    (rnd ((2 ^ (n + 1) * t.2.1 - (n + 1) * m.2.2.1) / c),
     rup ((2 ^ (n + 1) * t.2.2.2 + (n + 1) * m.2.2.2) / c
       + qabs ((2 ^ (n + 1) * t.2.1 - (n + 1) * m.2.2.1) / c - rnd ((2 ^ (n + 1) * t.2.1 - (n + 1) * m.2.2.1) / c))),
     rnd ((-(2 ^ (n + 1) * t.1) + (n + 1) * m.1) / c),
     rup ((2 ^ (n + 1) * t.2.2.1 + (n + 1) * m.2.1) / c
       + qabs ((-(2 ^ (n + 1) * t.1) + (n + 1) * m.1) / c - rnd ((-(2 ^ (n + 1) * t.1) + (n + 1) * m.1) / c))))

end PZL
namespace PZL
def GtabL : List (List ℚ) := [[(-416/315:ℚ), (8/9:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], [(-2291/1890:ℚ), (8/9:ℚ), (-5/108:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], [(-209039/187110:ℚ), (8/9:ℚ), (-5/54:ℚ), (25/7128:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], [(-343811/332640:ℚ), (8/9:ℚ), (-5/36:ℚ), (25/2376:ℚ), (-25/76032:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], [(-23700553/24698520:ℚ), (8/9:ℚ), (-5/27:ℚ), (25/1188:ℚ), (-25/19008:ℚ), (25/684288:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], [(-64221211/71850240:ℚ), (8/9:ℚ), (-25/108:ℚ), (125/3564:ℚ), (-125/38016:ℚ), (125/684288:ℚ), (-625/131383296:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], [(-20020681327/23974030080:ℚ), (8/9:ℚ), (-5/18:ℚ), (125/2376:ℚ), (-125/19008:ℚ), (125/228096:ℚ), (-625/21897216:ℚ), (3125/4291854336:ℚ), (0:ℚ), (0:ℚ), (0:ℚ)], [(-1800843870157/2301506887680:ℚ), (8/9:ℚ), (-35/108:ℚ), (175/2376:ℚ), (-875/76032:ℚ), (875/684288:ℚ), (-4375/43794432:ℚ), (3125/613122048:ℚ), (-15625/117719433216:ℚ), (0:ℚ), (0:ℚ)], [(-36602530343/49792216320:ℚ), (8/9:ℚ), (-10/27:ℚ), (175/1782:ℚ), (-175/9504:ℚ), (875/342144:ℚ), (-4375/16422912:ℚ), (3125/153280512:ℚ), (-15625/14714929152:ℚ), (15625/529737449472:ℚ), (0:ℚ)], [(-8498350167719/12274703400960:ℚ), (8/9:ℚ), (-5/12:ℚ), (25/198:ℚ), (-175/6336:ℚ), (175/38016:ℚ), (-4375/7299072:ℚ), (3125/51093504:ℚ), (-15625/3269984256:ℚ), (15625/58859716608:ℚ), (-15625/1883510931456:ℚ)], [(-12034310748041/18412055101440:ℚ), (8/9:ℚ), (-25/54:ℚ), (125/792:ℚ), (-125/3168:ℚ), (875/114048:ℚ), (-4375/3649536:ℚ), (15625/102187008:ℚ), (-78125/4904976384:ℚ), (78125/58859716608:ℚ), (-78125/941755465728:ℚ)], [(-6210543814331/10042939146240:ℚ), (8/9:ℚ), (-55/108:ℚ), (125/648:ℚ), (-125/2304:ℚ), (125/10368:ℚ), (-4375/1990656:ℚ), (3125/9289728:ℚ), (-78125/1783627776:ℚ), (78125/16052649984:ℚ), (-78125/171228266496:ℚ)], [(-163549215491/278970531840:ℚ), (8/9:ℚ), (-5/9:ℚ), (25/108:ℚ), (-125/1728:ℚ), (125/6912:ℚ), (-625/165888:ℚ), (3125/4644864:ℚ), (-15625/148635648:ℚ), (78125/5350883328:ℚ), (-78125/42807066624:ℚ)]]
def EtabL : List ℚ := [(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (78125/34143234048:ℚ), (78125/3103930368:ℚ), (78125/517321728:ℚ)]
def cellL : List (ℚ × ℚ) := [(201/128, 233/128), (233/128, 265/128), (265/128, 329/128), (329/128, 361/128), (361/128, 393/128), (393/128, 425/128), (425/128, 457/128), (457/128, 489/128), (489/128, 521/128), (521/128, 553/128), (553/128, 569/128), (569/128, 585/128), (585/128, 601/128), (601/128, 617/128), (617/128, 633/128), (633/128, 641/128), (641/128, 649/128), (649/128, 657/128), (657/128, 665/128), (665/128, 673/128), (673/128, 681/128), (681/128, 689/128), (689/128, 697/128), (697/128, 705/128), (705/128, 713/128), (713/128, 721/128), (721/128, 729/128), (729/128, 737/128), (737/128, 745/128), (745/128, 753/128), (753/128, 761/128), (761/128, 769/128), (769/128, 777/128), (777/128, 785/128), (785/128, 793/128), (793/128, 801/128), (801/128, 809/128), (809/128, 817/128), (817/128, 833/128), (833/128, 849/128), (849/128, 865/128), (865/128, 881/128), (881/128, 897/128), (897/128, 913/128), (913/128, 929/128), (929/128, 945/128), (945/128, 961/128), (961/128, 969/128), (969/128, 977/128), (977/128, 985/128), (985/128, 993/128), (993/128, 1001/128), (1001/128, 1009/128), (1009/128, 1017/128), (1017/128, 8/1)]
end PZL

namespace PZL
open Finset

def AkQ (c : ℚ) (t : ℚ × ℚ × ℚ × ℚ) (k : ℕ) : ℚ × ℚ :=
  let m3 := momS c t (k + 3); let m4 := momS c t (k + 4); let m5 := momS c t (k + 5)
  let p := (20 * m3.1 - 10 * m4.1 + m5.1) / 30
  let ep := (20 * m3.2.1 + 10 * m4.2.1 + m5.2.1) / 30
  let qq := (20 * m3.2.2.1 - 10 * m4.2.2.1 + m5.2.2.1) / 30
  let fq := (20 * m3.2.2.2 + 10 * m4.2.2.2 + m5.2.2.2) / 30
  (rnd (t.1 * p + t.2.1 * qq),
   rup (qabs t.1 * ep + qabs p * t.2.2.1 + t.2.2.1 * ep + (qabs t.2.1 * fq + qabs qq * t.2.2.2 + t.2.2.2 * fq)
     + qabs (t.1 * p + t.2.1 * qq - rnd (t.1 * p + t.2.1 * qq))))

def BkQ (c : ℚ) (t : ℚ × ℚ × ℚ × ℚ) (k : ℕ) : ℚ × ℚ :=
  let m3 := momS c t (k + 3); let m4 := momS c t (k + 4); let m5 := momS c t (k + 5); let m6 := momS c t (k + 6)
  let p := (40 * m3.1 - 40 * m4.1 + 12 * m5.1 - m6.1) / 30
  let ep := (40 * m3.2.1 + 40 * m4.2.1 + 12 * m5.2.1 + m6.2.1) / 30
  let qq := (40 * m3.2.2.1 - 40 * m4.2.2.1 + 12 * m5.2.2.1 - m6.2.2.1) / 30
  let fq := (40 * m3.2.2.2 + 40 * m4.2.2.2 + 12 * m5.2.2.2 + m6.2.2.2) / 30
  (rnd (t.2.1 * p - t.1 * qq),
   rup (qabs t.2.1 * ep + qabs p * t.2.2.2 + t.2.2.2 * ep + (qabs t.1 * fq + qabs qq * t.2.2.1 + t.2.2.1 * fq)
     + qabs (t.2.1 * p - t.1 * qq - rnd (t.2.1 * p - t.1 * qq))))

def W2Q (k : ℕ) : ℚ := (80 * (2 ^ (k + 4) / (k + 4)) - 120 * (2 ^ (k + 5) / (k + 5)) + 64 * (2 ^ (k + 6) / (k + 6))
  - 14 * (2 ^ (k + 7) / (k + 7)) + 2 ^ (k + 8) / (k + 8)) / 30
def W3Q (k : ℕ) : ℚ := (160 * (2 ^ (k + 4) / (k + 4)) - 320 * (2 ^ (k + 5) / (k + 5)) + 248 * (2 ^ (k + 6) / (k + 6))
  - 92 * (2 ^ (k + 7) / (k + 7)) + 16 * (2 ^ (k + 8) / (k + 8)) - 2 ^ (k + 9) / (k + 9)) / 30

def epsQ (c h : ℚ) (t : ℚ × ℚ × ℚ × ℚ) (k : ℕ) : ℚ :=
  h ^ 2 / 2 * W2Q k + h ^ 3 / 6 * W3Q k + (AkQ c t k).2 + h * (BkQ c t k).2

def Gf (i k : ℕ) : ℚ := (GtabL.getD i []).getD k 0
def Ef (i : ℕ) : ℚ := EtabL.getD i 0

def lowerQ (c h : ℚ) (t : ℚ × ℚ × ℚ × ℚ) (i : ℕ) : ℚ :=
  (∑ k ∈ range 11, Gf i k * (AkQ c t k).1) - Ef i - h * qabs (∑ k ∈ range 11, Gf i k * (BkQ c t k).1)
    - ∑ k ∈ range 11, qabs (Gf i k) * epsQ c h t k

def cellOK (p : ℚ × ℚ) : Prop :=
  0 < (p.1 + p.2) / 2 ∧ p.1 ≤ p.2 ∧ ∀ i ∈ List.range 13, 0 ≤ lowerQ ((p.1 + p.2) / 2) ((p.2 - p.1) / 2) (trigT ((p.1 + p.2) / 2)) i

instance (p : ℚ × ℚ) : Decidable (cellOK p) :=
  inferInstanceAs (Decidable (0 < (p.1 + p.2) / 2 ∧ p.1 ≤ p.2 ∧ ∀ i ∈ List.range 13, 0 ≤ lowerQ ((p.1 + p.2) / 2) ((p.2 - p.1) / 2) (trigT ((p.1 + p.2) / 2)) i))

end PZL

namespace PZL
noncomputable section
open Finset

def TS (y : ℝ) (t : ℚ × ℚ × ℚ × ℚ) : Prop :=
  |Real.cos y - (t.1 : ℝ)| ≤ (t.2.2.1 : ℝ) ∧ |Real.sin y - (t.2.1 : ℝ)| ≤ (t.2.2.2 : ℝ)

lemma rup_ge (x : ℚ) : x ≤ rup x := by
  unfold rup
  have e : ((-x) * 2 ^ 120).floor = ⌊(-x) * 2 ^ 120⌋ := (Rat.floor_def _).trans Rat.floor_def'.symm
  rw [e, le_div_iff₀ (by positivity)]
  have := Int.floor_le ((-x) * 2 ^ 120)
  linarith

lemma rup_ge' (x : ℚ) : (x : ℝ) ≤ (rup x : ℝ) := by exact_mod_cast rup_ge x

lemma qabs_eq (x : ℚ) : qabs x = |x| := by
  unfold qabs; split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (not_lt.1 h)).symm

@[simp, norm_cast] lemma cast_qabs (x : ℚ) : ((qabs x : ℚ) : ℝ) = |(x : ℝ)| := by
  rw [qabs_eq, Rat.cast_abs]

@[simp, norm_cast] lemma cast_Cs (n : ℕ) (x : ℚ) : ((CsQ n x : ℚ) : ℝ) = Cs n (x : ℝ) := by
  unfold CsQ Cs; push_cast; rfl

@[simp, norm_cast] lemma cast_Sn (n : ℕ) (x : ℚ) : ((SnQ n x : ℚ) : ℝ) = Sn n (x : ℝ) := by
  unfold SnQ Sn; push_cast; rfl

lemma rup_le {a : ℝ} {x : ℚ} (h : a = (x : ℝ)) : a ≤ (rup x : ℝ) := h ▸ rup_ge' x

lemma trig0_sound (x : ℚ) (hx : 0 ≤ x) : TS (x : ℝ) (trig0 x) := by
  obtain ⟨h1, h2⟩ := trig_base (x : ℝ) (trig0 x).1 (trig0 x).2.1 (trig0 x).2.2.1 (trig0 x).2.2.2
    (by exact_mod_cast hx) (rup_le (by push_cast; rfl)) (rup_le (by push_cast; rfl))
  exact ⟨h1, h2⟩

lemma dbl_sound (y : ℝ) (t : ℚ × ℚ × ℚ × ℚ) (ht : TS y t) : TS (2 * y) (dblS t) := by
  obtain ⟨h1, h2⟩ := dbl y t.1 t.2.1 t.2.2.1 t.2.2.2 (dblS t).1 (dblS t).2.1 (dblS t).2.2.1 (dblS t).2.2.2 ht.1 ht.2
    (rup_le (by unfold dblS; push_cast; ring)) (rup_le (by unfold dblS; push_cast; ring))
  exact ⟨h1, h2⟩

lemma trigT_sound (c : ℚ) (hc : 0 ≤ c) : TS (2 * (c : ℝ)) (trigT c) := by
  have h0 := trig0_sound (c / 8) (by positivity)
  have := dbl_sound _ _ (dbl_sound _ _ (dbl_sound _ _ (dbl_sound _ _ h0)))
  unfold trigT
  convert this using 2; push_cast; ring

lemma momS_sound (c : ℚ) (hc : 0 < c) (t : ℚ × ℚ × ℚ × ℚ) (ht : TS (2 * (c : ℝ)) t) :
    ∀ n, |Mc n (c : ℝ) - ((momS c t n).1 : ℝ)| ≤ ((momS c t n).2.1 : ℝ) ∧
      |Ms n (c : ℝ) - ((momS c t n).2.2.1 : ℝ)| ≤ ((momS c t n).2.2.2 : ℝ)
  | 0 => by
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc
    refine ⟨mc0 _ _ _ _ _ hcR ht.2 (rup_le ?_), ms0 _ _ _ _ _ hcR ht.1 (rup_le ?_)⟩
    · simp only [momS]; push_cast; ring
    · simp only [momS]; push_cast; ring
  | n + 1 => by
    have hcR : (0 : ℝ) < c := by exact_mod_cast hc
    obtain ⟨h1, h2⟩ := momS_sound c hc t ht n
    refine ⟨mcs n _ _ _ _ _ _ _ hcR ht.2 h2 (rup_le ?_), msc n _ _ _ _ _ _ _ hcR ht.1 h1 (rup_le ?_)⟩
    · simp only [momS]; push_cast; ring
    · simp only [momS]; push_cast; ring

lemma AkQ_sound (c : ℚ) (hc : 0 < c) (t : ℚ × ℚ × ℚ × ℚ) (ht : TS (2 * (c : ℝ)) t) (k : ℕ) :
    |Ak k (c : ℝ) - ((AkQ c t k).1 : ℝ)| ≤ ((AkQ c t k).2 : ℝ) := by
  have M := momS_sound c hc t ht
  exact Ak_num k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht.1 ht.2 (M (k + 3)).1 (M (k + 4)).1 (M (k + 5)).1
    (M (k + 3)).2 (M (k + 4)).2 (M (k + 5)).2 (rup_le (by simp only [AkQ]; push_cast; ring))

lemma BkQ_sound (c : ℚ) (hc : 0 < c) (t : ℚ × ℚ × ℚ × ℚ) (ht : TS (2 * (c : ℝ)) t) (k : ℕ) :
    |Bk k (c : ℝ) - ((BkQ c t k).1 : ℝ)| ≤ ((BkQ c t k).2 : ℝ) := by
  have M := momS_sound c hc t ht
  exact Bk_num k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht.1 ht.2 (M (k + 3)).1 (M (k + 4)).1 (M (k + 5)).1
    (M (k + 6)).1 (M (k + 3)).2 (M (k + 4)).2 (M (k + 5)).2 (M (k + 6)).2 (rup_le (by simp only [BkQ]; push_cast; ring))

lemma W2_nonneg (k : ℕ) : 0 ≤ W2 k := by
  rw [← int_psi2]
  exact intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
    mul_nonneg (psi_nonneg k hu.1 hu.2) (sq_nonneg u)

lemma W3_nonneg (k : ℕ) : 0 ≤ W3 k := by
  rw [← int_psi3]
  exact intervalIntegral.integral_nonneg (by norm_num) fun u hu =>
    mul_nonneg (psi_nonneg k hu.1 hu.2) (pow_nonneg hu.1 3)

@[simp, norm_cast] lemma cast_W2 (k : ℕ) : ((W2Q k : ℚ) : ℝ) = W2 k := by unfold W2Q W2; push_cast; ring
@[simp, norm_cast] lemma cast_W3 (k : ℕ) : ((W3Q k : ℚ) : ℝ) = W3 k := by unfold W3Q W3; push_cast; ring

end
end PZL

namespace PZL
noncomputable section
open Finset

lemma beta_eq (s : ℝ) : ∀ i ≤ 12, beta i s = ∑ k ∈ range 11, (Gf i k : ℝ) * Ak k s - (Ef i : ℝ) := by
  intro i hi
  interval_cases i <;>
  simp only [beta, mk_eq, Gf, Ef, GtabL, EtabL, Finset.sum_range_succ, Finset.sum_range_zero,
    List.getD_cons_zero, List.getD_cons_succ] <;> norm_num [Wk] <;> ring

lemma cell_core (s : ℝ) (c h : ℚ) (hc : 0 < c) (hl : ∀ i ∈ List.range 13, 0 ≤ lowerQ c h (trigT c) i)
    (hs : |s - (c : ℝ)| ≤ (h : ℝ)) : ∀ i ≤ 12, 0 ≤ beta i s := by
  have ht := trigT_sound c hc.le
  have B : ∀ k, |Ak k s - (((AkQ c (trigT c) k).1 : ℝ) - (s - c) * ((BkQ c (trigT c) k).1 : ℝ))|
      ≤ (epsQ c h (trigT c) k : ℝ) := fun k => by
    obtain ⟨l, u⟩ := cellk k c s h (AkQ c (trigT c) k).1 (BkQ c (trigT c) k).1 (AkQ c (trigT c) k).2
      (BkQ c (trigT c) k).2 (epsQ c h (trigT c) k) hs (AkQ_sound c hc _ ht k) (BkQ_sound c hc _ ht k)
      (W2_nonneg k) (W3_nonneg k) (le_of_eq (by unfold epsQ; push_cast; ring))
    rw [abs_le]; constructor <;> linarith
  intro i hi
  have L := hl i (List.mem_range.2 (by omega))
  rw [beta_eq s i hi]
  have L' : (0 : ℝ) ≤ (lowerQ c h (trigT c) i : ℝ) := by exact_mod_cast L
  unfold lowerQ at L'; push_cast at L'
  have T : ∑ k ∈ range 11, ((Gf i k : ℝ) * (((AkQ c (trigT c) k).1 : ℝ) - (s - c) * ((BkQ c (trigT c) k).1 : ℝ))
      - |(Gf i k : ℝ)| * (epsQ c h (trigT c) k : ℝ)) ≤ ∑ k ∈ range 11, (Gf i k : ℝ) * Ak k s := by
    apply Finset.sum_le_sum; intro k _
    have b := B k
    have m := mul_le_mul_of_nonneg_left b (abs_nonneg (Gf i k : ℝ))
    rw [← abs_mul] at m
    have := neg_abs_le ((Gf i k : ℝ) * (Ak k s - (((AkQ c (trigT c) k).1 : ℝ) - (s - c) * ((BkQ c (trigT c) k).1 : ℝ))))
    nlinarith
  have D : ∑ k ∈ range 11, ((Gf i k : ℝ) * (((AkQ c (trigT c) k).1 : ℝ) - (s - c) * ((BkQ c (trigT c) k).1 : ℝ))
      - |(Gf i k : ℝ)| * (epsQ c h (trigT c) k : ℝ)) =
      ∑ k ∈ range 11, (Gf i k : ℝ) * ((AkQ c (trigT c) k).1 : ℝ)
      - (s - c) * ∑ k ∈ range 11, (Gf i k : ℝ) * ((BkQ c (trigT c) k).1 : ℝ)
      - ∑ k ∈ range 11, |(Gf i k : ℝ)| * (epsQ c h (trigT c) k : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have E : (s - c) * ∑ k ∈ range 11, (Gf i k : ℝ) * ((BkQ c (trigT c) k).1 : ℝ) ≤
      (h : ℝ) * |∑ k ∈ range 11, (Gf i k : ℝ) * ((BkQ c (trigT c) k).1 : ℝ)| := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  linarith

lemma cell_sound (p : ℚ × ℚ) (hp : cellOK p) (s : ℝ) (h1 : (p.1 : ℝ) ≤ s) (h2 : s ≤ (p.2 : ℝ)) :
    ∀ i ≤ 12, 0 ≤ beta i s := by
  obtain ⟨hc, _, hl⟩ := hp
  refine cell_core s _ _ hc hl ?_
  push_cast; rw [abs_le]; constructor <;> linarith

def coverB (a : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide (8 ≤ a)
  | p :: l => decide (p.1 ≤ a) && coverB p.2 l

lemma cover_sound : ∀ (l : List (ℚ × ℚ)) (a : ℚ), coverB a l = true → ∀ s : ℝ, (a : ℝ) ≤ s → s < 8 →
    ∃ p ∈ l, (p.1 : ℝ) ≤ s ∧ s ≤ (p.2 : ℝ)
  | [], a, h, s, h1, h2 => by
    simp only [coverB, decide_eq_true_eq] at h
    have : (8 : ℝ) ≤ a := by exact_mod_cast h
    linarith
  | p :: l, a, h, s, h1, h2 => by
    simp only [coverB, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hs : s ≤ p.2
    · exact ⟨p, List.mem_cons_self .., le_trans (by exact_mod_cast h.1) h1, hs⟩
    · obtain ⟨q, hq, hq'⟩ := cover_sound l p.2 h.2 s (le_of_lt (not_le.1 hs)) h2
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

theorem cover_ok : coverB (201 / 128) cellL = true := by decide +kernel

theorem allOK : ∀ p ∈ cellL, cellOK p := by decide +kernel

lemma hcells : ∀ s : ℝ, Real.pi / 2 < s → s < 8 → ∀ i ≤ 12, 0 ≤ beta i s := by
  intro s h1 h2
  have hpi := Real.pi_gt_d4
  obtain ⟨p, hp, hs1, hs2⟩ := cover_sound cellL _ cover_ok s (by push_cast; norm_num at hpi; linarith) h2
  exact cell_sound p (allOK p hp) s hs1 hs2

end
end PZL

theorem solution (b t : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ 5 / 4) (ht1 : Real.pi / 2 < |t|) (ht8 : |t| < 8) :
    (Gc (((-b : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re / GR (-b) ≤
      (Gc (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re / GR 0 :=
  PZL.final_of_cells PZL.hcells b t hb0 hb ht1 ht8
