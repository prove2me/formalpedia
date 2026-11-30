-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_2_analytic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:29:57.274981+00:00
-- url     : https://prove2.me/submissions/50434846-0945-4c18-8af9-4c160a8658ba

import Mathlib
import Definitions.hex_1c.hex_1a.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Grid

open NetworkEquilibriumCLS.LinearNash.FGHS22 Set

namespace GLAux

theorem lip1 (g g' : ℝ → ℝ) (lo hi C : ℝ) (hc : ContinuousOn g (Icc lo hi))
    (hd : ∀ t ∈ Ico lo hi, HasDerivWithinAt g (g' t) (Ici t) t)
    (hb : ∀ t ∈ Ico lo hi, |g' t| ≤ C) :
    ∀ a b, a ∈ Icc lo hi → b ∈ Icc lo hi → |g b - g a| ≤ C * |b - a| := by
  have key : ∀ a b, a ∈ Icc lo hi → b ∈ Icc lo hi → a ≤ b → |g b - g a| ≤ C * |b - a| := by
    intro a b ha hb' hab
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment (f := g) (f' := g') (C := C)
      (a := a) (b := b) (hc.mono (Icc_subset_Icc ha.1 hb'.2))
      (fun t ht => hd t ⟨le_trans ha.1 ht.1, lt_of_lt_of_le ht.2 hb'.2⟩)
      (fun t ht => by
        rw [Real.norm_eq_abs]; exact hb t ⟨le_trans ha.1 ht.1, lt_of_lt_of_le ht.2 hb'.2⟩) b
      ⟨hab, le_rfl⟩
    rw [Real.norm_eq_abs] at h
    rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ b - a)]
  intro a b ha hb' 
  rcases le_total a b with hab | hab
  · exact key a b ha hb' hab
  · have := key b a hb' ha hab
    rwa [abs_sub_comm, abs_sub_comm a b] at this

theorem taylor1 (g g' : ℝ → ℝ) (lo hi M : ℝ) (hc : ContinuousOn g (Icc lo hi))
    (hd : ∀ t ∈ Ico lo hi, HasDerivWithinAt g (g' t) (Ici t) t)
    (hl : ∀ a b, a ∈ Icc lo hi → b ∈ Icc lo hi → |g' b - g' a| ≤ M * |b - a|) :
    ∀ a b, a ∈ Icc lo hi → b ∈ Icc lo hi → |g b - g a - g' a * (b - a)| ≤ 2 * M * (b - a) ^ 2 := by
  have hM : ∀ a b, a ∈ Icc lo hi → b ∈ Icc lo hi → 0 ≤ M * |b - a| := fun a b ha hb =>
    le_trans (abs_nonneg _) (hl a b ha hb)
  have key : ∀ a b, a ∈ Icc lo hi → b ∈ Icc lo hi → a ≤ b →
      |g b - g a - g' a * (b - a)| ≤ M * (b - a) ^ 2 := by
    intro a b ha hb hab
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun t => g t - g' a * t)
      (f' := fun t => g' t - g' a) (C := M * (b - a)) (a := a) (b := b)
      ((hc.mono (Icc_subset_Icc ha.1 hb.2)).sub (continuousOn_const.mul continuousOn_id))
      (fun t ht => by
        have := hd t ⟨le_trans ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩
        have h2 := ((hasDerivAt_id t).const_mul (g' a)).hasDerivWithinAt (s := Ici t)
        have h3 := this.sub h2
        simp only [mul_one] at h3
        exact h3)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        have ht' : t ∈ Icc lo hi := ⟨le_trans ha.1 ht.1, le_trans ht.2.le hb.2⟩
        calc |g' t - g' a| ≤ M * |t - a| := hl a t ha ht'
          _ ≤ M * (b - a) := by
            rcases le_or_gt 0 M with hM0 | hM0
            · apply mul_le_mul_of_nonneg_left _ hM0
              rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
            · have := hM a t ha ht'
              have h0 : |t - a| = 0 := by
                by_contra hne
                have : 0 < |t - a| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
                nlinarith
              have h1 : |b - a| = 0 := by
                by_contra hne
                have : 0 < |b - a| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
                have := hM a b ha hb
                nlinarith
              have : b - a = 0 := abs_eq_zero.mp h1
              rw [h0, this]) b ⟨hab, le_rfl⟩
    rw [Real.norm_eq_abs] at h
    have e : g b - g a - g' a * (b - a) = (fun t => g t - g' a * t) b - (fun t => g t - g' a * t) a := by
      beta_reduce; ring
    rw [e]; nlinarith [h]
  intro a b ha hb
  rcases le_total a b with hab | hab
  · have := key a b ha hb hab
    have h0 : 0 ≤ M * (b - a) ^ 2 := by
      rcases eq_or_lt_of_le hab with h | h
      · rw [h]; simp
      · have := hM a b ha hb
        rw [abs_of_pos (by linarith)] at this
        nlinarith [sq_nonneg (b - a)]
    linarith
  · have h1 := key b a hb ha hab
    have h2 := hl a b ha hb
    have e : g b - g a - g' a * (b - a) = -(g a - g b - g' b * (a - b)) - (g' b - g' a) * (a - b) := by
      ring
    rw [e]
    calc |-(g a - g b - g' b * (a - b)) - (g' b - g' a) * (a - b)|
        ≤ |g a - g b - g' b * (a - b)| + |g' b - g' a| * |a - b| := by
          rw [← abs_mul]; exact (abs_sub _ _).trans (by rw [abs_neg])
      _ ≤ M * (a - b) ^ 2 + M * |b - a| * |a - b| := by
          gcongr
      _ = 2 * M * (b - a) ^ 2 := by
          have : |b - a| * |a - b| = (b - a) ^ 2 := by
            rw [abs_sub_comm b a, abs_mul_abs_self]; ring
          rw [mul_assoc, this]; ring

end GLAux

namespace GLAux

def cc (a0 a1 a2 a3 x : ℝ) : ℝ := a0 * hv0 x + a1 * hv1 x + a2 * hs0 x + a3 * hs1 x
def ccd (a0 a1 a2 a3 x : ℝ) : ℝ := a0 * dhv0 x + a1 * dhv1 x + a2 * dhs0 x + a3 * dhs1 x
def ccdd (a0 a1 a2 a3 x : ℝ) : ℝ :=
  a0 * (12 * x - 6) + a1 * (-12 * x + 6) + a2 * (6 * x - 4) + a3 * (6 * x - 2)

theorem cc_deriv (a0 a1 a2 a3 x : ℝ) :
    HasDerivAt (fun t => cc a0 a1 a2 a3 t) (ccd a0 a1 a2 a3 x) x := by
  have h3 := hasDerivAt_pow 3 x
  have h2 := hasDerivAt_pow 2 x
  have h1 := hasDerivAt_id x
  have := (((((h3.const_mul 2).sub (h2.const_mul 3)).add_const 1).const_mul a0).add
    ((((h3.const_mul (-2)).add (h2.const_mul 3))).const_mul a1)).add
    ((((h3.sub (h2.const_mul 2)).add h1).const_mul a2).add ((h3.sub h2).const_mul a3))
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [cc, hv0, hv1, hs0, hs1, Pi.add_apply, Pi.sub_apply, id]; ring
  · simp only [ccd, dhv0, dhv1, dhs0, dhs1]; push_cast; ring

theorem ccd_deriv (a0 a1 a2 a3 x : ℝ) :
    HasDerivAt (fun t => ccd a0 a1 a2 a3 t) (ccdd a0 a1 a2 a3 x) x := by
  have h2 := hasDerivAt_pow 2 x
  have h1 := hasDerivAt_id x
  have := (((((h2.const_mul 6).sub (h1.const_mul 6))).const_mul a0).add
    ((((h2.const_mul (-6)).add (h1.const_mul 6))).const_mul a1)).add
    (((((h2.const_mul 3).sub (h1.const_mul 4)).add_const 1).const_mul a2).add
      (((h2.const_mul 3).sub (h1.const_mul 2)).const_mul a3))
  refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [ccd, dhv0, dhv1, dhs0, dhs1, Pi.add_apply, Pi.sub_apply, id]; ring
  · simp only [ccdd]; push_cast; ring

theorem basis_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |hv0 x| ≤ 1 ∧ |hv1 x| ≤ 1 ∧ |hs0 x| ≤ 1 ∧ |hs1 x| ≤ 1 ∧ |dhv0 x| ≤ 3 / 2 ∧ |dhv1 x| ≤ 3 / 2 ∧
    |dhs0 x| ≤ 1 ∧ |dhs1 x| ≤ 1 ∧ |12 * x - 6| ≤ 6 ∧ |-12 * x + 6| ≤ 6 ∧ |6 * x - 4| ≤ 4 ∧
    |6 * x - 2| ≤ 4 := by
  have hx2 : 0 ≤ x * x := mul_nonneg h0 h0
  have hxx : x * x ≤ x := by nlinarith
  have hx3 : x * x * x ≤ x * x := by nlinarith
  have hx30 : 0 ≤ x * x * x := by positivity
  simp only [hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg (x - 1/2), sq_nonneg (x - 2/3), sq_nonneg (x - 1/3), mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 - x),
      mul_nonneg (mul_nonneg h0 h0) (by linarith : (0:ℝ) ≤ 1 - x)]

theorem abs4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_add_le _ _

theorem mulb {a h A H : ℝ} (ha : |a| ≤ A) (hh : |h| ≤ H) : |a * h| ≤ A * H := by
  rw [abs_mul]; exact mul_le_mul ha hh (abs_nonneg _) (le_trans (abs_nonneg _) ha)

theorem cc_bound (a0 a1 a2 a3 x A C : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (ha0 : |a0| ≤ A) (ha1 : |a1| ≤ A)
    (ha2 : |a2| ≤ C) (ha3 : |a3| ≤ C) :
    |cc a0 a1 a2 a3 x| ≤ 2 * A + 2 * C ∧ |ccd a0 a1 a2 a3 x| ≤ 3 * A + 2 * C ∧
    |ccdd a0 a1 a2 a3 x| ≤ 12 * A + 8 * C := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := basis_bounds x h0 h1
  refine ⟨?_, ?_, ?_⟩
  · unfold cc
    have := abs4 (a0 * hv0 x) (a1 * hv1 x) (a2 * hs0 x) (a3 * hs1 x)
    have := mulb ha0 b1; have := mulb ha1 b2; have := mulb ha2 b3; have := mulb ha3 b4
    linarith
  · unfold ccd
    have := abs4 (a0 * dhv0 x) (a1 * dhv1 x) (a2 * dhs0 x) (a3 * dhs1 x)
    have := mulb ha0 b5; have := mulb ha1 b6; have := mulb ha2 b7; have := mulb ha3 b8
    linarith
  · unfold ccdd
    have := abs4 (a0 * (12 * x - 6)) (a1 * (-12 * x + 6)) (a2 * (6 * x - 4)) (a3 * (6 * x - 2))
    have := mulb ha0 b9; have := mulb ha1 b10; have := mulb ha2 b11; have := mulb ha3 b12
    linarith

def cA0 (S : Sq) (η : ℝ) : ℝ := S.c00.v * hv0 η + S.c01.v * hv1 η + S.c00.gy * hs0 η + S.c01.gy * hs1 η
def cA1 (S : Sq) (η : ℝ) : ℝ := S.c10.v * hv0 η + S.c11.v * hv1 η + S.c10.gy * hs0 η + S.c11.gy * hs1 η
def cA2 (S : Sq) (η : ℝ) : ℝ := S.c00.gx * hv0 η + S.c01.gx * hv1 η
def cA3 (S : Sq) (η : ℝ) : ℝ := S.c10.gx * hv0 η + S.c11.gx * hv1 η
def cB0 (S : Sq) (η : ℝ) : ℝ := S.c00.v * dhv0 η + S.c01.v * dhv1 η + S.c00.gy * dhs0 η + S.c01.gy * dhs1 η
def cB1 (S : Sq) (η : ℝ) : ℝ := S.c10.v * dhv0 η + S.c11.v * dhv1 η + S.c10.gy * dhs0 η + S.c11.gy * dhs1 η
def cB2 (S : Sq) (η : ℝ) : ℝ := S.c00.gx * dhv0 η + S.c01.gx * dhv1 η
def cB3 (S : Sq) (η : ℝ) : ℝ := S.c10.gx * dhv0 η + S.c11.gx * dhv1 η

theorem sq_f_eq (S : Sq) (x η : ℝ) :
    S.f x η = cc (cA0 S η) (cA1 S η) (cA2 S η) (cA3 S η) x := by
  simp only [Sq.f, cc, cA0, cA1, cA2, cA3]; ring
theorem sq_fx_eq (S : Sq) (x η : ℝ) :
    S.fx x η = ccd (cA0 S η) (cA1 S η) (cA2 S η) (cA3 S η) x := by
  simp only [Sq.fx, ccd, cA0, cA1, cA2, cA3]; ring
theorem sq_fy_eq (S : Sq) (x η : ℝ) :
    S.fy x η = cc (cB0 S η) (cB1 S η) (cB2 S η) (cB3 S η) x := by
  simp only [Sq.fy, cc, cB0, cB1, cB2, cB3]; ring

theorem coef_bounds (S : Sq) (η B : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hS : ∀ c ∈ [S.c00, S.c01, S.c10, S.c11], |c.v| ≤ B ∧ |c.gx| ≤ 1 ∧ |c.gy| ≤ 1) :
    |cA0 S η| ≤ 2 * B + 2 ∧ |cA1 S η| ≤ 2 * B + 2 ∧ |cA2 S η| ≤ 2 ∧ |cA3 S η| ≤ 2 ∧
    |cB0 S η| ≤ 3 * B + 2 ∧ |cB1 S η| ≤ 3 * B + 2 ∧ |cB2 S η| ≤ 3 ∧ |cB3 S η| ≤ 3 := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := basis_bounds η h0 h1
  obtain ⟨v00, x00, y00⟩ := hS S.c00 (by simp)
  obtain ⟨v01, x01, y01⟩ := hS S.c01 (by simp)
  obtain ⟨v10, x10, y10⟩ := hS S.c10 (by simp)
  obtain ⟨v11, x11, y11⟩ := hS S.c11 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cA0; have := abs4 (S.c00.v * hv0 η) (S.c01.v * hv1 η) (S.c00.gy * hs0 η) (S.c01.gy * hs1 η)
    have := mulb v00 b1; have := mulb v01 b2; have := mulb y00 b3; have := mulb y01 b4; linarith
  · unfold cA1; have := abs4 (S.c10.v * hv0 η) (S.c11.v * hv1 η) (S.c10.gy * hs0 η) (S.c11.gy * hs1 η)
    have := mulb v10 b1; have := mulb v11 b2; have := mulb y10 b3; have := mulb y11 b4; linarith
  · unfold cA2; have := abs_add_le (S.c00.gx * hv0 η) (S.c01.gx * hv1 η)
    have := mulb x00 b1; have := mulb x01 b2; linarith
  · unfold cA3; have := abs_add_le (S.c10.gx * hv0 η) (S.c11.gx * hv1 η)
    have := mulb x10 b1; have := mulb x11 b2; linarith
  · unfold cB0; have := abs4 (S.c00.v * dhv0 η) (S.c01.v * dhv1 η) (S.c00.gy * dhs0 η) (S.c01.gy * dhs1 η)
    have := mulb v00 b5; have := mulb v01 b6; have := mulb y00 b7; have := mulb y01 b8; linarith
  · unfold cB1; have := abs4 (S.c10.v * dhv0 η) (S.c11.v * dhv1 η) (S.c10.gy * dhs0 η) (S.c11.gy * dhs1 η)
    have := mulb v10 b5; have := mulb v11 b6; have := mulb y10 b7; have := mulb y11 b8; linarith
  · unfold cB2; have := abs_add_le (S.c00.gx * dhv0 η) (S.c01.gx * dhv1 η)
    have := mulb x00 b5; have := mulb x01 b6; linarith
  · unfold cB3; have := abs_add_le (S.c10.gx * dhv0 η) (S.c11.gx * dhv1 η)
    have := mulb x10 b5; have := mulb x11 b6; linarith

theorem edge_x (S T : Sq) (h0 : T.c00 = S.c10) (h1 : T.c01 = S.c11) (η : ℝ) :
    S.f 1 η = T.f 0 η ∧ S.fx 1 η = T.fx 0 η ∧ S.fy 1 η = T.fy 0 η := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Sq.f, Sq.fx, Sq.fy, h0, h1, hv0, hv1, hs0, hs1, dhv0, dhv1, dhs0, dhs1]; ring

end GLAux

namespace GLAux

theorem cell_floor (N : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < N) : cellIdx N t = ⌊t⌋ := by
  have a : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr h0
  have b : ⌊t⌋ < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h1)
  unfold cellIdx; omega

theorem cell_range (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ N) :
    0 ≤ cellIdx N t ∧ cellIdx N t ≤ (N : ℤ) - 1 ∧ ((cellIdx N t : ℤ) : ℝ) ≤ t ∧
      t ≤ ((cellIdx N t : ℤ) : ℝ) + 1 := by
  rcases lt_or_eq_of_le h1 with h | h
  · rw [cell_floor N t h0 h]
    have b : ⌊t⌋ < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h)
    exact ⟨Int.floor_nonneg.mpr h0, by omega, Int.floor_le t, (Int.lt_floor_add_one t).le⟩
  · have e : cellIdx N t = (N : ℤ) - 1 := by
      unfold cellIdx; rw [h]; simp only [Int.floor_natCast]; omega
    rw [e]; refine ⟨by omega, le_rfl, ?_, ?_⟩ <;> push_cast <;> linarith

theorem pw_deriv (N : ℕ) (P P' : ℤ → ℝ → ℝ) (hd : ∀ k s, HasDerivAt (P k) (P' k s) s) :
    ∀ t ∈ Ico 0 (N : ℝ), HasDerivWithinAt (fun s => P (cellIdx N s) s)
      (P' (cellIdx N t) t) (Ici t) t := by
  intro t ht
  have hk := cell_floor N t ht.1 ht.2
  have hfl : (N : ℤ) ≥ ⌊t⌋ + 1 := by
    have : ⌊t⌋ < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht.2)
    omega
  have hlt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  refine ((hd (cellIdx N t) t).hasDerivWithinAt).congr_of_eventuallyEq ?_ rfl
  filter_upwards [Ico_mem_nhdsGE hlt] with s hs
  have h1 : (s : ℝ) < N := by
    have : ((⌊t⌋ + 1 : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hfl
    push_cast at this; linarith [hs.2]
  have h2 : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨le_trans (Int.floor_le t) hs.1, hs.2⟩
  simp only [cell_floor N s (le_trans ht.1 hs.1) h1, h2, hk]

theorem pw_cont (N : ℕ) (hN : 1 ≤ N) (P : ℤ → ℝ → ℝ) (hc : ∀ k, Continuous (P k))
    (hE : ∀ k : ℤ, P k ((k : ℝ) + 1) = P (k + 1) ((k : ℝ) + 1)) :
    ContinuousOn (fun s => P (cellIdx N s) s) (Icc 0 (N : ℝ)) := by
  intro t ht
  have right : t < N → ContinuousWithinAt (fun s => P (cellIdx N s) s) (Ici t) t := by
    intro htN
    have hk := cell_floor N t ht.1 htN
    have hfl : (N : ℤ) ≥ ⌊t⌋ + 1 := by
      have : ⌊t⌋ < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast htN)
      omega
    have hlt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    refine ((hc (cellIdx N t)).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ rfl
    filter_upwards [Ico_mem_nhdsGE hlt] with s hs
    have h1 : (s : ℝ) < N := by
      have : ((⌊t⌋ + 1 : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hfl
      push_cast at this; linarith [hs.2]
    have h2 : ⌊s⌋ = ⌊t⌋ := Int.floor_eq_iff.mpr ⟨le_trans (Int.floor_le t) hs.1, hs.2⟩
    simp only [cell_floor N s (le_trans ht.1 hs.1) h1, h2, hk]
  have left : 0 < t → ContinuousWithinAt (fun s => P (cellIdx N s) s) (Iic t) t := by
    intro ht0
    set k' : ℤ := ⌈t⌉ - 1 with hk'
    have hc1 : (k' : ℝ) < t := by
      rw [hk']; push_cast; linarith [Int.ceil_lt_add_one t]
    have hc2 : t ≤ (k' : ℝ) + 1 := by rw [hk']; push_cast; linarith [Int.le_ceil t]
    have hk0 : 0 ≤ k' := by
      have : 0 < ⌈t⌉ := Int.ceil_pos.mpr ht0
      omega
    have hkN : k' + 1 ≤ (N : ℤ) := by
      have : ⌈t⌉ ≤ (N : ℤ) := Int.ceil_le.mpr (by exact_mod_cast ht.2)
      omega
    have heq : ∀ s ∈ Ioc (k' : ℝ) t, P (cellIdx N s) s = P k' s := by
      intro s hs
      rcases lt_or_eq_of_le (le_trans hs.2 hc2) with hlt | heq
      · have hsN : s < N := by
          have : ((k' + 1 : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
          push_cast at this; linarith
        have h2 : ⌊s⌋ = k' := Int.floor_eq_iff.mpr ⟨hs.1.le, hlt⟩
        rw [cell_floor N s (by linarith [hs.1, (show (0:ℝ) ≤ k' by exact_mod_cast hk0)]) hsN, h2]
      · rw [heq]
        by_cases hlast : k' + 1 = (N : ℤ)
        · have : cellIdx N ((k' : ℝ) + 1) = k' := by
            have e : ((k' : ℝ) + 1) = ((N : ℕ) : ℝ) := by
              have : ((k' + 1 : ℤ) : ℝ) = ((N : ℤ) : ℝ) := by rw [hlast]
              push_cast at this; exact this
            unfold cellIdx; rw [e]; simp only [Int.floor_natCast]; omega
          rw [this]
        · have hsN : (k' : ℝ) + 1 < N := by
            have : ((k' + 1 : ℤ) : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_le_of_ne hkN hlast)
            push_cast at this; exact this
          have h2 : ⌊(k' : ℝ) + 1⌋ = k' + 1 := by
            rw [show ((k' : ℝ) + 1) = ((k' + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
          rw [cell_floor N _ (by linarith [(show (0:ℝ) ≤ k' by exact_mod_cast hk0)]) hsN, h2, ← hE k']
    refine ((hc k').continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ (heq t ⟨hc1, le_rfl⟩)
    filter_upwards [Ioc_mem_nhdsLE hc1] with s hs
    exact heq s hs
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    exact (right (by exact_mod_cast (show 0 < N by omega))).mono (fun s hs => hs.1)
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1] at left ⊢
    exact (left (by rw [← h1]; exact h0)).mono (fun s hs => hs.2)
  · exact ((left h0).union (right h1)).mono (fun s _ => le_total s t)

end GLAux

namespace GLAux

theorem cont_of_deriv (f : ℝ → ℝ) (f' : ℝ → ℝ) (h : ∀ s, HasDerivAt f (f' s) s) : Continuous f :=
  continuous_iff_continuousAt.2 fun s => (h s).continuousAt

theorem xline (D : ℤ → ℤ → Corner) (N : ℕ) (hN : 1 ≤ N) (B : ℝ)
    (hD : ∀ i j, |(D i j).v| ≤ B ∧ |(D i j).gx| ≤ 1 ∧ |(D i j).gy| ≤ 1)
    (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ N) :
    ∀ a b, a ∈ Icc 0 (N : ℝ) → b ∈ Icc 0 (N : ℝ) →
      |gridF D N b y - gridF D N a y| ≤ (6 * B + 10) * |b - a| ∧
      |gridFx D N b y - gridFx D N a y| ≤ (24 * B + 40) * |b - a| ∧
      |gridFy D N b y - gridFy D N a y| ≤ (24 * B + 40) * |b - a| ∧
      |gridF D N b y - gridF D N a y - gridFx D N a y * (b - a)| ≤ 2 * (24 * B + 40) * (b - a) ^ 2 := by
  set j := cellIdx N y with hj
  set η := y - (j : ℝ) with hη
  obtain ⟨-, -, hj1, hj2⟩ := cell_range N hN y hy0 hy1
  have hη0 : 0 ≤ η := by rw [hη]; linarith
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  let S : ℤ → Sq := fun k => gridSq D k j
  have hS : ∀ k, ∀ c ∈ [(S k).c00, (S k).c01, (S k).c10, (S k).c11],
      |c.v| ≤ B ∧ |c.gx| ≤ 1 ∧ |c.gy| ≤ 1 := by
    intro k c hc
    simp only [S, gridSq, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h <;> rw [h] <;> exact hD _ _
  let PF : ℤ → ℝ → ℝ := fun k s => cc (cA0 (S k) η) (cA1 (S k) η) (cA2 (S k) η) (cA3 (S k) η) (s - k)
  let PFx : ℤ → ℝ → ℝ := fun k s => ccd (cA0 (S k) η) (cA1 (S k) η) (cA2 (S k) η) (cA3 (S k) η) (s - k)
  let PFxx : ℤ → ℝ → ℝ := fun k s => ccdd (cA0 (S k) η) (cA1 (S k) η) (cA2 (S k) η) (cA3 (S k) η) (s - k)
  let PFy : ℤ → ℝ → ℝ := fun k s => cc (cB0 (S k) η) (cB1 (S k) η) (cB2 (S k) η) (cB3 (S k) η) (s - k)
  let PFxy : ℤ → ℝ → ℝ := fun k s => ccd (cB0 (S k) η) (cB1 (S k) η) (cB2 (S k) η) (cB3 (S k) η) (s - k)
  have eF : ∀ s, gridF D N s y = PF (cellIdx N s) s := fun s => by
    simp only [PF, S, gridF, ← hj, ← hη, sq_f_eq]
  have eFx : ∀ s, gridFx D N s y = PFx (cellIdx N s) s := fun s => by
    simp only [PFx, S, gridFx, ← hj, ← hη, sq_fx_eq]
  have eFy : ∀ s, gridFy D N s y = PFy (cellIdx N s) s := fun s => by
    simp only [PFy, S, gridFy, ← hj, ← hη, sq_fy_eq]
  have dF : ∀ k s, HasDerivAt (PF k) (PFx k s) s := fun k s => by
    have := (cc_deriv (cA0 (S k) η) (cA1 (S k) η) (cA2 (S k) η) (cA3 (S k) η) (s - k)).comp s
      ((hasDerivAt_id s).sub_const (k : ℝ))
    simpa [PF, PFx, Function.comp_def] using this
  have dFx : ∀ k s, HasDerivAt (PFx k) (PFxx k s) s := fun k s => by
    have := (ccd_deriv (cA0 (S k) η) (cA1 (S k) η) (cA2 (S k) η) (cA3 (S k) η) (s - k)).comp s
      ((hasDerivAt_id s).sub_const (k : ℝ))
    simpa [PFx, PFxx, Function.comp_def] using this
  have dFy : ∀ k s, HasDerivAt (PFy k) (PFxy k s) s := fun k s => by
    have := (cc_deriv (cB0 (S k) η) (cB1 (S k) η) (cB2 (S k) η) (cB3 (S k) η) (s - k)).comp s
      ((hasDerivAt_id s).sub_const (k : ℝ))
    simpa [PFy, PFxy, Function.comp_def] using this
  have edge : ∀ k : ℤ, (S k).f 1 η = (S (k + 1)).f 0 η ∧ (S k).fx 1 η = (S (k + 1)).fx 0 η ∧
      (S k).fy 1 η = (S (k + 1)).fy 0 η := fun k => edge_x _ _ rfl rfl η
  have c1 : ∀ k : ℤ, ((k : ℝ) + 1) - (k : ℝ) = 1 := fun k => by ring
  have c0 : ∀ k : ℤ, ((k : ℝ) + 1) - ((k + 1 : ℤ) : ℝ) = 0 := fun k => by push_cast; ring
  have eEF : ∀ k : ℤ, PF k ((k : ℝ) + 1) = PF (k + 1) ((k : ℝ) + 1) := fun k => by
    simp only [PF, c1, c0, ← sq_f_eq]; exact (edge k).1
  have eEFx : ∀ k : ℤ, PFx k ((k : ℝ) + 1) = PFx (k + 1) ((k : ℝ) + 1) := fun k => by
    simp only [PFx, c1, c0, ← sq_fx_eq]; exact (edge k).2.1
  have eEFy : ∀ k : ℤ, PFy k ((k : ℝ) + 1) = PFy (k + 1) ((k : ℝ) + 1) := fun k => by
    simp only [PFy, c1, c0, ← sq_fy_eq]; exact (edge k).2.2
  have bnd : ∀ t ∈ Ico 0 (N : ℝ), |PFx (cellIdx N t) t| ≤ 6 * B + 10 ∧
      |PFxx (cellIdx N t) t| ≤ 24 * B + 40 ∧ |PFxy (cellIdx N t) t| ≤ 24 * B + 40 := by
    intro t ht
    obtain ⟨-, -, h1, h2⟩ := cell_range N hN t ht.1 ht.2.le
    have hx0 : 0 ≤ t - (cellIdx N t : ℝ) := by linarith
    have hx1 : t - (cellIdx N t : ℝ) ≤ 1 := by linarith
    obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := coef_bounds (S (cellIdx N t)) η B hη0 hη1 (hS _)
    have hB : 0 ≤ B := le_trans (abs_nonneg _) (hD 0 0).1
    obtain ⟨-, k2, k3⟩ := cc_bound _ _ _ _ _ _ _ hx0 hx1 a0 a1 a2 a3
    obtain ⟨-, m2, -⟩ := cc_bound _ _ _ _ _ _ _ hx0 hx1 b0 b1 b2 b3
    refine ⟨?_, ?_, ?_⟩
    · simp only [PFx]; linarith
    · simp only [PFxx]; linarith
    · simp only [PFxy]; linarith
  have contF := pw_cont N hN PF (fun k => cont_of_deriv _ _ (dF k)) eEF
  have contFx := pw_cont N hN PFx (fun k => cont_of_deriv _ _ (dFx k)) eEFx
  have contFy := pw_cont N hN PFy (fun k => cont_of_deriv _ _ (dFy k)) eEFy
  have L1 := lip1 _ _ 0 N _ contF (pw_deriv N PF PFx dF) (fun t ht => (bnd t ht).1)
  have L2 := lip1 _ _ 0 N _ contFx (pw_deriv N PFx PFxx dFx) (fun t ht => (bnd t ht).2.1)
  have L3 := lip1 _ _ 0 N _ contFy (pw_deriv N PFy PFxy dFy) (fun t ht => (bnd t ht).2.2)
  have T := taylor1 _ _ 0 N _ contF (pw_deriv N PF PFx dF) L2
  intro a b ha hb
  simp only [eF, eFx, eFy]
  exact ⟨L1 a b ha hb, L2 a b ha hb, L3 a b ha hb, by simpa [mul_assoc] using T a b ha hb⟩

def Dsw (D : ℤ → ℤ → Corner) : ℤ → ℤ → Corner := fun i j => ⟨(D j i).v, (D j i).gy, (D j i).gx⟩

theorem sw_F (D : ℤ → ℤ → Corner) (N : ℕ) (x y : ℝ) :
    gridF (Dsw D) N y x = gridF D N x y ∧ gridFx (Dsw D) N y x = gridFy D N x y ∧
      gridFy (Dsw D) N y x = gridFx D N x y := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [gridF, gridFx, gridFy, gridSq, Sq.f, Sq.fx, Sq.fy, Dsw]; ring

theorem comb (B r dx dy F F1 F2 Fx Fx1 Fx2 Fy Fy2 Fxa : ℝ) (hB : 0 ≤ B) (hr0 : 0 ≤ r)
    (hrx : |dx| ≤ r) (hry : |dy| ≤ r) (hr2 : r ^ 2 = dx ^ 2 + dy ^ 2)
    (X1 : |F2 - F1| ≤ (6 * B + 10) * |dx|) (X2 : |Fx2 - Fx1| ≤ (24 * B + 40) * |dx|)
    (X3 : |Fy2 - Fxa| ≤ (24 * B + 40) * |dx|)
    (XT : |F2 - F1 - Fx1 * dx| ≤ 2 * (24 * B + 40) * dx ^ 2)
    (Y1 : |F1 - F| ≤ (6 * B + 10) * |dy|) (Y2 : |Fxa - Fy| ≤ (24 * B + 40) * |dy|)
    (Y3 : |Fx1 - Fx| ≤ (24 * B + 40) * |dy|)
    (YT : |F1 - F - Fy * dy| ≤ 2 * (24 * B + 40) * dy ^ 2) :
    |F2 - F| ≤ 2 ^ 10 * (B + 1) * r ∧
    Real.sqrt ((Fx2 - Fx) ^ 2 + (Fy2 - Fy) ^ 2) ≤ 2 ^ 10 * (B + 1) * r ∧
    |F2 - F - (Fx * dx + Fy * dy)| ≤ 2 ^ 10 * (B + 1) / 2 * (dx ^ 2 + dy ^ 2) := by
  have G1 : 0 ≤ 6 * B + 10 := by linarith
  have G2 : 0 ≤ 24 * B + 40 := by linarith
  have k : (2 : ℝ) ^ 10 = 1024 := by norm_num
  have a1 := X1.trans (mul_le_mul_of_nonneg_left hrx G1)
  have a2 := Y1.trans (mul_le_mul_of_nonneg_left hry G1)
  have b1 := X2.trans (mul_le_mul_of_nonneg_left hrx G2)
  have b2 := Y3.trans (mul_le_mul_of_nonneg_left hry G2)
  have b3 := X3.trans (mul_le_mul_of_nonneg_left hrx G2)
  have b4 := Y2.trans (mul_le_mul_of_nonneg_left hry G2)
  have hBr : 0 ≤ B * r := mul_nonneg hB hr0
  refine ⟨?_, ?_, ?_⟩
  · have e : F2 - F = (F2 - F1) + (F1 - F) := by ring
    rw [e]
    have := abs_add_le (F2 - F1) (F1 - F)
    rw [k]; nlinarith
  · have hu : |Fx2 - Fx| ≤ 2 * (24 * B + 40) * r := by
      have e : Fx2 - Fx = (Fx2 - Fx1) + (Fx1 - Fx) := by ring
      rw [e]; have := abs_add_le (Fx2 - Fx1) (Fx1 - Fx); linarith
    have hw : |Fy2 - Fy| ≤ 2 * (24 * B + 40) * r := by
      have e : Fy2 - Fy = (Fy2 - Fxa) + (Fxa - Fy) := by ring
      rw [e]; have := abs_add_le (Fy2 - Fxa) (Fxa - Fy); linarith
    set u := Fx2 - Fx
    set w := Fy2 - Fy
    have hs : Real.sqrt (u ^ 2 + w ^ 2) ≤ |u| + |w| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [abs_nonneg u, abs_nonneg w, sq_abs u, sq_abs w, mul_nonneg (abs_nonneg u) (abs_nonneg w)]
    rw [k]; nlinarith
  · have e : F2 - F - (Fx * dx + Fy * dy) =
        (F2 - F1 - Fx1 * dx) + (F1 - F - Fy * dy) + (Fx1 - Fx) * dx := by ring
    rw [e]
    have Y3' : |(Fx1 - Fx) * dx| ≤ (24 * B + 40) * (|dy| * |dx|) := by
      rw [abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right Y3 (abs_nonneg _)
    have hxy : |dy| * |dx| ≤ (dx ^ 2 + dy ^ 2) / 2 := by
      nlinarith [sq_nonneg (|dy| - |dx|), sq_abs dy, sq_abs dx]
    have Y3'' := Y3'.trans (mul_le_mul_of_nonneg_left hxy G2)
    have t1 := abs_add_le (F2 - F1 - Fx1 * dx + (F1 - F - Fy * dy)) ((Fx1 - Fx) * dx)
    have t2 := abs_add_le (F2 - F1 - Fx1 * dx) (F1 - F - Fy * dy)
    have q : 0 ≤ dx ^ 2 + dy ^ 2 := by positivity
    have hq : 0 ≤ B * (dx ^ 2 + dy ^ 2) := mul_nonneg hB q
    rw [k]; nlinarith [sq_nonneg dx, sq_nonneg dy]

theorem main (D : ℤ → ℤ → Corner) (N : ℕ) (hN : 1 ≤ N) (B : ℝ)
    (hD : ∀ i j, |(D i j).v| ≤ B ∧ |(D i j).gx| ≤ 1 ∧ |(D i j).gy| ≤ 1) :
    ∀ x y x' y' : ℝ, 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N → 0 ≤ x' → x' ≤ N → 0 ≤ y' → y' ≤ N →
      |gridF D N x' y' - gridF D N x y| ≤
          2 ^ 10 * (B + 1) * Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ∧
      Real.sqrt ((gridFx D N x' y' - gridFx D N x y) ^ 2 + (gridFy D N x' y' - gridFy D N x y) ^ 2) ≤
          2 ^ 10 * (B + 1) * Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ∧
      |gridF D N x' y' - gridF D N x y - (gridFx D N x y * (x' - x) + gridFy D N x y * (y' - y))| ≤
          2 ^ 10 * (B + 1) / 2 * ((x' - x) ^ 2 + (y' - y) ^ 2) := by
  intro x y x' y' hx0 hx1 hy0 hy1 hx0' hx1' hy0' hy1'
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hD 0 0).1
  have hD' : ∀ i j, |(Dsw D i j).v| ≤ B ∧ |(Dsw D i j).gx| ≤ 1 ∧ |(Dsw D i j).gy| ≤ 1 :=
    fun i j => ⟨(hD j i).1, (hD j i).2.2, (hD j i).2.1⟩
  obtain ⟨X1, X2, X3, XT⟩ := xline D N hN B hD y' hy0' hy1' x x' ⟨hx0, hx1⟩ ⟨hx0', hx1'⟩
  obtain ⟨Y1, Y2, Y3, YT⟩ := xline (Dsw D) N hN B hD' x hx0 hx1 y y' ⟨hy0, hy1⟩ ⟨hy0', hy1'⟩
  obtain ⟨s1, s2, s3⟩ := sw_F D N x y
  obtain ⟨t1, t2, t3⟩ := sw_F D N x y'
  rw [t1, s1] at Y1; rw [t2, s2] at Y2; rw [t3, s3] at Y3; rw [t1, s1, s2] at YT
  have hr0 : 0 ≤ Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) := Real.sqrt_nonneg _
  have hrx : |x' - x| ≤ Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y' - y)])
  have hry : |y' - y| ≤ Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x' - x)])
  have hr2 : Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ^ 2 = (x' - x) ^ 2 + (y' - y) ^ 2 :=
    Real.sq_sqrt (by positivity)
  exact comb B _ (x' - x) (y' - y) _ _ _ _ _ _ _ _ _ hB hr0 hrx hry hr2 X1 X2 X3 XT Y1 Y2 Y3 YT

end GLAux

theorem solution (D : ℤ → ℤ → Corner) (N : ℕ) (hN : 1 ≤ N) (B : ℝ)
    (hD : ∀ i j, |(D i j).v| ≤ B ∧ |(D i j).gx| ≤ 1 ∧ |(D i j).gy| ≤ 1) :
    ∀ x y x' y' : ℝ, 0 ≤ x → x ≤ N → 0 ≤ y → y ≤ N → 0 ≤ x' → x' ≤ N → 0 ≤ y' → y' ≤ N →
      |gridF D N x' y' - gridF D N x y| ≤
          2 ^ 10 * (B + 1) * Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ∧
      Real.sqrt ((gridFx D N x' y' - gridFx D N x y) ^ 2 + (gridFy D N x' y' - gridFy D N x y) ^ 2) ≤
          2 ^ 10 * (B + 1) * Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) ∧
      |gridF D N x' y' - gridF D N x y - (gridFx D N x y * (x' - x) + gridFy D N x y * (y' - y))| ≤
          2 ^ 10 * (B + 1) / 2 * ((x' - x) ^ 2 + (y' - y) ^ 2) :=
  GLAux.main D N hN B hD
