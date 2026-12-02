-- Prove2me | solution 1 for PeriodicMAB.Upper.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:09:05.118839+00:00
-- url     : https://prove2.me/submissions/75b8eb67-3590-4531-a612-368c7f6caf25

import Mathlib
import Definitions.hex_16.hex_be.Def_PeriodicMAB_Upper_Model
import Definitions.hex_81.hex_a6.Def_PeriodicMAB_Upper_Spectral

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace PeriodicMAB.Upper.LeakAux

lemma abs_sin_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.sin (x + k * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul]
  simp

lemma block_eq_Ico' (n k : ℕ) : block n k = Ico (n * k + 1) (n * k + 1 + n) := by
  unfold block; ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; constructor <;> intro h <;>
    constructor <;> nlinarith [h.1, h.2]

lemma norm_exp_sub_one (x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  congr 2; ring

/-- The geometric-sum identity `|∑_{s ∈ block} e(θ s)| · |sin πθ| = |sin πnθ|`. -/
lemma norm_geom_block (n k : ℕ) (θ : ℝ) :
    ‖∑ s ∈ block n k, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (s : ℂ))‖ *
      |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * n * θ)| := by
  set z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) with hz
  have hs : ∀ s : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (s : ℂ)) = z ^ s := by
    intro s; rw [hz, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hs]
  rw [block_eq_Ico', Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hpa : ∀ i : ℕ, z ^ (n * k + 1 + i) = z ^ (n * k + 1) * z ^ i := fun i => pow_add _ _ _
  simp_rw [hpa]
  rw [← Finset.mul_sum, norm_mul, norm_pow]
  have hz1 : ‖z‖ = 1 := by
    rw [hz, show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hz1, one_pow, one_mul]
  have hg := geom_sum_mul z n
  have h1 : ‖z - 1‖ = 2 * |Real.sin (Real.pi * θ)| := norm_exp_sub_one θ
  have h2 : ‖z ^ n - 1‖ = 2 * |Real.sin (Real.pi * n * θ)| := by
    rw [hz, ← Complex.exp_nat_mul,
      show (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((n * θ : ℝ) : ℂ) by push_cast; ring,
      norm_exp_sub_one]
    ring_nf
  have := congrArg norm hg
  rw [norm_mul, h1, h2] at this
  linarith

/-- Norm identity for a frequency component:
`|µ̃_{k,j}(v)| · n |sin πθ| = |b_j| |sin πnθ|` with `θ = j/p − v`. -/
lemma norm_muTildeJ_mul (μk : ℕ → ℝ) (p n k j : ℕ) (v : ℝ) (hn : 1 ≤ n) :
    ‖muTildeJ μk p n k j v‖ * (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) =
      ‖fourierCoeff μk p j‖ * |Real.sin (Real.pi * n * ((j : ℝ) / p - v))| := by
  unfold muTildeJ
  rw [← Finset.mul_sum, norm_mul, norm_mul]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have := norm_geom_block n k ((j : ℝ) / p - v)
  rw [norm_div, norm_one, Complex.norm_natCast]
  calc 1 / (n : ℝ) * (‖fourierCoeff μk p j‖ *
        ‖∑ s ∈ block n k, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((j : ℝ) / p - v : ℝ) : ℂ) * (s : ℂ))‖) * (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)
      = ‖fourierCoeff μk p j‖ * (‖∑ s ∈ block n k, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((j : ℝ) / p - v : ℝ) : ℂ) * (s : ℂ))‖ * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) := by
        field_simp
    _ = _ := by rw [this]

/-- Crude bound `|µ̃_{k,j}(v)| ≤ |b_j| / (n |sin πθ|)`. -/
lemma norm_muTildeJ_le (μk : ℕ → ℝ) (p n k j : ℕ) (v : ℝ) (hn : 1 ≤ n)
    (hs : Real.sin (Real.pi * ((j : ℝ) / p - v)) ≠ 0) :
    ‖muTildeJ μk p n k j v‖ ≤
      ‖fourierCoeff μk p j‖ / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) * |Real.sin (Real.pi * ((j : ℝ) / p - v))| :=
    mul_pos hnpos (abs_pos.2 hs)
  rw [le_div_iff₀ hpos, norm_muTildeJ_mul μk p n k j v hn]
  have := Real.abs_sin_le_one (Real.pi * n * ((j : ℝ) / p - v))
  have := norm_nonneg (fourierCoeff μk p j)
  nlinarith

/-! ### The constants `A_j` -/

lemma sinc_le_inv (x : ℝ) (hx : 0 < x) : |Real.sin (Real.pi * x)| / (Real.pi * x) ≤ 1 / (Real.pi * x) := by
  have : 0 < Real.pi * x := mul_pos Real.pi_pos hx
  gcongr; exact Real.abs_sin_le_one _

lemma Aj_bdd (j : ℕ) (hj : 1 ≤ j) :
    BddAbove ((fun ν : ℝ => |Real.sin (Real.pi * ν)| / (Real.pi * ν)) '' Set.Icc (j : ℝ) (j + 1)) := by
  refine ⟨1 / Real.pi, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hν1 : 1 ≤ ν := le_trans hj' hν.1
  refine (sinc_le_inv ν (by linarith)).trans ?_
  rw [div_le_div_iff₀ (by positivity) Real.pi_pos]; nlinarith [Real.pi_pos]

lemma le_Aj_of_mem (j : ℕ) (hj : 1 ≤ j) (ν : ℝ) (hν : ν ∈ Set.Icc (j : ℝ) (j + 1)) :
    |Real.sin (Real.pi * ν)| / (Real.pi * ν) ≤ Aj j :=
  le_csSup (Aj_bdd j hj) ⟨ν, hν, rfl⟩

/-- For `x ≥ J ≥ 1`: `|sin πx|/(πx) ≤ A_J`. -/
lemma sinc_le_Aj (J : ℕ) (hJ : 1 ≤ J) (x : ℝ) (hx : (J : ℝ) ≤ x) :
    |Real.sin (Real.pi * x)| / (Real.pi * x) ≤ Aj J := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hx0 : 0 ≤ x := by linarith
  set t : ℕ := ⌊x⌋₊ - J
  have hfl : J ≤ ⌊x⌋₊ := Nat.le_floor hx
  have ht : (t : ℝ) = (⌊x⌋₊ : ℝ) - J := by
    simp only [t]; rw [Nat.cast_sub hfl]
  set y : ℝ := x - t
  have hy1 : (J : ℝ) ≤ y := by
    simp only [y]; rw [ht]; linarith [Nat.floor_le hx0]
  have hy2 : y ≤ J + 1 := by
    simp only [y]; rw [ht]; linarith [Nat.lt_floor_add_one x]
  have hsin : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * y)| := by
    have : Real.pi * x = Real.pi * y + ((t : ℤ) : ℝ) * Real.pi := by
      simp only [y]; push_cast; ring
    rw [this, abs_sin_add_int_mul_pi]
  have hyx : y ≤ x := by simp only [y]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hy0 : 0 < y := by linarith
  calc |Real.sin (Real.pi * x)| / (Real.pi * x) = |Real.sin (Real.pi * y)| / (Real.pi * x) := by
        rw [hsin]
    _ ≤ |Real.sin (Real.pi * y)| / (Real.pi * y) := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos Real.pi_pos hy0)
        exact mul_le_mul_of_nonneg_left hyx Real.pi_pos.le
    _ ≤ Aj J := le_Aj_of_mem J hJ y ⟨hy1, hy2⟩

lemma Aj_lower (J : ℕ) (hJ : 1 ≤ J) : 1 / (Real.pi * (J + 1 / 2)) ≤ Aj J := by
  have h := le_Aj_of_mem J hJ ((J : ℝ) + 1 / 2) ⟨by linarith, by linarith⟩
  have hs : |Real.sin (Real.pi * ((J : ℝ) + 1 / 2))| = 1 := by
    rw [show Real.pi * ((J : ℝ) + 1 / 2) = (J : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    simp
  rw [hs] at h; exact h

lemma Aj_nonneg (J : ℕ) (hJ : 1 ≤ J) : 0 ≤ Aj J :=
  le_trans (by positivity) (Aj_lower J hJ)

lemma Aj_anti (J J' : ℕ) (hJ : 1 ≤ J) (hJJ' : J ≤ J') : Aj J' ≤ Aj J := by
  apply csSup_le
  · exact ⟨_, ⟨(J' : ℝ), ⟨le_rfl, by linarith⟩, rfl⟩⟩
  · rintro _ ⟨ν, hν, rfl⟩
    exact sinc_le_Aj J hJ ν (le_trans (by exact_mod_cast hJJ') hν.1)

end PeriodicMAB.Upper.LeakAux

namespace PeriodicMAB.Upper.LeakAux

lemma inv_comb_le (x y l : ℝ) (hx : 0 < x) (hy : 0 < y) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    1 / (l * x + (1 - l) * y) ≤ l / x + (1 - l) / y := by
  have hpos : 0 < l * x + (1 - l) * y := by
    rcases eq_or_lt_of_le hl0 with h | h
    · subst h; simp [hy]
    · have : 0 ≤ (1 - l) * y := mul_nonneg (by linarith) hy.le
      have : 0 < l * x := mul_pos h hx
      linarith
  rw [div_add_div _ _ hx.ne' hy.ne', div_le_div_iff₀ hpos (mul_pos hx hy)]
  have h1 : 0 ≤ l * (1 - l) := mul_nonneg hl0 (by linarith)
  nlinarith [mul_nonneg h1 (sq_nonneg (x - y))]

/-- Convexity of `1/sin` on `(0, π)`: moving two points apart with the same midpoint
increases `1/sin a + 1/sin b`. -/
lemma csc_pair_le (A B a : ℝ) (hA : 0 < A) (hAa : A ≤ a) (haB : a ≤ B) (hB : B < Real.pi) :
    1 / Real.sin a + 1 / Real.sin (A + B - a) ≤ 1 / Real.sin A + 1 / Real.sin B := by
  rcases eq_or_lt_of_le (hAa.trans haB) with hAB | hAB
  · have ha : a = A := le_antisymm (hAB ▸ haB) hAa
    subst ha; rw [← hAB]; ring_nf; rfl
  set l := (B - a) / (B - A) with hl
  have hBA : 0 < B - A := by linarith
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hBA.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hBA]; linarith
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi (by linarith) hB
  have hmemA : A ∈ Set.Icc 0 Real.pi := ⟨hA.le, by linarith⟩
  have hmemB : B ∈ Set.Icc 0 Real.pi := ⟨by linarith, hB.le⟩
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have ea : l * A + (1 - l) * B = a := by rw [hl]; field_simp; ring
  have eb : (1 - l) * A + l * B = A + B - a := by rw [hl]; field_simp; ring
  have h1 : l * Real.sin A + (1 - l) * Real.sin B ≤ Real.sin a := by
    have := hconc.2 hmemA hmemB hl0 (by linarith : 0 ≤ 1 - l) (by ring)
    simpa [smul_eq_mul, ea] using this
  have h2 : (1 - l) * Real.sin A + l * Real.sin B ≤ Real.sin (A + B - a) := by
    have := hconc.2 hmemA hmemB (by linarith : 0 ≤ 1 - l) hl0 (by ring)
    simpa [smul_eq_mul, eb] using this
  have hp1 : 0 < l * Real.sin A + (1 - l) * Real.sin B := by
    rcases eq_or_lt_of_le hl0 with h | h
    · rw [← h]; simp [hsB]
    · nlinarith [mul_pos h hsA, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - l) hsB.le]
  have hp2 : 0 < (1 - l) * Real.sin A + l * Real.sin B := by
    rcases eq_or_lt_of_le hl1 with h | h
    · rw [h]; simp [hsB]
    · nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - l) hsA, mul_nonneg hl0 hsB.le]
  have k1 : 1 / Real.sin a ≤ l / Real.sin A + (1 - l) / Real.sin B :=
    (one_div_le_one_div_of_le hp1 h1).trans (inv_comb_le _ _ l hsA hsB hl0 hl1)
  have k2 : 1 / Real.sin (A + B - a) ≤ (1 - l) / Real.sin A + l / Real.sin B := by
    have hc := inv_comb_le (Real.sin A) (Real.sin B) (1 - l) hsA hsB (by linarith) (by linarith)
    rw [show (1 : ℝ) - (1 - l) = l by ring] at hc
    exact (one_div_le_one_div_of_le hp2 h2).trans hc
  have : l / Real.sin A + (1 - l) / Real.sin B + ((1 - l) / Real.sin A + l / Real.sin B)
      = 1 / Real.sin A + 1 / Real.sin B := by ring
  linarith

lemma sin_ge_mul (w c : ℝ) (hw : 0 ≤ w) (hc : w ^ 2 / 6 ≤ 1 - c) : c * w ≤ Real.sin w := by
  have := Real.sin_ge_sub_cube hw
  nlinarith [mul_le_mul_of_nonneg_left hc hw]

lemma sin_ge_cos_bound (w : ℝ) : 1 - (Real.pi / 2 - w) ^ 2 / 2 ≤ Real.sin w := by
  rw [← Real.cos_pi_div_two_sub]; exact Real.one_sub_sq_div_two_le_cos

/-- The key trigonometric inequality `csc A + csc B ≤ 2π/(A+B)` in the three regimes used. -/
lemma csc_K (A B : ℝ) (hA : 0 < A) (hAB : A ≤ B) (hB : B ≤ Real.pi / 2)
    (h : (A = Real.pi / 6 ∧ B = Real.pi / 2) ∨ (B = 3 * A ∧ A ≤ Real.pi / 8) ∨
      4 * (B - A) ≤ A + B) :
    1 / Real.sin A + 1 / Real.sin B ≤ 2 * Real.pi / (A + B) := by
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have hAB0 : 0 < A + B := by linarith
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hA8⟩ | hr
  · rw [Real.sin_pi_div_six, Real.sin_pi_div_two]
    have : 2 * Real.pi / (Real.pi / 6 + Real.pi / 2) = 3 := by field_simp; ring
    rw [this]; norm_num
  · -- m = 1, p ≥ 4
    have h1 : (97 / 100) * A ≤ Real.sin A := sin_ge_mul A _ hA.le (by nlinarith)
    have h2 : (76 / 100) * (3 * A) ≤ Real.sin (3 * A) :=
      sin_ge_mul (3 * A) _ (by linarith) (by nlinarith)
    have q1 : 0 < (97 / 100) * A := by linarith
    have q2 : 0 < (76 / 100) * (3 * A) := by linarith
    have e1 : 1 / Real.sin A ≤ 1 / ((97 / 100) * A) := one_div_le_one_div_of_le q1 h1
    have e2 : 1 / Real.sin (3 * A) ≤ 1 / ((76 / 100) * (3 * A)) := one_div_le_one_div_of_le q2 h2
    have e3 : 1 / ((97 / 100) * A) + 1 / ((76 / 100) * (3 * A)) ≤ 2 * Real.pi / (A + 3 * A) := by
      rw [div_add_div _ _ q1.ne' q2.ne', div_le_div_iff₀ (mul_pos q1 q2) (by linarith)]
      nlinarith [sq_nonneg A, mul_pos hA hA]
    linarith
  · by_cases hB12 : B ≤ 6 / 5
    · have h1 : (76 / 100) * A ≤ Real.sin A := sin_ge_mul A _ hA.le (by nlinarith)
      have h2 : (76 / 100) * B ≤ Real.sin B := sin_ge_mul B _ (by linarith) (by nlinarith)
      have q1 : 0 < (76 / 100) * A := by linarith
      have q2 : 0 < (76 / 100) * B := by linarith
      have e1 : 1 / Real.sin A ≤ 1 / ((76 / 100) * A) := one_div_le_one_div_of_le q1 h1
      have e2 : 1 / Real.sin B ≤ 1 / ((76 / 100) * B) := one_div_le_one_div_of_le q2 h2
      have e3 : 1 / ((76 / 100) * A) + 1 / ((76 / 100) * B) ≤ 2 * Real.pi / (A + B) := by
        rw [div_add_div _ _ q1.ne' q2.ne', div_le_div_iff₀ (mul_pos q1 q2) hAB0]
        have hq : (A + B) ^ 2 ≤ 64 / 15 * (A * B) := by nlinarith
        nlinarith [mul_pos hA (show 0 < B by linarith)]
      linarith
    · push_neg at hB12
      by_cases hA1 : A < 1
      · have h1 : (5 / 6) * A ≤ Real.sin A := sin_ge_mul A _ hA.le (by nlinarith)
        have h2 : 93 / 100 ≤ Real.sin B := by
          have := sin_ge_cos_bound B
          have hx0 : 0 ≤ Real.pi / 2 - B := by linarith
          have hx1 : Real.pi / 2 - B ≤ 3708 / 10000 := by linarith
          nlinarith [mul_le_mul hx1 hx1 hx0 (by norm_num)]
        have q1 : 0 < (5 / 6) * A := by linarith
        have e1 : 1 / Real.sin A ≤ 1 / ((5 / 6) * A) := one_div_le_one_div_of_le q1 h1
        have e2 : 1 / Real.sin B ≤ 1 / (93 / 100) := one_div_le_one_div_of_le (by norm_num) h2
        have e3 : 1 / ((5 / 6) * A) + 1 / (93 / 100) ≤ 2 * Real.pi / (A + B) := by
          have hB' : A + B ≤ 8 / 3 * A := by linarith
          have : 3 * Real.pi / (4 * A) ≤ 2 * Real.pi / (A + B) := by
            rw [div_le_div_iff₀ (by linarith) hAB0]; nlinarith
          refine le_trans ?_ this
          rw [div_add_div _ _ q1.ne' (by norm_num), div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
        linarith
      · push_neg at hA1
        set α := Real.pi / 2 - A
        set β := Real.pi / 2 - B
        have hα0 : 0 ≤ α := by simp only [α]; linarith
        have hβ0 : 0 ≤ β := by simp only [β]; linarith
        have hβα : β ≤ α := by simp only [α, β]; linarith
        have hα1 : α ≤ 571 / 1000 := by simp only [α]; linarith
        have h1 : 1 - α ^ 2 / 2 ≤ Real.sin A := sin_ge_cos_bound A
        have h2 : 1 - β ^ 2 / 2 ≤ Real.sin B := sin_ge_cos_bound B
        have hp1 : 0 < 1 - α ^ 2 / 2 := by nlinarith
        have hp2 : 0 < 1 - β ^ 2 / 2 := by nlinarith
        have e1 : 1 / Real.sin A ≤ 1 + 6 / 10 * α ^ 2 := by
          refine (one_div_le_one_div_of_le hp1 h1).trans ?_
          have hα2 : α ^ 2 ≤ 1 / 3 := by nlinarith
          rw [div_le_iff₀ hp1]; nlinarith [mul_nonneg (sq_nonneg α) (by linarith : (0:ℝ) ≤ 1 / 3 - α ^ 2)]
        have e2 : 1 / Real.sin B ≤ 1 + 6 / 10 * β ^ 2 := by
          refine (one_div_le_one_div_of_le hp2 h2).trans ?_
          have hβ2 : β ^ 2 ≤ 1 / 3 := by nlinarith
          rw [div_le_iff₀ hp2]; nlinarith [mul_nonneg (sq_nonneg β) (by linarith : (0:ℝ) ≤ 1 / 3 - β ^ 2)]
        have hsum : A + B = Real.pi - (α + β) := by simp only [α, β]; ring
        have e3 : 2 + 6 / 10 * (α ^ 2 + β ^ 2) ≤ 2 * Real.pi / (A + B) := by
          rw [hsum, le_div_iff₀ (by linarith)]
          nlinarith [mul_nonneg hα0 hβ0, mul_nonneg hα0 hα0, mul_nonneg hβ0 hβ0]
        linarith

end PeriodicMAB.Upper.LeakAux

namespace PeriodicMAB.Upper.LeakAux

/-- Pair bound: `csc(π(m/p − u)) + csc(π(m/p + u)) ≤ p/m` for `1 ≤ m`, `2m < p`,
`|u| ≤ 1/(2p)`. -/
lemma pair_bound (p m : ℕ) (hm : 1 ≤ m) (hmp : 2 * m < p) (u : ℝ)
    (hu : |u| ≤ 1 / (2 * p)) :
    1 / Real.sin (Real.pi * ((m : ℝ) / p - u)) + 1 / Real.sin (Real.pi * ((m : ℝ) / p + u)) ≤
      (p : ℝ) / m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp' : 2 * (m : ℝ) + 1 ≤ p := by exact_mod_cast hmp
  have hpi := Real.pi_pos
  -- reduce to `w = |u| ≥ 0`
  have key : ∀ w : ℝ, 0 ≤ w → w ≤ 1 / (2 * p) →
      1 / Real.sin (Real.pi * ((m : ℝ) / p - w)) + 1 / Real.sin (Real.pi * ((m : ℝ) / p + w)) ≤
        (p : ℝ) / m := by
    intro w hw0 hw1
    set A := Real.pi * (2 * m - 1) / (2 * p)
    set B := Real.pi * (2 * m + 1) / (2 * p)
    have hA : 0 < A := by
      simp only [A]; apply div_pos _ (by positivity); nlinarith
    have hAa : A ≤ Real.pi * ((m : ℝ) / p - w) := by
      simp only [A]
      rw [div_le_iff₀ (by positivity)]
      have : w * (2 * p) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hw1; linarith
      have e : Real.pi * ((m : ℝ) / p - w) * (2 * p) = Real.pi * (2 * m - w * (2 * p)) := by
        field_simp
      rw [e]; nlinarith
    have haB : Real.pi * ((m : ℝ) / p - w) ≤ B := by
      simp only [B]
      rw [le_div_iff₀ (by positivity)]
      have e : Real.pi * ((m : ℝ) / p - w) * (2 * p) = Real.pi * (2 * m - w * (2 * p)) := by
        field_simp
      rw [e]; nlinarith [mul_nonneg hw0 hp.le]
    have hBpi2 : B ≤ Real.pi / 2 := by
      simp only [B]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hBpi : B < Real.pi := by linarith
    have hsum : A + B - Real.pi * ((m : ℝ) / p - w) = Real.pi * ((m : ℝ) / p + w) := by
      simp only [A, B]; field_simp; ring
    have h1 := csc_pair_le A B (Real.pi * ((m : ℝ) / p - w)) hA hAa haB hBpi
    rw [hsum] at h1
    have hAB : A ≤ B := hAa.trans haB
    have hcase : (A = Real.pi / 6 ∧ B = Real.pi / 2) ∨ (B = 3 * A ∧ A ≤ Real.pi / 8) ∨
        4 * (B - A) ≤ A + B := by
      by_cases hm1 : m = 1
      · subst hm1
        by_cases hp3 : p = 3
        · subst hp3; left; simp only [A, B]; constructor <;> push_cast <;> ring
        · right; left
          have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
          simp only [A, B]; push_cast
          constructor
          · ring
          · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      · right; right
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
        simp only [A, B]
        rw [show Real.pi * (2 * m + 1) / (2 * p) - Real.pi * (2 * m - 1) / (2 * p) =
          Real.pi / p by field_simp; ring,
          show Real.pi * (2 * m - 1) / (2 * p) + Real.pi * (2 * m + 1) / (2 * p) =
          2 * Real.pi * m / p by field_simp; ring]
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hp]; nlinarith
    have h2 := csc_K A B hA hAB hBpi2 hcase
    have h3 : 2 * Real.pi / (A + B) = (p : ℝ) / m := by
      simp only [A, B]; field_simp; ring
    linarith
  rcases le_total 0 u with hu0 | hu0
  · exact key u hu0 (by rwa [abs_of_nonneg hu0] at hu)
  · have := key (-u) (by linarith) (by rwa [abs_of_nonpos hu0] at hu)
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
    linarith

/-- The pair bound converted to the constants `A_j`: `(1/n)(csc + csc) ≤ π A_{2mg−1}`. -/
lemma pair_bound_A (n g p m : ℕ) (hg : 1 ≤ g) (hm : 1 ≤ m) (hmp : 2 * m < p)
    (hn : 2 * g * p < n) (u : ℝ) (hu : |u| ≤ (g : ℝ) / n) :
    1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) +
      1 / (n * Real.sin (Real.pi * ((m : ℝ) / p + u))) ≤ Real.pi * Aj (2 * m * g - 1) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : 2 * (g : ℝ) * p < n := by exact_mod_cast hn
  have hu' : |u| ≤ 1 / (2 * p) := by
    refine hu.trans ?_
    rw [div_le_div_iff₀ hnpos (by positivity)]; nlinarith
  have hpb := pair_bound p m hm hmp u hu'
  have hJ : 1 ≤ 2 * m * g - 1 := by
    have : 2 ≤ 2 * m * g := by nlinarith
    omega
  have hJc : ((2 * m * g - 1 : ℕ) : ℝ) = 2 * m * g - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hlow := Aj_lower (2 * m * g - 1) hJ
  rw [hJc] at hlow
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hden : 0 < 2 * (m : ℝ) * g - 1 + 1 / 2 := by nlinarith
  calc 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) +
        1 / (n * Real.sin (Real.pi * ((m : ℝ) / p + u)))
      = (1 / n) * (1 / Real.sin (Real.pi * ((m : ℝ) / p - u)) +
          1 / Real.sin (Real.pi * ((m : ℝ) / p + u))) := by
        simp only [one_div, mul_inv]; ring
    _ ≤ (1 / n) * ((p : ℝ) / m) := by gcongr
    _ ≤ 1 / (2 * m * g - 1 + 1 / 2) := by
        rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hden]
        nlinarith
    _ = Real.pi * (1 / (Real.pi * (2 * m * g - 1 + 1 / 2))) := by
        field_simp
    _ ≤ Real.pi * Aj (2 * m * g - 1) := by gcongr


/-- Middle term (`2m = p`): `1/(n sin(π(1/2 − u))) ≤ π A_{2mg−1}`. -/
lemma mid_bound_A (n g p m : ℕ) (hg : 1 ≤ g) (hm : 1 ≤ m) (hmp : 2 * m = p)
    (hn : 2 * g * p < n) (u : ℝ) (hu : |u| ≤ (g : ℝ) / n) :
    1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) ≤ Real.pi * Aj (2 * m * g - 1) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : 2 * (g : ℝ) * p < n := by exact_mod_cast hn
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
  have hmp' : 2 * (m : ℝ) = p := by exact_mod_cast hmp
  have hu4 : |u| ≤ 1 / 4 := by
    refine hu.trans ?_
    rw [div_le_div_iff₀ hnpos (by norm_num)]; nlinarith
  have hsin : Real.sin (Real.pi * ((m : ℝ) / p - u)) = Real.cos (Real.pi * u) := by
    have : Real.pi * ((m : ℝ) / p - u) = Real.pi / 2 - Real.pi * u := by
      rw [← hmp']; field_simp
    rw [this, Real.sin_pi_div_two_sub]
  have hcos : 1 / 2 ≤ Real.cos (Real.pi * u) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * u)
    have h2 : (Real.pi * u) ^ 2 ≤ (Real.pi / 4) ^ 2 := by
      rw [mul_pow, div_pow]
      have : u ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hu4 2
      nlinarith [sq_nonneg Real.pi]
    have hpi := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  rw [hsin]
  have hJ : 1 ≤ 2 * m * g - 1 := by
    have : 2 ≤ 2 * m * g := by nlinarith
    omega
  have hJc : ((2 * m * g - 1 : ℕ) : ℝ) = 2 * m * g - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have hlow := Aj_lower (2 * m * g - 1) hJ
  rw [hJc] at hlow
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hden : 0 < 2 * (m : ℝ) * g - 1 + 1 / 2 := by nlinarith
  calc 1 / (n * Real.cos (Real.pi * u)) ≤ 1 / (n * (1 / 2)) := by
        apply one_div_le_one_div_of_le (by positivity); gcongr
    _ ≤ 1 / (2 * m * g - 1 + 1 / 2) := by
        apply one_div_le_one_div_of_le hden
        have : 2 * (m : ℝ) * g = g * p := by rw [← hmp']; ring
        nlinarith
    _ = Real.pi * (1 / (Real.pi * (2 * m * g - 1 + 1 / 2))) := by field_simp
    _ ≤ Real.pi * Aj (2 * m * g - 1) := by gcongr

/-- **Leakage core.** For `|u| ≤ g/n` and `2gp < n`,
`∑_{m=1}^{p−1} 1/(n sin(π(m/p − u))) ≤ π U₂`. -/
lemma leak_core (n g p : ℕ) (hg : 1 ≤ g) (hp : 1 ≤ p) (hn : 2 * g * p < n) (u : ℝ)
    (hu : |u| ≤ (g : ℝ) / n) :
    ∑ m ∈ Icc 1 (p - 1), 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) ≤
      Real.pi * U2 n g := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set f : ℕ → ℝ := fun m => 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) with hf
  set c : ℕ → ℝ := fun m => Real.pi * Aj (2 * m * g - 1) with hc
  change ∑ m ∈ Icc 1 (p - 1), f m ≤ Real.pi * U2 n g
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 (p - 1)) (fun m => 2 * m < p)]
  set L := (Icc 1 (p - 1)).filter (fun m => 2 * m < p) with hL
  set N := (Icc 1 (p - 1)).filter (fun m => ¬ 2 * m < p) with hN
  rw [← Finset.sum_filter_add_sum_filter_not N (fun m => 2 * m = p)]
  set Mid := N.filter (fun m => 2 * m = p) with hMid
  set R := N.filter (fun m => ¬ 2 * m = p) with hR
  have hRL : ∑ m ∈ R, f m = ∑ m ∈ L, f (p - m) := by
    apply Finset.sum_nbij' (fun m => p - m) (fun m => p - m)
    · intro m hm
      simp only [hR, hN, hL, Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter,
        Set.mem_setOf_eq] at hm ⊢
      omega
    · intro m hm
      simp only [hR, hN, hL, Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter,
        Set.mem_setOf_eq] at hm ⊢
      omega
    · intro m hm
      simp only [hR, hN, Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter,
        Set.mem_setOf_eq] at hm
      omega
    · intro m hm
      simp only [hL, Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter,
        Set.mem_setOf_eq] at hm
      omega
    · intro m hm
      simp only [hR, hN, Finset.mem_filter, Finset.mem_Icc, Finset.coe_filter,
        Set.mem_setOf_eq] at hm
      congr 1; omega
  have hfpm : ∀ m ∈ L, f (p - m) = 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p + u))) := by
    intro m hm
    simp only [hL, Finset.mem_filter, Finset.mem_Icc] at hm
    simp only [hf]
    rw [Nat.cast_sub (by omega)]
    congr 2
    rw [show Real.pi * (((p : ℝ) - m) / p - u) = Real.pi - Real.pi * ((m : ℝ) / p + u) by
      field_simp; ring, Real.sin_pi_sub]
  have hLb : ∑ m ∈ L, f m + ∑ m ∈ L, f (p - m) ≤ ∑ m ∈ L, c m := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m hm
    rw [hfpm m hm]
    simp only [hL, Finset.mem_filter, Finset.mem_Icc] at hm
    exact pair_bound_A n g p m hg hm.1.1 hm.2 hn u hu
  have hMb : ∑ m ∈ Mid, f m ≤ ∑ m ∈ Mid, c m := by
    apply Finset.sum_le_sum
    intro m hm
    simp only [hMid, hN, Finset.mem_filter, Finset.mem_Icc] at hm
    exact mid_bound_A n g p m hg hm.1.1.1 hm.2 hn u hu
  have hdisj : Disjoint L Mid := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [hL, hMid, hN, Finset.mem_filter] at hm1 hm2
    omega
  have hsub : L ∪ Mid ⊆ Icc 1 ((n - 1) / (4 * g)) := by
    intro m hm
    rw [Finset.mem_union] at hm
    have h : 1 ≤ m ∧ 2 * m ≤ p := by
      rcases hm with hm | hm
      · simp only [hL, Finset.mem_filter, Finset.mem_Icc] at hm; omega
      · simp only [hMid, hN, Finset.mem_filter, Finset.mem_Icc] at hm; omega
    rw [Finset.mem_Icc]
    refine ⟨h.1, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : m * (4 * g) ≤ 2 * g * p := by nlinarith
    omega
  have hcnn : ∀ m ∈ Icc 1 ((n - 1) / (4 * g)), 0 ≤ c m := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hJ : 1 ≤ 2 * m * g - 1 := by
      have : 2 ≤ 2 * m * g := by nlinarith
      omega
    exact mul_nonneg Real.pi_pos.le (Aj_nonneg _ hJ)
  have hU2 : Real.pi * U2 n g = ∑ m ∈ Icc 1 ((n - 1) / (4 * g)), c m := by
    simp only [U2, hc, Finset.mul_sum]
  calc ∑ m ∈ L, f m + (∑ m ∈ Mid, f m + ∑ m ∈ R, f m)
      = (∑ m ∈ L, f m + ∑ m ∈ L, f (p - m)) + ∑ m ∈ Mid, f m := by rw [hRL]; ring
    _ ≤ ∑ m ∈ L, c m + ∑ m ∈ Mid, c m := add_le_add hLb hMb
    _ = ∑ m ∈ L ∪ Mid, c m := (Finset.sum_union hdisj).symm
    _ ≤ ∑ m ∈ Icc 1 ((n - 1) / (4 * g)), c m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hcnn m hm)
    _ = Real.pi * U2 n g := hU2.symm

end PeriodicMAB.Upper.LeakAux

namespace PeriodicMAB.Upper.LeakAux

lemma bigB_nonneg (μk : ℕ → ℝ) (p : ℕ) : 0 ≤ bigB μk p := by
  unfold bigB
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖fourierCoeff μk p j‖) hj)
  · exact le_rfl

lemma norm_coeff_le_bigB (μk : ℕ → ℝ) (p j : ℕ) (hj : j ∈ presentSet μk p) :
    ‖fourierCoeff μk p j‖ ≤ bigB μk p := by
  unfold bigB
  rw [dif_pos ⟨j, hj⟩]
  exact Finset.le_sup' (fun j => ‖fourierCoeff μk p j‖) hj

lemma muTildeJ_eq_zero (μk : ℕ → ℝ) (p n k j : ℕ) (v : ℝ) (hb : fourierCoeff μk p j = 0) :
    muTildeJ μk p n k j v = 0 := by
  unfold muTildeJ; simp [hb]

lemma U2_le_U1 (n g : ℕ) (hg : 1 ≤ g) : U2 n g ≤ U1 n g := by
  unfold U2 U1
  have h1 : ∑ j ∈ Icc 1 ((n - 1) / (4 * g)), Aj (2 * j * g - 1) ≤
      ∑ j ∈ Icc 1 ((n - 1) / (4 * g)), Aj ((2 * (j - 1) + 1) * g) := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_Icc] at hj
    apply Aj_anti
    · nlinarith
    · have : (2 * (j - 1) + 1) * g + g = 2 * j * g := by
        have : j - 1 + 1 = j := Nat.sub_add_cancel hj.1
        nlinarith
      omega
  have h2 : ∑ j ∈ Icc 1 ((n - 1) / (4 * g)), Aj ((2 * (j - 1) + 1) * g) =
      ∑ j ∈ range ((n - 1) / (4 * g)), Aj ((2 * j + 1) * g) := by
    apply Finset.sum_nbij' (fun j => j - 1) (fun j => j + 1)
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      omega
    · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro j _; omega
    · intro j _; rfl
  have h3 : ∑ j ∈ range ((n - 1) / (4 * g)), Aj ((2 * j + 1) * g) ≤
      ∑ j ∈ range ((n - 2 * g - 1) / (4 * g) + 1), Aj ((2 * j + 1) * g) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      have hg4 : 0 < 4 * g := by omega
      have : (n - 1) / (4 * g) ≤ (n - 2 * g - 1) / (4 * g) + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hg4]
        have hq := Nat.div_add_mod (n - 2 * g - 1) (4 * g)
        have hr := Nat.mod_lt (n - 2 * g - 1) hg4
        have e : 4 * g * ((n - 2 * g - 1) / (4 * g) + 1) =
            4 * g * ((n - 2 * g - 1) / (4 * g)) + 4 * g := by ring
        rw [e]
        generalize 4 * g * ((n - 2 * g - 1) / (4 * g)) = X at *
        omega
      omega
    · intro j _ _
      exact Aj_nonneg _ (by nlinarith)
  linarith

lemma two_g_p_lt (n g p : ℕ) (hA3 : Assumption3Arm n g p) : 2 * g * p < n := by
  obtain ⟨hg, _, hp⟩ := hA3
  have hg0 : (0 : ℝ) < 2 * g := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  rw [lt_div_iff₀ hg0] at hp
  have : ((2 * g * p : ℕ) : ℝ) < n := by push_cast; linarith
  exact_mod_cast this

/-- **Part 2 of Lemma 2.** -/
lemma lemma2_part2 (μk : ℕ → ℝ) (p n g k : ℕ) (hper : IsMinPeriod μk p)
    (hA3 : Assumption3Arm n g p) :
    ∀ v ∈ nbhdV μk p n g,
      ‖∑ j ∈ (range p).filter (fun j : ℕ => (g : ℝ) / n ≤ |(j : ℝ) / p - v|),
          muTildeJ μk p n k j v‖ ≤ Real.pi * bigB μk p * U2 n g := by
  intro v hv
  have hp1 : 1 ≤ p := hper.1
  have hg2 : 2 ≤ g := hA3.1
  have hgp := two_g_p_lt n g p hA3
  have hn1 : 1 ≤ n := by nlinarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg2
  have hgpR : 2 * (g : ℝ) * p < n := by exact_mod_cast hgp
  have hgn : (g : ℝ) / n < 1 / (2 * p) := by
    rw [div_lt_div_iff₀ hnpos (by positivity)]; linarith
  obtain ⟨hv0, hv1⟩ := hv
  simp only [Set.mem_iUnion] at hv1
  obtain ⟨j', hj', hvj⟩ := hv1
  have hj'p : j' < p := by
    have := (Finset.mem_filter.mp hj').1; exact Finset.mem_range.mp this
  set u := v - (j' : ℝ) / p with hu
  have hu_abs : |u| ≤ (g : ℝ) / n := by
    rw [abs_le, hu]; constructor <;> linarith [hvj.1, hvj.2]
  set B := bigB μk p
  have hB0 : 0 ≤ B := bigB_nonneg μk p
  -- bound for each `j ≠ j'`
  have hterm : ∀ j ∈ (range p).erase j',
      ‖muTildeJ μk p n k j v‖ ≤ B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) := by
    intro j hj
    obtain ⟨hjj', hjp⟩ := Finset.mem_erase.mp hj
    have hjp' : j < p := Finset.mem_range.mp hjp
    by_cases hb : fourierCoeff μk p j = 0
    · rw [muTildeJ_eq_zero μk p n k j v hb, norm_zero]
      exact mul_nonneg hB0 (by positivity)
    · have hjpres : j ∈ presentSet μk p := Finset.mem_filter.mpr ⟨hjp, hb⟩
      -- `sin(π θ) ≠ 0`
      have hs : Real.sin (Real.pi * ((j : ℝ) / p - v)) ≠ 0 := by
        intro h0
        rw [Real.sin_eq_zero_iff] at h0
        obtain ⟨z, hz⟩ := h0
        have hz' : (j : ℝ) / p - v = z := by
          have := Real.pi_pos.ne'
          field_simp at hz
          field_simp
          linarith
        -- `j/p − v = j/p − j'/p − u` with `|u| < 1/(2p)` forces `j = j'`
        have hjr : (j : ℝ) - j' - z * p = u * p := by
          rw [hu]; field_simp at hz' ⊢; linarith
        have hup : |u * p| < 1 / 2 := by
          rw [abs_mul, abs_of_pos hpR]
          have := lt_of_le_of_lt hu_abs hgn
          rw [lt_div_iff₀ (by positivity)] at this; linarith
        have hint : ((j : ℤ) - j' - z * p : ℤ) = 0 := by
          have h1 : |(((j : ℤ) - j' - z * p : ℤ) : ℝ)| < 1 := by
            push_cast; rw [hjr]; linarith
          have h2 : |((j : ℤ) - j' - z * p : ℤ)| < 1 := by exact_mod_cast h1
          exact Int.abs_lt_one_iff.mp h2
        have : (j : ℤ) - j' = z * p := by linarith
        have hdvd : (p : ℤ) ∣ (j : ℤ) - j' := ⟨z, by rw [this]; ring⟩
        have hlt : |(j : ℤ) - j'| < p := by rw [abs_lt]; constructor <;> omega
        have := Int.eq_zero_of_abs_lt_dvd hdvd hlt
        omega
      have := norm_muTildeJ_le μk p n k j v hn1 hs
      calc ‖muTildeJ μk p n k j v‖
          ≤ ‖fourierCoeff μk p j‖ / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) := this
        _ ≤ B / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) := by
            gcongr; exact norm_coeff_le_bigB μk p j hjpres
        _ = B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) := by ring
  -- the term `j = j'`, if it is in the filter, vanishes
  have hj'zero : (g : ℝ) / n ≤ |(j' : ℝ) / p - v| → ‖muTildeJ μk p n k j' v‖ = 0 := by
    intro hge
    have heq : |(j' : ℝ) / p - v| = (g : ℝ) / n := by
      apply le_antisymm _ hge
      rw [abs_sub_comm]; rw [← hu]; exact hu_abs
    have hmul := norm_muTildeJ_mul μk p n k j' v hn1
    have hsn : |Real.sin (Real.pi * n * ((j' : ℝ) / p - v))| = 0 := by
      rcases abs_eq (by positivity : (0 : ℝ) ≤ (g : ℝ) / n) |>.mp heq with h | h
      · rw [h, show Real.pi * n * ((g : ℝ) / n) = (g : ℕ) * Real.pi by field_simp,
          Real.sin_nat_mul_pi, abs_zero]
      · rw [h, show Real.pi * n * (-((g : ℝ) / n)) = ((-(g : ℤ) : ℤ) : ℝ) * Real.pi by
          push_cast; field_simp, Real.sin_int_mul_pi, abs_zero]
    have hspos : 0 < (n : ℝ) * |Real.sin (Real.pi * ((j' : ℝ) / p - v))| := by
      apply mul_pos hnpos
      rw [abs_pos]
      rcases abs_eq (by positivity : (0 : ℝ) ≤ (g : ℝ) / n) |>.mp heq with h | h
      · rw [h]
        apply (Real.sin_pos_of_pos_of_lt_pi (by positivity) _).ne'
        have : (g : ℝ) / n < 1 := by
          have := hgn; have : 1 / (2 * (p : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
            linarith
          linarith
        nlinarith [Real.pi_pos]
      · rw [h]
        have : (g : ℝ) / n < 1 := by
          have := hgn; have : 1 / (2 * (p : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
            linarith
          linarith
        have hpos : 0 < Real.sin (Real.pi * ((g : ℝ) / n)) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        rw [mul_neg, Real.sin_neg]; linarith
    rw [hsn, mul_zero] at hmul
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact absurd h hspos.ne'
  -- assemble
  set F := (range p).filter (fun j : ℕ => (g : ℝ) / n ≤ |(j : ℝ) / p - v|)
  have hsumF : ‖∑ j ∈ F, muTildeJ μk p n k j v‖ ≤
      ∑ j ∈ (range p).erase j', B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) := by
    refine (norm_sum_le _ _).trans ?_
    set h : ℕ → ℝ := fun j => if j = j' then 0 else
      B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) with hh
    have h1 : ∑ j ∈ F, ‖muTildeJ μk p n k j v‖ ≤ ∑ j ∈ F, h j := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [hh]
      split_ifs with hjj
      · subst hjj; exact (hj'zero (Finset.mem_filter.mp hj).2).le
      · exact hterm j (Finset.mem_erase.mpr ⟨hjj, (Finset.mem_filter.mp hj).1⟩)
    have h2 : ∑ j ∈ F, h j ≤ ∑ j ∈ range p, h j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j _ _; simp only [hh]; split_ifs
      · exact le_rfl
      · exact mul_nonneg hB0 (by positivity)
    have h3 : ∑ j ∈ range p, h j =
        ∑ j ∈ (range p).erase j', B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) := by
      rw [← Finset.add_sum_erase (range p) h (Finset.mem_range.mpr hj'p)]
      simp only [hh, if_pos rfl, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (Finset.mem_erase.mp hj).1]
    linarith
  -- reindex the erased sum by `m = (j − j') mod p`
  have hreindex : ∑ j ∈ (range p).erase j', 1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|) =
      ∑ m ∈ Icc 1 (p - 1), 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) := by
    symm
    apply Finset.sum_nbij' (fun m => (j' + m) % p) (fun j => (j + p - j') % p)
    · intro m hm
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range, ne_eq] at hm ⊢
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      intro heq
      have h1 := Nat.mod_add_div (j' + m) p
      rw [heq] at h1
      generalize (j' + m) / p = q at h1
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · subst h0; omega
      · have : p ≤ p * q := Nat.le_mul_of_pos_right p hpos
        omega
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range, ne_eq] at hj ⊢
      obtain ⟨hjj, hjp⟩ := hj
      constructor
      · rcases lt_or_gt_of_ne hjj with h | h
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show j + p - j' = (j - j') + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]; omega
      · have := Nat.mod_lt (j + p - j') (show 0 < p by omega)
        omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rcases lt_or_ge (j' + m) p with h | h
      · rw [Nat.mod_eq_of_lt h, show j' + m + p - j' = m + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show (j' + m) % p = j' + m - p by
          rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)],
          show j' + m - p + p - j' = m by omega, Nat.mod_eq_of_lt (by omega)]
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_range, ne_eq] at hj
      obtain ⟨hjj, hjp⟩ := hj
      rcases lt_or_gt_of_ne hjj with h | h
      · rw [Nat.mod_eq_of_lt (show j + p - j' < p by omega),
          show j' + (j + p - j') = j + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjp]
      · rw [show j + p - j' = (j - j') + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show j - j' < p by omega), show j' + (j - j') = j by omega,
          Nat.mod_eq_of_lt hjp]
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hq := Nat.mod_add_div (j' + m) p
      set q := (j' + m) / p
      have hcast : (((j' + m) % p : ℕ) : ℝ) = (j' : ℝ) + m - p * q := by
        have : (((j' + m) % p : ℕ) : ℝ) + p * q = j' + m := by exact_mod_cast hq
        linarith
      have harg : Real.pi * ((((j' + m) % p : ℕ) : ℝ) / p - v) =
          Real.pi * ((m : ℝ) / p - u) + ((-(q : ℤ) : ℤ) : ℝ) * Real.pi := by
        rw [hcast, hu]; push_cast; field_simp; ring
      rw [harg, abs_sin_add_int_mul_pi]
      have hpos : 0 < Real.sin (Real.pi * ((m : ℝ) / p - u)) := by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
        have hm2 : (m : ℝ) ≤ p - 1 := by
          have : m ≤ p - 1 := hm.2
          have : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp1]; simp
          exact_mod_cast (show (m : ℝ) ≤ ((p - 1 : ℕ) : ℝ) by exact_mod_cast hm.2).trans this.le
        have hu2 : |u| < 1 / (2 * p) := lt_of_le_of_lt hu_abs hgn
        rw [abs_lt] at hu2
        apply Real.sin_pos_of_pos_of_lt_pi
        · apply mul_pos Real.pi_pos
          have : 1 / (p : ℝ) ≤ m / p := by gcongr
          have : 1 / (2 * (p : ℝ)) < 1 / p := by
            rw [div_lt_div_iff₀ (by positivity) hpR]; linarith
          linarith
        · have : (m : ℝ) / p ≤ (p - 1) / p := by gcongr
          have : ((p : ℝ) - 1) / p + 1 / (2 * p) < 1 := by
            rw [div_add_div _ _ hpR.ne' (by positivity), div_lt_one (by positivity)]; nlinarith
          nlinarith [Real.pi_pos]
      rw [abs_of_pos hpos]
  have hcore := leak_core n g p (by omega) hp1 hgp u hu_abs
  calc ‖∑ j ∈ F, muTildeJ μk p n k j v‖
      ≤ ∑ j ∈ (range p).erase j', B * (1 / (n * |Real.sin (Real.pi * ((j : ℝ) / p - v))|)) :=
        hsumF
    _ = B * ∑ m ∈ Icc 1 (p - 1), 1 / (n * Real.sin (Real.pi * ((m : ℝ) / p - u))) := by
        rw [← Finset.mul_sum, hreindex]
    _ ≤ B * (Real.pi * U2 n g) := by gcongr
    _ = Real.pi * B * U2 n g := by ring

end PeriodicMAB.Upper.LeakAux

namespace PeriodicMAB.Upper.LeakAux

/-- Fractional position of `j/p` to the right of `v`. -/
noncomputable def tF (p : ℕ) (v : ℝ) (j : ℕ) : ℝ := Int.fract ((j : ℝ) / p - v)

/-- Circular distance between `v` and `j/p`. -/
noncomputable def dF (p : ℕ) (v : ℝ) (j : ℕ) : ℝ :=
  if tF p v j ≤ 1 / 2 then tF p v j else 1 - tF p v j

/-- Side of `j/p` relative to `v`. -/
noncomputable def sF (p : ℕ) (v : ℝ) (j : ℕ) : Bool := decide (tF p v j ≤ 1 / 2)

/-- Rank of `j/p` among the frequencies on its side. -/
noncomputable def rF (n g p : ℕ) (v : ℝ) (j : ℕ) : ℕ := ⌊(dF p v j - (g : ℝ) / n) * p⌋₊

lemma tF_nonneg (p : ℕ) (v : ℝ) (j : ℕ) : 0 ≤ tF p v j := Int.fract_nonneg _
lemma tF_lt_one (p : ℕ) (v : ℝ) (j : ℕ) : tF p v j < 1 := Int.fract_lt_one _

lemma dF_le_half (p : ℕ) (v : ℝ) (j : ℕ) : dF p v j ≤ 1 / 2 := by
  unfold dF; split_ifs with h
  · exact h
  · push_neg at h; linarith

lemma sin_dF (p n : ℕ) (v : ℝ) (j : ℕ) :
    |Real.sin (Real.pi * ((j : ℝ) / p - v))| = Real.sin (Real.pi * dF p v j) ∧
      |Real.sin (Real.pi * n * ((j : ℝ) / p - v))| = |Real.sin (Real.pi * n * dF p v j)| := by
  set θ := (j : ℝ) / p - v
  have hθ : θ = ⌊θ⌋ + tF p v j := by unfold tF; rw [Int.floor_add_fract]
  have ht0 := tF_nonneg p v j
  have ht1 := tF_lt_one p v j
  have h1 : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * tF p v j)| := by
    rw [hθ, show Real.pi * (⌊θ⌋ + tF p v j) = Real.pi * tF p v j + (⌊θ⌋ : ℝ) * Real.pi by ring,
      abs_sin_add_int_mul_pi]
  have h2 : |Real.sin (Real.pi * n * θ)| = |Real.sin (Real.pi * n * tF p v j)| := by
    rw [hθ, show Real.pi * n * (⌊θ⌋ + tF p v j) =
      Real.pi * n * tF p v j + (((n : ℤ) * ⌊θ⌋ : ℤ) : ℝ) * Real.pi by push_cast; ring,
      abs_sin_add_int_mul_pi]
  have hspos : 0 ≤ Real.sin (Real.pi * tF p v j) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  unfold dF
  split_ifs with h
  · exact ⟨by rw [h1, abs_of_nonneg hspos], h2⟩
  · refine ⟨?_, ?_⟩
    · rw [h1, abs_of_nonneg hspos, show Real.pi * (1 - tF p v j) = Real.pi - Real.pi * tF p v j by
        ring, Real.sin_pi_sub]
    · rw [h2, show Real.pi * n * (1 - tF p v j) = n * Real.pi - Real.pi * n * tF p v j by ring,
        Real.sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- For `v ∈ [0,1/2]` at linear distance `> g/n` from `j/p` (`j < p`), the circular distance
is at least `g/n`. -/
lemma dF_ge (n g p : ℕ) (v : ℝ) (j : ℕ) (hjp : j < p) (hv : v ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hfar : (g : ℝ) / n < |(j : ℝ) / p - v|) (hgp : 2 * g * p < n) :
    (g : ℝ) / n ≤ dF p v j := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hgpR : 2 * (g : ℝ) * p < n := by exact_mod_cast hgp
  have hjp' : (j : ℝ) + 1 ≤ p := by exact_mod_cast hjp
  have hgn : (g : ℝ) / n < 1 / (2 * p) := by
    rw [div_lt_div_iff₀ hnpos (by positivity)]; linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hgn2 : (g : ℝ) / n < 1 / 2 := by
    have : 1 / (2 * (p : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hgn3 : 2 * ((g : ℝ) / n) < 1 / p := by
    have : 2 * (1 / (2 * (p : ℝ))) = 1 / p := by field_simp
    linarith
  obtain ⟨hv0, hv1⟩ := hv
  set θ := (j : ℝ) / p - v with hθ
  have hjp1 : (j : ℝ) / p ≤ 1 - 1 / p := by
    rw [div_le_iff₀ hpR]; field_simp; linarith
  have hj0 : 0 ≤ (j : ℝ) / p := by positivity
  unfold dF tF
  rw [← hθ]
  rcases le_or_gt 0 θ with h0 | h0
  · have hθ1 : θ < 1 := by
      have : 0 < 1 / (p : ℝ) := by positivity
      linarith
    rw [Int.fract_eq_self.mpr ⟨h0, hθ1⟩]
    rw [abs_of_nonneg h0] at hfar
    split_ifs with h
    · exact hfar.le
    · linarith
  · have hfl : ⌊θ⌋ = -1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hfr : Int.fract θ = θ + 1 := by
      rw [← Int.self_sub_floor, hfl]; push_cast; ring
    rw [hfr]
    rw [abs_of_neg h0] at hfar
    split_ifs with h
    · linarith
    · linarith

/-- Per-frequency leakage bound of part 1: `|µ̃_{k,j}(v)| ≤ |b_j| (π/2) A_{(2r+1)g}`,
and the rank is at most `⌊(n − 2g − 1)/(4g)⌋`. -/
lemma part1_term (μk : ℕ → ℝ) (n g p k : ℕ) (v : ℝ) (j : ℕ) (hg : 1 ≤ g) (hp : 1 ≤ p)
    (hgp : 2 * g * p < n) (hd : (g : ℝ) / n ≤ dF p v j) :
    ‖muTildeJ μk p n k j v‖ ≤
        ‖fourierCoeff μk p j‖ * (Real.pi / 2) * Aj ((2 * rF n g p v j + 1) * g) ∧
      rF n g p v j ≤ (n - 2 * g - 1) / (4 * g) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hn1 : 1 ≤ n := by nlinarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hgpR : 2 * (g : ℝ) * p < n := by exact_mod_cast hgp
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set d := dF p v j with hdd
  set r := rF n g p v j with hrr
  have hdpos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hdhalf : d ≤ 1 / 2 := dF_le_half p v j
  have hx0 : 0 ≤ (d - (g : ℝ) / n) * p := mul_nonneg (by linarith) hpR.le
  have hr1 : (r : ℝ) ≤ (d - (g : ℝ) / n) * p := Nat.floor_le hx0
  -- `n d ≥ (2r+1) g`
  have hnd : ((2 * r + 1) * g : ℕ) ≤ n * d := by
    push_cast
    have h1 : (r : ℝ) / p ≤ d - (g : ℝ) / n := by rw [div_le_iff₀ hpR]; linarith
    have h2 : 2 * (g : ℝ) * r / n ≤ (r : ℝ) / p := by
      rw [div_le_div_iff₀ hnpos hpR]
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have h3 : (g : ℝ) / n + 2 * g * r / n ≤ d := by linarith
    have h4 : ((2 * (r : ℝ) + 1) * g) / n ≤ d := by
      have : ((2 * (r : ℝ) + 1) * g) / n = (g : ℝ) / n + 2 * g * r / n := by ring
      linarith
    rw [div_le_iff₀ hnpos] at h4
    linarith
  -- rank bound
  have hrank : r ≤ (n - 2 * g - 1) / (4 * g) := by
    have h1 : (r : ℝ) * n ≤ p * (n / 2 - g) := by
      have : (r : ℝ) ≤ (1 / 2 - (g : ℝ) / n) * p := by
        refine hr1.trans ?_; gcongr
      have e : (1 / 2 - (g : ℝ) / n) * p * n = p * (n / 2 - g) := by field_simp
      nlinarith
    have h2 : 4 * (g : ℝ) * r < n - 2 * g := by
      have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hn2g : 0 < (n : ℝ) - 2 * g := by nlinarith
      have : 4 * (g : ℝ) * r * n < (n - 2 * g) * n := by nlinarith
      exact lt_of_mul_lt_mul_right this hnpos.le
    have h3 : 4 * g * r + 2 * g < n := by exact_mod_cast (show (4 * g * r + 2 * g : ℝ) < n by linarith)
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : r * (4 * g) = 4 * g * r := by ring
    omega
  refine ⟨?_, hrank⟩
  -- the bound on the component
  obtain ⟨hs1, hs2⟩ := sin_dF p n v j
  have hmul := norm_muTildeJ_mul μk p n k j v hn1
  rw [hs1, hs2] at hmul
  have hsin : 2 * d ≤ Real.sin (Real.pi * d) := by
    have := Real.mul_le_sin (x := Real.pi * d) (by positivity) (by nlinarith [Real.pi_pos])
    rw [show 2 / Real.pi * (Real.pi * d) = 2 * d by field_simp] at this
    exact this
  have hJ : 1 ≤ (2 * r + 1) * g := by nlinarith
  have hA := sinc_le_Aj ((2 * r + 1) * g) hJ (n * d) hnd
  have hspos : 0 < Real.sin (Real.pi * d) := by linarith
  have hb0 := norm_nonneg (fourierCoeff μk p j)
  have hnd0 : 0 < (n : ℝ) * d := by positivity
  -- ‖µ̃‖ = ‖b‖ |sin(π n d)| / (n sin(π d))
  have heq : ‖muTildeJ μk p n k j v‖ =
      ‖fourierCoeff μk p j‖ * |Real.sin (Real.pi * n * d)| / (n * Real.sin (Real.pi * d)) := by
    rw [eq_div_iff (by positivity)]; exact hmul
  rw [heq, div_le_iff₀ (by positivity)]
  have hsa : |Real.sin (Real.pi * n * d)| ≤ Aj ((2 * r + 1) * g) * (Real.pi * (n * d)) := by
    rw [div_le_iff₀ (by positivity)] at hA
    rw [show Real.pi * n * d = Real.pi * (n * d) by ring]; exact hA
  have hAnn : 0 ≤ Aj ((2 * r + 1) * g) := Aj_nonneg _ hJ
  calc ‖fourierCoeff μk p j‖ * |Real.sin (Real.pi * n * d)|
      ≤ ‖fourierCoeff μk p j‖ * (Aj ((2 * r + 1) * g) * (Real.pi * (n * d))) := by gcongr
    _ = ‖fourierCoeff μk p j‖ * (Real.pi / 2) * Aj ((2 * r + 1) * g) * (n * (2 * d)) := by ring
    _ ≤ ‖fourierCoeff μk p j‖ * (Real.pi / 2) * Aj ((2 * r + 1) * g) *
          (n * Real.sin (Real.pi * d)) := by gcongr

/-- Injectivity of `(side, rank)` on frequencies at circular distance `≥ g/n`. -/
lemma side_rank_inj (n g p : ℕ) (v : ℝ) (j1 j2 : ℕ) (hj1 : j1 < p) (hj2 : j2 < p)
    (hd1 : (g : ℝ) / n ≤ dF p v j1) (hd2 : (g : ℝ) / n ≤ dF p v j2)
    (hs : sF p v j1 = sF p v j2) (hr : rF n g p v j1 = rF n g p v j2) : j1 = j2 := by
  by_contra hne
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  -- `p (t₁ − t₂)` is a nonzero integer
  set θ1 := (j1 : ℝ) / p - v
  set θ2 := (j2 : ℝ) / p - v
  have e1 : tF p v j1 = θ1 - ⌊θ1⌋ := (Int.self_sub_floor _).symm
  have e2 : tF p v j2 = θ2 - ⌊θ2⌋ := (Int.self_sub_floor _).symm
  have e3 : (θ1 - θ2) * p = (j1 : ℝ) - j2 := by simp only [θ1, θ2]; field_simp; ring
  clear_value θ1 θ2
  have ht : tF p v j1 - tF p v j2 = ((j1 : ℤ) - j2 - (⌊θ1⌋ - ⌊θ2⌋) * p : ℤ) / p := by
    rw [e1, e2, eq_div_iff hpR.ne']; push_cast
    linear_combination e3
  have hN : ((j1 : ℤ) - j2 - (⌊θ1⌋ - ⌊θ2⌋) * p : ℤ) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ (j1 : ℤ) - j2 := ⟨⌊θ1⌋ - ⌊θ2⌋, by linarith⟩
    have hlt : |(j1 : ℤ) - j2| < p := by rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hdvd hlt
    omega
  have hN1 : (1 : ℝ) ≤ |(((j1 : ℤ) - j2 - (⌊θ1⌋ - ⌊θ2⌋) * p : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |((j1 : ℤ) - j2 - (⌊θ1⌋ - ⌊θ2⌋) * p : ℤ)| := Int.one_le_abs hN
    exact_mod_cast this
  have htdiff : 1 / (p : ℝ) ≤ |tF p v j1 - tF p v j2| := by
    rw [ht, abs_div, abs_of_pos hpR]; gcongr
  have hddiff : 1 / (p : ℝ) ≤ |dF p v j1 - dF p v j2| := by
    unfold sF at hs
    unfold dF
    by_cases h1 : tF p v j1 ≤ 1 / 2
    · have h2 : tF p v j2 ≤ 1 / 2 := (decide_eq_decide.mp hs).mp h1
      rw [if_pos h1, if_pos h2]; exact htdiff
    · have h2 : ¬ tF p v j2 ≤ 1 / 2 := fun h => h1 ((decide_eq_decide.mp hs).mpr h)
      rw [if_neg h1, if_neg h2, show 1 - tF p v j1 - (1 - tF p v j2) =
        -(tF p v j1 - tF p v j2) by ring, abs_neg]; exact htdiff
  have hx1 : 0 ≤ (dF p v j1 - (g : ℝ) / n) * p := mul_nonneg (by linarith) hpR.le
  have hx2 : 0 ≤ (dF p v j2 - (g : ℝ) / n) * p := mul_nonneg (by linarith) hpR.le
  have a1 := Nat.floor_le hx1
  have a2 := Nat.lt_floor_add_one ((dF p v j1 - (g : ℝ) / n) * p)
  have a3 := Nat.floor_le hx2
  have a4 := Nat.lt_floor_add_one ((dF p v j2 - (g : ℝ) / n) * p)
  unfold rF at hr
  rw [hr] at a1 a2
  have : |(dF p v j1 - (g : ℝ) / n) * p - (dF p v j2 - (g : ℝ) / n) * p| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  rw [show (dF p v j1 - (g : ℝ) / n) * p - (dF p v j2 - (g : ℝ) / n) * p =
    (dF p v j1 - dF p v j2) * p by ring, abs_mul, abs_of_pos hpR] at this
  rw [div_le_iff₀ hpR] at hddiff
  linarith

/-- **Part 1 of Lemma 2.** -/
lemma lemma2_part1 (μk : ℕ → ℝ) (p n g k : ℕ) (hper : IsMinPeriod μk p)
    (hA3 : Assumption3Arm n g p) :
    ∀ v ∈ nbhdVbar μk p n g,
      ‖∑ j ∈ range p, muTildeJ μk p n k j v‖ ≤ Real.pi * bigB μk p * U1 n g := by
  intro v hv
  have hp1 : 1 ≤ p := hper.1
  have hg2 : 2 ≤ g := hA3.1
  have hgp := two_g_p_lt n g p hA3
  obtain ⟨hv0, hvV⟩ := hv
  set B := bigB μk p
  have hB0 : 0 ≤ B := bigB_nonneg μk p
  set R := (n - 2 * g - 1) / (4 * g)
  set S := presentSet μk p
  -- present frequencies are far from `v`
  have hfar : ∀ j ∈ S, (g : ℝ) / n ≤ dF p v j := by
    intro j hj
    have hjp : j < p := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    apply dF_ge n g p v j hjp hv0 _ hgp
    by_contra hle
    push_neg at hle
    apply hvV
    refine ⟨hv0, ?_⟩
    simp only [Set.mem_iUnion]
    refine ⟨j, hj, ?_⟩
    rw [abs_le] at hle
    constructor <;> linarith [hle.1, hle.2]
  have hterm : ∀ j ∈ S, ‖muTildeJ μk p n k j v‖ ≤ B * (Real.pi / 2) * Aj ((2 * rF n g p v j + 1) * g) := by
    intro j hj
    have h := (part1_term μk n g p k v j (by omega) hp1 hgp (hfar j hj)).1
    refine h.trans ?_
    have hJ : 1 ≤ (2 * rF n g p v j + 1) * g := by nlinarith
    have := Aj_nonneg _ hJ
    gcongr
    exact norm_coeff_le_bigB μk p j hj
  have hsplit : ∑ j ∈ range p, ‖muTildeJ μk p n k j v‖ = ∑ j ∈ S, ‖muTildeJ μk p n k j v‖ := by
    simp only [S, presentSet]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · rfl
    · push_neg at h; rw [muTildeJ_eq_zero μk p n k j v h, norm_zero]
  set φ : ℕ → Bool × ℕ := fun j => (sF p v j, rF n g p v j)
  set c : Bool × ℕ → ℝ := fun x => B * (Real.pi / 2) * Aj ((2 * x.2 + 1) * g)
  have hinj : Set.InjOn φ S := by
    intro j1 hj1 j2 hj2 h
    simp only [φ, Prod.mk.injEq] at h
    exact side_rank_inj n g p v j1 j2 (Finset.mem_range.mp (Finset.mem_filter.mp hj1).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj2).1) (hfar j1 hj1) (hfar j2 hj2) h.1 h.2
  have himg : S.image φ ⊆ (univ : Finset Bool) ×ˢ range (R + 1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range, φ]
    have := (part1_term μk n g p k v j (by omega) hp1 hgp (hfar j hj)).2
    omega
  have hcnn : ∀ x ∈ (univ : Finset Bool) ×ˢ range (R + 1), 0 ≤ c x := by
    intro x _
    have hJ : 1 ≤ (2 * x.2 + 1) * g := by nlinarith
    exact mul_nonneg (mul_nonneg hB0 (by positivity)) (Aj_nonneg _ hJ)
  calc ‖∑ j ∈ range p, muTildeJ μk p n k j v‖
      ≤ ∑ j ∈ range p, ‖muTildeJ μk p n k j v‖ := norm_sum_le _ _
    _ = ∑ j ∈ S, ‖muTildeJ μk p n k j v‖ := hsplit
    _ ≤ ∑ j ∈ S, c (φ j) := Finset.sum_le_sum hterm
    _ = ∑ x ∈ S.image φ, c x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ (univ : Finset Bool) ×ˢ range (R + 1), c x :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun x hx _ => hcnn x hx)
    _ = Real.pi * B * U1 n g := by
        rw [Finset.sum_product]
        simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, U1,
          ← Finset.mul_sum]
        push_cast; ring

end PeriodicMAB.Upper.LeakAux

open PeriodicMAB.Upper PeriodicMAB.Upper.LeakAux

theorem solution (μk : ℕ → ℝ) (p n g k : ℕ) (hper : IsMinPeriod μk p)
    (hA3 : Assumption3Arm n g p) :
    (∀ v ∈ nbhdVbar μk p n g,
      ‖∑ j ∈ range p, muTildeJ μk p n k j v‖ ≤ Real.pi * bigB μk p * U1 n g) ∧
    (∀ v ∈ nbhdV μk p n g,
      ‖∑ j ∈ (range p).filter (fun j : ℕ => (g : ℝ) / n ≤ |(j : ℝ) / p - v|), muTildeJ μk p n k j v‖ ≤
        Real.pi * bigB μk p * U2 n g) ∧
    Real.pi * bigB μk p * U2 n g ≤ Real.pi * bigB μk p * U1 n g := by
  refine ⟨lemma2_part1 μk p n g k hper hA3, lemma2_part2 μk p n g k hper hA3, ?_⟩
  have hg : 1 ≤ g := by have := hA3.1; omega
  have := U2_le_U1 n g hg
  have := bigB_nonneg μk p
  have := Real.pi_pos
  gcongr
