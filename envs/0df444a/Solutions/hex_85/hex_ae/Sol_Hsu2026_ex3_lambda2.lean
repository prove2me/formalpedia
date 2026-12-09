-- Prove2me | solution 1 for Hsu2026.ex3_lambda2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:56:36.859817+00:00
-- url     : https://prove2.me/submissions/c67c288b-edb4-46dd-a73e-1ea134de6f83

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

lemma ex3_prod (u v : ℝ) : ex3Mat u * ex3Mat v =
      !![9 / 10, v / 10, (1 - v) / 10;
         9 / 100, 9 / 10 + (1 - u + u * v) / 100, u * (1 - v) / 100;
         9 / 100, 9 / 10 + v / 100, (1 - v) / 100] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex3Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma overlap_ge (p q : Fin 3 → ℝ) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (c : ℝ) (h0 : c ≤ p 0) (h1 : c ≤ q 0) : c ≤ overlap p q := by
  unfold overlap
  rw [Fin.sum_univ_three]
  have := le_min (hp 1) (hq 1)
  have := le_min (hp 2) (hq 2)
  have := le_min h0 h1
  linarith

lemma ex3_stoch (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : IsStochastic (ex3Mat u) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ex3Mat] <;> linarith
  · fin_cases i <;> simp [ex3Mat, Fin.sum_univ_three] <;> ring

lemma phi_range (μ : Fin 3 → ℝ) (hμ : IsProbRow μ) :
    0 ≤ μ 2 * (1 - μ 1) ∧ μ 2 * (1 - μ 1) ≤ 1 := by
  obtain ⟨hnn, hs⟩ := hμ
  simp only [Fin.sum_univ_three] at hs
  have := hnn 0; have := hnn 1; have := hnn 2
  constructor <;> nlinarith

lemma T_prob (μ : Fin 3 → ℝ) (hμ : IsProbRow μ) : IsProbRow (chainMap ex3Chain μ) := by
  have hr := phi_range μ hμ
  obtain ⟨hnn, hs⟩ := hμ
  have hst := ex3_stoch _ hr.1 hr.2
  refine ⟨fun j => ?_, ?_⟩
  · unfold chainMap ex3Chain
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hnn i) (hst.1 i j)
  · unfold chainMap ex3Chain
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hst.2, mul_one, hs]

lemma prodSeq_two (μ : Fin 3 → ℝ) :
    prodSeq ex3Chain 2 μ = ex3Chain μ * ex3Chain (chainMap ex3Chain μ) := by
  simp [prodSeq, List.ofFn_succ]

noncomputable def lF (y z : ℝ) : ℝ := y * (1 - z * (1 - y)) * (y * (1 - z * (1 - y) / 10) + 9 / 10 * z)

lemma lF_diff (y z y' z' : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y + z ≤ 1)
    (hy' : 0 ≤ y') (hz' : 0 ≤ z') (hyz' : y' + z' ≤ 1) :
    |lF y z - lF y' z'| ≤ 21 / 10 * |y - y'| + 11 / 10 * |z - z'| := by
  have hy1 : y ≤ 1 := by linarith
  have hz1 : z ≤ 1 := by linarith
  have hy1' : y' ≤ 1 := by linarith
  have hz1' : z' ≤ 1 := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = z * (1 - y) := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = z' * (1 - y') := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = y * (1 - u / 10) + 9 / 10 * z := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ mul_nonneg hz (by linarith)
  have hu1 : u ≤ 1 := hu ▸ mul_le_one₀ hz1 (by linarith) (by linarith)
  have hu0' : 0 ≤ u' := hu' ▸ mul_nonneg hz' (by linarith)
  have hu1' : u' ≤ 1 := hu' ▸ mul_le_one₀ hz1' (by linarith) (by linarith)
  have hc0 : 0 ≤ c := hc ▸ add_nonneg (mul_nonneg hy (by linarith)) (by positivity)
  have hc1 : c ≤ 1 := by
    have : y * (1 - u / 10) ≤ y := mul_le_of_le_one_right hy (by linarith)
    rw [hc]; linarith
  have hid : lF y z - lF y' z' =
      (y - y') * ((1 - u) * c + y' * z' * c + y' * (1 - u') * (1 - u / 10) +
          y' * (1 - u') * (y' * z' / 10)) +
      (z - z') * (-(y' * (1 - y) * c) + y' * (1 - u') * (9 / 10 - y' * (1 - y) / 10)) := by
    simp only [lF]; rw [hc, hu, hu']; ring
  rw [hid]
  -- bounds on the s-coefficient
  have a1 : 0 ≤ (1 - u) * c := mul_nonneg (by linarith) hc0
  have a1' : (1 - u) * c ≤ 1 := mul_le_one₀ (by linarith) hc0 hc1
  have yz1 : y' * z' ≤ z' := mul_le_of_le_one_left hz' hy1'
  have yz0 : 0 ≤ y' * z' := mul_nonneg hy' hz'
  have a2 : 0 ≤ y' * z' * c := mul_nonneg yz0 hc0
  have a2' : y' * z' * c ≤ z' := by
    have := mul_le_mul yz1 hc1 hc0 hz'; linarith
  have yg0 : 0 ≤ y' * (1 - u') := mul_nonneg hy' (by linarith)
  have yg1 : y' * (1 - u') ≤ y' := mul_le_of_le_one_right hy' (by linarith)
  have a3 : 0 ≤ y' * (1 - u') * (1 - u / 10) := mul_nonneg yg0 (by linarith)
  have a3' : y' * (1 - u') * (1 - u / 10) ≤ y' := by
    have := mul_le_mul yg1 (show 1 - u / 10 ≤ 1 by linarith) (by linarith) hy'; linarith
  have a4 : 0 ≤ y' * (1 - u') * (y' * z' / 10) := mul_nonneg yg0 (by positivity)
  have a4' : y' * (1 - u') * (y' * z' / 10) ≤ 1 / 10 := by
    have := mul_le_mul (yg1.trans hy1') (show y' * z' / 10 ≤ 1 / 10 by linarith) (by positivity)
      zero_le_one
    linarith
  -- bounds on the t-coefficient
  have yy0 : 0 ≤ y' * (1 - y) := mul_nonneg hy' (by linarith)
  have yy1 : y' * (1 - y) ≤ 1 := mul_le_one₀ hy1' (by linarith) (by linarith)
  have b1 : 0 ≤ y' * (1 - y) * c := mul_nonneg yy0 hc0
  have b1' : y' * (1 - y) * c ≤ 1 := mul_le_one₀ yy1 hc0 hc1
  have b2 : 0 ≤ y' * (1 - u') * (9 / 10 - y' * (1 - y) / 10) := mul_nonneg yg0 (by linarith)
  have b2' : y' * (1 - u') * (9 / 10 - y' * (1 - y) / 10) ≤ 1 :=
    mul_le_one₀ (yg1.trans hy1') (by linarith) (by linarith)
  set A := (1 - u) * c + y' * z' * c + y' * (1 - u') * (1 - u / 10) +
          y' * (1 - u') * (y' * z' / 10) with hA
  set B := -(y' * (1 - y) * c) + y' * (1 - u') * (9 / 10 - y' * (1 - y) / 10) with hB
  have hA0 : 0 ≤ A := by linarith
  have hA1 : A ≤ 21 / 10 := by linarith
  have hB1 : |B| ≤ 11 / 10 := by rw [abs_le]; constructor <;> linarith
  calc |(y - y') * A + (z - z') * B| ≤ |y - y'| * A + |z - z'| * |B| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hA0]
    _ ≤ |y - y'| * (21 / 10) + |z - z'| * (11 / 10) := by
        gcongr
    _ = 21 / 10 * |y - y'| + 11 / 10 * |z - z'| := by ring

lemma lV_eq (μ : Fin 3 → ℝ) (hμ : IsProbRow μ) :
    (chainMap ex3Chain μ) 2 * (1 - (chainMap ex3Chain μ) 1) = lF (μ 1) (μ 2) / 10 := by
  have hs := hμ.2
  simp only [Fin.sum_univ_three] at hs
  have h0 : μ 0 = 1 - μ 1 - μ 2 := by linarith
  simp only [chainMap, ex3Chain, ex3Mat, Matrix.vecMul, dotProduct, Fin.sum_univ_three, lF]
  simp
  rw [h0]
  ring

lemma lrow (u v u' v' : ℝ) (P Q M : ℝ) (hP : |v - v'| ≤ P) (hQ : |u * (1 - v) - u' * (1 - v')| ≤ Q)
    (m1 : P / 5 ≤ M) (m2 : Q / 50 ≤ M) (i : Fin 3) :
    l1norm ((ex3Mat u * ex3Mat v) i - (ex3Mat u' * ex3Mat v') i) ≤ M := by
  rw [ex3_prod, ex3_prod]
  have hP0 : 0 ≤ P := (abs_nonneg _).trans hP
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans hQ
  obtain ⟨p1, p2⟩ := abs_le.1 hP
  obtain ⟨q1, q2⟩ := abs_le.1 hQ
  fin_cases i <;> simp [l1norm, Fin.sum_univ_three]
  · have a1 : |v / 10 - v' / 10| ≤ P / 10 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |(1 - v) / 10 - (1 - v') / 10| ≤ P / 10 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  · have a1 : |(1 - u + u * v) / 100 - (1 - u' + u' * v') / 100| ≤ Q / 100 :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have a2 : |u * (1 - v) / 100 - u' * (1 - v') / 100| ≤ Q / 100 :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith
  · have a1 : |v / 100 - v' / 100| ≤ P / 100 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |(1 - v) / 100 - (1 - v') / 100| ≤ P / 100 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith

theorem solution :
    ∀ μ ν, IsProbRow μ → IsProbRow ν →
      rowDist (prodSeq ex3Chain 2 μ) (prodSeq ex3Chain 2 ν) ≤ 11 / 250 * l1norm (μ - ν) := by
  intro μ ν hμ hν
  rw [prodSeq_two, prodSeq_two]
  simp only [ex3Chain]
  set u := μ 2 * (1 - μ 1) with hu
  set u' := ν 2 * (1 - ν 1) with hu'
  set v := (chainMap ex3Chain μ) 2 * (1 - (chainMap ex3Chain μ) 1) with hv
  set v' := (chainMap ex3Chain ν) 2 * (1 - (chainMap ex3Chain ν) 1) with hv'
  set δ := l1norm (μ - ν) with hδ
  set s := μ 1 - ν 1
  set t := μ 2 - ν 2
  have hs3 := hμ.2; have ht3 := hν.2
  simp only [Fin.sum_univ_three] at hs3 ht3
  have hδe : δ = |μ 0 - ν 0| + |s| + |t| := by
    simp only [hδ, l1norm, Fin.sum_univ_three, Pi.sub_apply]
    rfl
  have h0 : μ 0 - ν 0 = -(s + t) := by simp only [s, t]; linarith
  have hδs : 2 * |s| ≤ δ := by
    rw [hδe, h0, abs_neg]
    cases abs_cases (s + t) <;> cases abs_cases s <;> cases abs_cases t <;> linarith
  have hδt : 2 * |t| ≤ δ := by
    rw [hδe, h0, abs_neg]
    cases abs_cases (s + t) <;> cases abs_cases s <;> cases abs_cases t <;> linarith
  have hδst : |s| + |t| ≤ δ := by
    rw [hδe]; linarith [abs_nonneg (μ 0 - ν 0)]
  -- bound on v
  have hvF : |v - v'| ≤ (21 / 10 * |s| + 11 / 10 * |t|) / 10 := by
    rw [hv, hv', lV_eq μ hμ, lV_eq ν hν]
    have := lF_diff (μ 1) (μ 2) (ν 1) (ν 2) (hμ.1 1) (hμ.1 2) (by linarith [hμ.1 0])
      (hν.1 1) (hν.1 2) (by linarith [hν.1 0])
    rw [show lF (μ 1) (μ 2) / 10 - lF (ν 1) (ν 2) / 10 = (lF (μ 1) (μ 2) - lF (ν 1) (ν 2)) / 10 by
      ring, abs_div]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 10)]
    linarith
  have hvP : |v - v'| ≤ 4 / 25 * δ := by linarith
  -- bound on w
  have hr := phi_range μ hμ
  have hr' := phi_range ν hν
  have hvr := phi_range _ (T_prob μ hμ)
  have hvr' := phi_range _ (T_prob ν hν)
  have huu : |u - u'| ≤ |s| + |t| := by
    have e : u - u' = (μ 2 - ν 2) * (1 - μ 1) - ν 2 * (μ 1 - ν 1) := by simp only [hu, hu']; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hν.1 2), abs_of_nonneg (by linarith [hμ.1 0, hμ.1 2] : 0 ≤ 1 - μ 1)]
    have : ν 2 ≤ 1 := by linarith [hν.1 0, hν.1 1]
    have : 1 - μ 1 ≤ 1 := by linarith [hμ.1 1]
    nlinarith [abs_nonneg s, abs_nonneg t]
  have hw : |u * (1 - v) - u' * (1 - v')| ≤ 29 / 25 * δ := by
    have e : u * (1 - v) - u' * (1 - v') = (u - u') * (1 - v) - u' * (v - v') := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - v), abs_of_nonneg hr'.1]
    have := mul_le_mul_of_nonneg_left (show 1 - v ≤ 1 by linarith) (abs_nonneg (u - u'))
    have := mul_le_mul_of_nonneg_right hr'.2 (abs_nonneg (v - v'))
    linarith
  unfold rowDist
  apply ciSup_le
  intro i
  have hδ0 : 0 ≤ δ := by linarith [abs_nonneg s, abs_nonneg t]
  exact lrow u v u' v' _ _ _ hvP hw (by linarith) (by linarith) i
