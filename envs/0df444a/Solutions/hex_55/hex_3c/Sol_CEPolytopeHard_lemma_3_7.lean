-- Prove2me | solution 1 for CEPolytopeHard.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:26:25.497161+00:00
-- url     : https://prove2.me/submissions/8ad73fce-e641-4452-8467-26f73b29d205

import Mathlib
import Definitions.hex_39.hex_db.Def_CEPolytopeHard_IsStochastic
import Definitions.hex_53.hex_50.Def_CEPolytopeHard_geo
import Definitions.hex_1c.hex_c4.Def_CEPolytopeHard_hEnt
set_option autoImplicit false
namespace GeoA
open CEPolytopeHard Matrix
variable {k : ℕ}
theorem det_ne {P : Matrix (Fin k) (Fin k) ℝ} (hP : IsStochastic P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (1 - c • P).det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hrow := hP.2 i
  have hsplit : ∑ j ∈ Finset.univ.erase i, P i j = 1 - P i i := by
    rw [← hrow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  have hoff : ∀ j ∈ Finset.univ.erase i, ‖(1 - c • P) i j‖ = c * P i j := by
    intro j hj
    have hji : i ≠ j := fun h => (Finset.mem_erase.1 hj).1 h.symm
    simp [Matrix.sub_apply, hji, Real.norm_eq_abs, abs_of_nonneg hc0, abs_of_nonneg (hP.1 i j)]
  rw [Finset.sum_congr rfl hoff, ← Finset.mul_sum, hsplit]
  have hPii : P i i ≤ 1 := by
    rw [← hrow]; exact Finset.single_le_sum (fun j _ => hP.1 i j) (Finset.mem_univ i)
  have hd : (1 - c • P) i i = 1 - c * P i i := by simp [Matrix.sub_apply]
  rw [hd, Real.norm_eq_abs, abs_of_pos (by nlinarith [hP.1 i i])]
  nlinarith [hP.1 i i]
theorem inv_nonneg_apply {P : Matrix (Fin k) (Fin k) ℝ} (hP : IsStochastic P) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (i j : Fin k) : 0 ≤ (1 - c • P)⁻¹ i j := by
  set A := (1 - c • P) with hA
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 (det_ne hP hc0 hc1)
  set w : Fin k → ℝ := Pi.single j 1 with hw
  set u := A⁻¹ *ᵥ w with hu
  have hwn : ∀ a, 0 ≤ w a := by intro a; by_cases h : a = j <;> simp [hw, Pi.single_apply, h]
  have hAu : A *ᵥ u = w := by rw [hu, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hfix : ∀ a, u a = w a + c * ∑ b, P a b * u b := by
    intro a
    have := congrFun hAu a
    simp only [hA, mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    rw [Finset.mul_sum]
    have h3 : ∑ x, c * P a x * u x = ∑ i, c * (P a i * u i) := Finset.sum_congr rfl fun _ _ => by ring
    linarith
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨a0, -, hmin⟩ := Finset.exists_min_image Finset.univ u hne
  have h1 : c * u a0 ≤ c * ∑ b, P a0 b * u b := by
    apply mul_le_mul_of_nonneg_left _ hc0
    calc u a0 = ∑ b, P a0 b * u a0 := by rw [← Finset.sum_mul, hP.2 a0, one_mul]
      _ ≤ ∑ b, P a0 b * u b := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hmin b (Finset.mem_univ b)) (hP.1 a0 b)
  have h2 : 0 ≤ u a0 := by have := hfix a0; have := hwn a0; nlinarith
  have hui : 0 ≤ u i := le_trans h2 (hmin i (Finset.mem_univ i))
  have : u i = A⁻¹ i j := by
    simp [hu, hw, mulVec, dotProduct, Pi.single_apply]
  rw [← this]; exact hui
theorem geo_basic' {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsUnit (1 - (1 - t) • P) ∧
    geo P t * (1 - (1 - t) • P) = t • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    (1 - (1 - t) • P) * geo P t = t • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    geo P t * P = P * geo P t ∧
    IsStochastic (geo P t) ∧
    (∀ μ : Fin k → ℝ, IsStationary P μ → IsStationary (geo P t) μ) ∧
    geo P 1 = 1 := by
  set A := (1 - (1 - t) • P) with hA
  have hc0 : 0 ≤ 1 - t := by linarith
  have hc1 : 1 - t < 1 := by linarith
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 (det_ne hP hc0 hc1)
  have hunit : IsUnit A := (isUnit_iff_isUnit_det A).2 hdet
  have hl : geo P t * A = t • 1 := by
    simp only [geo]; rw [← hA, smul_mul_assoc, nonsing_inv_mul _ hdet]
  have hr : A * geo P t = t • 1 := by
    simp only [geo]; rw [← hA, mul_smul_comm, mul_nonsing_inv _ hdet]
  have hcommA : A * P = P * A := by
    simp only [hA, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have hcomm : geo P t * P = P * geo P t := by
    have hinv : A⁻¹ * P = P * A⁻¹ := by
      calc A⁻¹ * P = A⁻¹ * P * (A * A⁻¹) := by rw [mul_nonsing_inv _ hdet, mul_one]
        _ = A⁻¹ * (A * P) * A⁻¹ := by rw [hcommA]; simp only [Matrix.mul_assoc]
        _ = P * A⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, one_mul]
    simp only [geo]; rw [← hA, smul_mul_assoc, mul_smul_comm, hinv]
  have hrowA : ∀ i, ∑ j, A i j = t := by
    intro i
    simp only [hA, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum, hP.2 i]
    ring
  have hstoch : IsStochastic (geo P t) := by
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [geo, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg ht0.le (inv_nonneg_apply hP hc0 hc1 i j)
    · have h := congrFun (congrFun hl i)
      have hsum : ∑ j, (geo P t * A) i j = t := by
        rw [hl]; simp [Matrix.smul_apply, Matrix.one_apply]
      have : ∑ j, (geo P t * A) i j = t * ∑ j, geo P t i j := by
        simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hrowA]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this] at hsum
      have := mul_left_cancel₀ ht0.ne' (hsum.trans (mul_one t).symm)
      exact this
  refine ⟨hunit, hl, hr, hcomm, hstoch, ?_, ?_⟩
  · intro μ hμ
    refine ⟨hμ.1, hμ.2.1, fun j => ?_⟩
    have hμA : ∀ b, ∑ a, μ a * A a b = t * μ b := by
      intro b
      simp only [hA, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have : ∑ a, μ a * ((1 - t) * P a b) = (1 - t) * μ b := by
        rw [← hμ.2.2 b, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [this]; ring
    have key : ∑ b, (∑ a, μ a * A a b) * geo P t b j = t * μ j := by
      have : ∑ b, (∑ a, μ a * A a b) * geo P t b j = ∑ a, μ a * (A * geo P t) a j := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [this, hr]; simp [Matrix.smul_apply, Matrix.one_apply]; ring
    simp only [hμA] at key
    have : t * ∑ i, μ i * geo P t i j = t * μ j := by
      rw [← key, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    exact mul_left_cancel₀ ht0.ne' this
  · simp [geo]
theorem geo_resolvent {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (t s : ℝ)
    (ht0 : 0 < t) (hts : t ≤ s) (hs1 : s ≤ 1) :
    geo P t = ((t / s) • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 - t / s) • (P * geo P t)) * geo P s := by
  have hs0 : 0 < s := lt_of_lt_of_le ht0 hts
  obtain ⟨-, hlt, -, hct, -⟩ := geo_basic' P hP t ht0 (hts.trans hs1)
  obtain ⟨-, -, hrs, -⟩ := geo_basic' P hP s hs0 hs1
  have hAs : (1 - (1 - s) • P) = (1 - (1 - t) • P) + (s - t) • P := by
    rw [show (1 - s) = (1 - t) - (s - t) by ring, sub_smul]; abel
  have h1 : geo P t * (1 - (1 - s) • P) = t • 1 + (s - t) • (P * geo P t) := by
    rw [hAs, Matrix.mul_add, hlt, mul_smul_comm, hct]
  calc geo P t = geo P t * (s⁻¹ • ((1 - (1 - s) • P) * geo P s)) := by
        rw [hrs, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, Matrix.mul_one]
    _ = s⁻¹ • ((geo P t * (1 - (1 - s) • P)) * geo P s) := by
        rw [mul_smul_comm, Matrix.mul_assoc]
    _ = _ := by
        rw [h1, ← smul_mul_assoc]
        congr 1
        rw [smul_add, smul_smul, smul_smul]
        congr 2 <;> field_simp
theorem lemma_3_7' {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (μ : Fin k → ℝ)
    (hμ : IsStationary P μ) (t s : ℝ) (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 1) :
    hEnt P μ s ≤ hEnt P μ t := by
  have hs0 : 0 < s := lt_of_lt_of_le ht hts
  obtain ⟨-, -, -, -, hstt, hstatt, -⟩ := geo_basic' P hP t ht (hts.trans hs)
  obtain ⟨-, -, -, -, hsts, -, -⟩ := geo_basic' P hP s hs0 hs
  set K : Matrix (Fin k) (Fin k) ℝ := (t / s) • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 - t / s) • (P * geo P t) with hK
  have hres := geo_resolvent P hP t s ht hts hs
  have hts' : t / s ≤ 1 := (div_le_one hs0).2 hts
  have htsn : 0 ≤ t / s := div_nonneg ht.le hs0.le
  have hPPt : ∀ i j, 0 ≤ (P * geo P t) i j := fun i j => by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun b _ => mul_nonneg (hP.1 i b) (hstt.1 b j)
  have hPPtrow : ∀ i, ∑ j, (P * geo P t) i j = 1 := by
    intro i; simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hstt.2, mul_one, hP.2 i]
  have hKn : ∀ i j, 0 ≤ K i j := by
    intro i j
    simp only [hK, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have := hPPt i j
    split_ifs <;> nlinarith
  have hKrow : ∀ i, ∑ j, K i j = 1 := by
    intro i
    simp only [hK, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum, hPPtrow i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hKstat : ∀ j, ∑ i, μ i * K i j = μ j := by
    intro j
    have hPP : ∑ i, μ i * (P * geo P t) i j = μ j := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ b, ∑ i, μ i * (P i b * geo P t b j) = ∑ b, (∑ i, μ i * P i b) * geo P t b j := by
            refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = μ j := by simp only [hμ.2.2]; exact hstatt μ hμ |>.2.2 j
    simp only [hK, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have : ∑ i, μ i * ((1 - t / s) * (P * geo P t) i j) = (1 - t / s) * μ j := by
      rw [← hPP, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have hPt : ∀ i a, geo P t i a = ∑ j, K i j * geo P s j a := by
    intro i a; conv_lhs => rw [hres]
    rfl
  unfold hEnt
  calc ∑ i, μ i * ∑ j, Real.negMulLog (geo P s i j)
      = ∑ j, (∑ i, μ i * K i j) * ∑ a, Real.negMulLog (geo P s j a) := by
        simp only [hKstat]
    _ = ∑ i, μ i * ∑ a, ∑ j, K i j • Real.negMulLog (geo P s j a) := by
        symm
        calc ∑ i, μ i * ∑ a, ∑ j, K i j • Real.negMulLog (geo P s j a)
            = ∑ i, ∑ j, μ i * K i j * ∑ a, Real.negMulLog (geo P s j a) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ => by rw [smul_eq_mul]; ring
          _ = ∑ j, (∑ i, μ i * K i j) * ∑ a, Real.negMulLog (geo P s j a) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ ≤ ∑ i, μ i * ∑ a, Real.negMulLog (∑ j, K i j • geo P s j a) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (hμ.1 i)
        exact Real.concaveOn_negMulLog.le_map_sum (fun j _ => hKn i j) (hKrow i)
          (fun j _ => Set.mem_Ici.2 (hsts.1 j a))
    _ = ∑ i, μ i * ∑ j, Real.negMulLog (geo P t i j) := by
        simp only [smul_eq_mul, ← hPt]
end GeoA
open CEPolytopeHard in
theorem solution {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (hP : IsStochastic P) (μ : Fin k → ℝ)
    (hμ : IsStationary P μ) (t s : ℝ) (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 1) :
    hEnt P μ s ≤ hEnt P μ t := GeoA.lemma_3_7' P hP μ hμ t s ht hts hs
