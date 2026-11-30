-- Prove2me | solution 1 for RGGThreshold.rbh_m2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:59.327684+00:00
-- url     : https://prove2.me/submissions/9f48ef12-90c7-4e1a-aa43-296e523b2140

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf
import Theorems.hex_3a.hex_b7.Thm_RGGThreshold_rbf52_zp
import Theorems.hex_6c.hex_e7.Thm_RGGThreshold_rbt_flam
open MeasureTheory
namespace RBH
open RGGThreshold
lemma lam_symm {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    lam p H i j = lam p H j i := by
  unfold lam
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases ha : H.Adj i j
    · have hb : H.Adj j i := ha.symm
      rw [if_pos ha, if_pos hb]
    · have hb : ¬ H.Adj j i := fun h' => ha h'.symm
      rw [if_neg ha, if_neg hb]
lemma lam_self {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i : Fin n) : lam p H i i = 0 := by
  simp [lam]
lemma ip_symm {n : ℕ} (s : ℕ) (W : Fin n → Fin n → ℝ) (i j : Fin n) :
    ipUpTo s W i j = ipUpTo s W j i := by
  unfold ipUpTo
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring
lemma cA_abs_le {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : SimpleGraph (Fin n))
    (i j : Fin n) : |centredAdj p H i j| ≤ 1 := by
  unfold centredAdj
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith
lemma cA_self {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i : Fin n) :
    centredAdj p H i i = -p := by
  simp [centredAdj]
noncomputable def kap (p : ℝ) : ℝ := aCoef p / (p * (1 - p))
lemma aCoef_pos (p : ℝ) : 0 < aCoef p := by
  unfold aCoef gaussPDF
  exact ProbabilityTheory.gaussianPDFReal_pos _ _ _ one_ne_zero
lemma lam_kap {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph (Fin n))
    (i j : Fin n) :
    lam p H i j = kap p * centredAdj p H i j + (if i = j then kap p * p else 0) := by
  have h1 : (1 - p) ≠ 0 := by
    intro h; linarith
  have h0 : p ≠ 0 := hp0.ne'
  by_cases h : i = j
  · subst h
    rw [lam_self, cA_self, if_pos rfl]; ring
  · unfold lam kap centredAdj
    rw [if_neg h, if_neg h]
    split_ifs <;> field_simp <;> ring
lemma kap_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ kap p := by
  unfold kap
  have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  exact div_nonneg (aCoef_pos p).le this.le
lemma abs_lam_le_kap {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (H : SimpleGraph (Fin n))
    (i j : Fin n) : |lam p H i j| ≤ kap p * |centredAdj p H i j| := by
  by_cases h : i = j
  · subst h; rw [lam_self, abs_zero]
    exact mul_nonneg (kap_nonneg p hp0 hp1) (abs_nonneg _)
  · rw [lam_kap p hp0 hp1 H i j, if_neg h, add_zero, abs_mul,
      abs_of_nonneg (kap_nonneg p hp0 hp1)]
lemma zfacts (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) :
    1 / 4 ≤ zp p ∧ 0 < aCoef p ∧ aCoef p ≤ (zp p + 1) * p := by
  obtain ⟨h1, -, h3, -, -⟩ := rbf52_zp p hp0 hp1
  exact ⟨h1, aCoef_pos p, h3⟩
lemma kap_le (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) : kap p ≤ 3 / 2 * (zp p + 1) := by
  obtain ⟨hz, ha, hap⟩ := zfacts p hp0 hp1
  unfold kap
  have hq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  rw [div_le_iff₀ hq]
  have : (zp p + 1) * p ≤ 3 / 2 * (zp p + 1) * (p * (1 - p)) := by
    have hz1 : 0 ≤ zp p + 1 := by linarith
    have : p ≤ 3 / 2 * (p * (1 - p)) := by nlinarith
    calc (zp p + 1) * p ≤ (zp p + 1) * (3 / 2 * (p * (1 - p))) :=
          mul_le_mul_of_nonneg_left this hz1
      _ = _ := by ring
  linarith
lemma abs_lam_le {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (H : SimpleGraph (Fin n))
    (i j : Fin n) : |lam p H i j| ≤ zp p + 1 := by
  obtain ⟨hz, ha, hap⟩ := zfacts p hp0 hp1
  unfold lam
  split_ifs
  · rw [abs_zero]; linarith
  · rw [abs_of_nonneg (div_nonneg ha.le hp0.le), div_le_iff₀ hp0]; linarith
  · have h1 : 0 < 1 - p := by linarith
    rw [abs_neg, abs_of_nonneg (div_nonneg ha.le h1.le), div_le_iff₀ h1]
    nlinarith
section InEwSums
variable {K : ℝ} {n : ℕ} {p : ℝ} {H : SimpleGraph (Fin n)}
lemma sum_abs_lam (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hE : InEw K n p H) (s : Fin n) :
    ∑ i, |lam p H s i| ≤ kap p * (K * p * n) := by
  calc ∑ i, |lam p H s i| ≤ ∑ i, kap p * |centredAdj p H s i| :=
        Finset.sum_le_sum fun i _ => abs_lam_le_kap p hp0 hp1 H s i
    _ = kap p * ∑ i, |centredAdj p H s i| := by rw [Finset.mul_sum]
    _ ≤ kap p * (K * p * n) := mul_le_mul_of_nonneg_left (hE.1 s) (kap_nonneg p hp0 hp1)
lemma sum_abs_lam2 (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hE : InEw K n p H)
    (s₁ s₂ : Fin n) (h : s₁ ≠ s₂) :
    ∑ i, |lam p H s₁ i| * |lam p H s₂ i| ≤ kap p ^ 2 * (K * p ^ 2 * n) := by
  have hk := kap_nonneg p hp0 hp1
  calc ∑ i, |lam p H s₁ i| * |lam p H s₂ i|
      ≤ ∑ i, kap p ^ 2 * (|centredAdj p H s₁ i| * |centredAdj p H s₂ i|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have a1 := abs_lam_le_kap p hp0 hp1 H s₁ i
        have a2 := abs_lam_le_kap p hp0 hp1 H s₂ i
        calc |lam p H s₁ i| * |lam p H s₂ i|
            ≤ (kap p * |centredAdj p H s₁ i|) * (kap p * |centredAdj p H s₂ i|) :=
              mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = kap p ^ 2 * ∑ i, |centredAdj p H s₁ i| * |centredAdj p H s₂ i| := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hE.2.1 s₁ s₂ h) (by positivity)
lemma tail_lam (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hE : InEw K n p H) (s : ℕ)
    (s₁ : Fin n) :
    |∑ i ∈ tailSet n s, lam p H s₁ i| ≤
      kap p * (K * Real.sqrt (p * n * Real.log n) + p) := by
  have hk := kap_nonneg p hp0 hp1
  by_cases hs : s < n
  · have hsplit : ∑ i ∈ tailSet n s, lam p H s₁ i =
        kap p * ∑ i ∈ tailSet n s, centredAdj p H s₁ i +
          ∑ i ∈ tailSet n s, (if i = s₁ then kap p * p else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lam_kap p hp0 hp1 H s₁ i]
      by_cases h : s₁ = i
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h)]
    have h2 : |∑ i ∈ tailSet n s, (if i = s₁ then kap p * p else 0)| ≤ kap p * p := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
      · rw [abs_zero]; positivity
    rw [hsplit]
    calc _ ≤ |kap p * ∑ i ∈ tailSet n s, centredAdj p H s₁ i| +
          |∑ i ∈ tailSet n s, (if i = s₁ then kap p * p else 0)| := abs_add_le _ _
      _ ≤ kap p * (K * Real.sqrt (p * n * Real.log n)) + kap p * p := by
          rw [abs_mul, abs_of_nonneg hk]
          exact add_le_add (mul_le_mul_of_nonneg_left (hE.2.2.1 s hs s₁) hk) h2
      _ = _ := by ring
  · have : tailSet n s = ∅ := by
      ext i; simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      omega
    rw [this, Finset.sum_empty, abs_zero]
    positivity
lemma tail_lam2 (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hE : InEw K n p H) (s : ℕ)
    (s₁ s₂ : Fin n) (h12 : s₁ ≠ s₂) :
    |∑ i ∈ tailSet n s, lam p H s₁ i * lam p H s₂ i| ≤
      kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) := by
  have hk := kap_nonneg p hp0 hp1
  by_cases hs : s < n
  · set D : Fin n → ℝ := fun i =>
      lam p H s₁ i * lam p H s₂ i - kap p ^ 2 * (centredAdj p H s₁ i * centredAdj p H s₂ i)
      with hD
    have hsplit : ∑ i ∈ tailSet n s, lam p H s₁ i * lam p H s₂ i =
        kap p ^ 2 * ∑ i ∈ tailSet n s, centredAdj p H s₁ i * centredAdj p H s₂ i +
          ∑ i ∈ tailSet n s, D i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hD]; ring
    have hDi : ∀ i, |D i| ≤ kap p ^ 2 * p * ((if i = s₁ then 1 else 0) + (if i = s₂ then 1 else 0)) := by
      intro i
      have c1 := cA_abs_le p hp0.le hp1.le H s₁ i
      have c2 := cA_abs_le p hp0.le hp1.le H s₂ i
      have hkp : 0 ≤ kap p ^ 2 * p := by positivity
      by_cases h1 : i = s₁
      · subst h1
        have : D i = kap p ^ 2 * p * centredAdj p H s₂ i := by
          simp only [hD]; rw [lam_self, cA_self]; ring
        rw [this, if_pos rfl, if_neg (Ne.symm (Ne.symm h12)), abs_mul, abs_of_nonneg hkp]
        nlinarith
      · by_cases h2 : i = s₂
        · subst h2
          have : D i = kap p ^ 2 * p * centredAdj p H s₁ i := by
            simp only [hD]; rw [lam_self, cA_self]; ring
          rw [this, if_neg h1, if_pos rfl, abs_mul, abs_of_nonneg hkp]
          nlinarith
        · have : D i = 0 := by
            simp only [hD]
            rw [lam_kap p hp0 hp1 H s₁ i, lam_kap p hp0 hp1 H s₂ i, if_neg (Ne.symm h1),
              if_neg (Ne.symm h2)]
            ring
          rw [this, if_neg h1, if_neg h2, abs_zero]; simp
    have hDsum : |∑ i ∈ tailSet n s, D i| ≤ 2 * (kap p ^ 2 * p) := by
      calc |∑ i ∈ tailSet n s, D i| ≤ ∑ i ∈ tailSet n s, |D i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |D i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => abs_nonneg _)
        _ ≤ ∑ i, kap p ^ 2 * p * ((if i = s₁ then 1 else 0) + (if i = s₂ then 1 else 0)) :=
            Finset.sum_le_sum fun i _ => hDi i
        _ = 2 * (kap p ^ 2 * p) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            simp; ring
    rw [hsplit]
    calc _ ≤ |kap p ^ 2 * ∑ i ∈ tailSet n s, centredAdj p H s₁ i * centredAdj p H s₂ i| +
          |∑ i ∈ tailSet n s, D i| := abs_add_le _ _
      _ ≤ kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n)) + 2 * (kap p ^ 2 * p) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hE.2.2.2.1 s hs s₁ s₂ h12)
            (by positivity)) hDsum
      _ = _ := by ring
  · have : tailSet n s = ∅ := by
      ext i; simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      omega
    rw [this, Finset.sum_empty, abs_zero]
    positivity
lemma tri_lam (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) (hE : InEw K n p H) (s : Fin n) :
    ∑ i, ∑ j, (if s < i ∧ i < j then |lam p H s i * lam p H s j * lam p H i j| else 0) ≤
      kap p ^ 3 * (K * p ^ 3 * n ^ 2) := by
  have hk := kap_nonneg p hp0 hp1
  calc _ ≤ ∑ i, ∑ j, kap p ^ 3 * (if s < i ∧ i < j then
          |centredAdj p H s i * centredAdj p H s j * centredAdj p H i j| else 0) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · rw [abs_mul, abs_mul, abs_mul, abs_mul]
          have a1 := abs_lam_le_kap p hp0 hp1 H s i
          have a2 := abs_lam_le_kap p hp0 hp1 H s j
          have a3 := abs_lam_le_kap p hp0 hp1 H i j
          calc |lam p H s i| * |lam p H s j| * |lam p H i j|
              ≤ (kap p * |centredAdj p H s i|) * (kap p * |centredAdj p H s j|) *
                  (kap p * |centredAdj p H i j|) := by
                apply mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) (by positivity)) a3
                  (abs_nonneg _) (by positivity)
            _ = _ := by ring
        · simp
    _ = kap p ^ 3 * ∑ i, ∑ j, (if s < i ∧ i < j then
          |centredAdj p H s i * centredAdj p H s j * centredAdj p H i j| else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hE.2.2.2.2 s) (by positivity)
end InEwSums
lemma log_le_sqrt_mul (x : ℝ) (hx : 0 < x) (k : ℕ) (hk : 0 < k) :
    Real.log x ≤ k * x ^ (1 / (k : ℝ)) := by
  have hy : 0 < x ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ (1 / (k : ℝ))) ≤ x ^ (1 / (k : ℝ)) - 1 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx] at h1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : Real.log x = k * (1 / (k : ℝ) * Real.log x) := by field_simp
  rw [this]
  nlinarith
lemma logd_le (k : ℕ) (n d : ℝ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Real.log d ^ k ≤ (8 * Real.log n) ^ k + (4 * k) ^ k * Real.sqrt d / n ^ 2 := by
  have hLd : 0 ≤ Real.log d := Real.log_nonneg hd
  have hLn : 0 ≤ Real.log n := Real.log_nonneg hn
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp; positivity
  by_cases hcase : d ≤ n ^ 8
  · have : Real.log d ≤ 8 * Real.log n := by
      have := Real.log_le_log hd0 hcase
      rw [Real.log_pow] at this; push_cast at this; linarith
    have h1 : Real.log d ^ k ≤ (8 * Real.log n) ^ k := pow_le_pow_left₀ hLd this k
    have : 0 ≤ (4 * (k : ℝ)) ^ k * Real.sqrt d / n ^ 2 := by positivity
    linarith
  · push Not at hcase
    have h4k : 0 < 4 * k := by omega
    have hl := log_le_sqrt_mul d hd0 (4 * k) h4k
    push_cast at hl
    have hpow : Real.log d ^ k ≤ ((4 * k : ℝ) * d ^ (1 / (4 * k : ℝ))) ^ k :=
      pow_le_pow_left₀ hLd hl k
    have hq : ((4 * k : ℝ) * d ^ (1 / (4 * k : ℝ))) ^ k = (4 * k : ℝ) ^ k * d ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (d ^ (1 / (4 * k : ℝ))), ← Real.rpow_mul hd0.le]
      congr 2
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
    have hd14 : 0 < d ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd0 _
    have hn2 : n ^ 2 ≤ d ^ (1 / 4 : ℝ) := by
      have h8 : (n ^ 2) ^ (4 : ℝ) ≤ d := by
        have : (n ^ 2) ^ (4 : ℝ) = n ^ 8 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
        rw [this]; exact hcase.le
      have := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num,
        Real.rpow_one] at this
    have hsq : d ^ (1 / 4 : ℝ) * d ^ (1 / 4 : ℝ) = Real.sqrt d := by
      rw [← Real.rpow_add hd0, Real.sqrt_eq_rpow]; norm_num
    have hkey : d ^ (1 / 4 : ℝ) ≤ Real.sqrt d / n ^ 2 := by
      rw [le_div_iff₀ (by positivity), ← hsq]
      exact mul_le_mul_of_nonneg_left hn2 hd14.le
    have : Real.log d ^ k ≤ (4 * k : ℝ) ^ k * (Real.sqrt d / n ^ 2) := by
      rw [hq] at hpow
      exact le_trans hpow (mul_le_mul_of_nonneg_left hkey (by positivity))
    have h8 : 0 ≤ (8 * Real.log n) ^ k := by positivity
    rw [mul_div_assoc]
    linarith
end RBH
open MeasureTheory
namespace RBH
open RGGThreshold
lemma cube_mono (a Q : ℝ) (ha : 0 ≤ a) (h : a ≤ 2 * Q + 1) : a ^ 3 ≤ (2 * Q + 1) ^ 3 :=
  pow_le_pow_left₀ ha h 3
lemma lamS_expand {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (d : ℕ)
    (H : SimpleGraph (Fin n)) (v : ℕ) (W : Fin n → Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
    (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (hx : |Real.sqrt d * ipUpTo v W i j| ≤ 1) :
    |lamS p d H v W i j - lam p H i j -
        lam p H i j * (zp p - lam p H i j) * (Real.sqrt d * ipUpTo v W i j)| ≤
      10 * (2 * Q + 1) ^ 3 * (Real.sqrt d * ipUpTo v W i j) ^ 2 ∧
    |millsLam (alphaS p d H v W i j) * (millsLam (alphaS p d H v W i j) + alphaS p d H v W i j) -
        lam p H i j * (lam p H i j - zp p)| ≤
      10 * (2 * Q + 1) ^ 3 * |Real.sqrt d * ipUpTo v W i j| := by
  obtain ⟨hz4, -, -, hlm, hlp⟩ := rbf52_zp p hp0 hp1
  set z := zp p with hz
  set x := Real.sqrt d * ipUpTo v W i j with hxdef
  have hz0 : 0 ≤ z := by linarith
  unfold lamS alphaS lam
  rw [if_neg hij]
  by_cases ha : H.Adj i j
  · simp only [if_pos ha]
    rw [← hxdef]
    have hfl := rbt_flam (-z) (-z + x)
    rw [hlm] at hfl
    obtain ⟨-, h2, h3⟩ := hfl
    have hc : (1 + |-z| + |-z + x|) ^ 3 ≤ (2 * Q + 1) ^ 3 := by
      apply cube_mono _ Q (by positivity)
      have : |-z + x| ≤ z + 1 := by
        calc |-z + x| ≤ |-z| + |x| := abs_add_le _ _
          _ ≤ z + 1 := by rw [abs_neg, abs_of_nonneg hz0]; linarith
      rw [abs_neg, abs_of_nonneg hz0]; linarith
    have hts : -z + x - -z = x := by ring
    rw [hts] at h2 h3
    constructor
    · have : millsLam (-z + x) - aCoef p / p - aCoef p / p * (z - aCoef p / p) * x =
          millsLam (-z + x) - aCoef p / p + aCoef p / p * (aCoef p / p + -z) * x := by ring
      rw [this]
      calc _ ≤ 10 * (1 + |-z| + |-z + x|) ^ 3 * x ^ 2 := h3
        _ ≤ 10 * (2 * Q + 1) ^ 3 * x ^ 2 := by gcongr
    · have : aCoef p / p * (aCoef p / p - z) = aCoef p / p * (aCoef p / p + -z) := by ring
      rw [this]
      calc _ ≤ 10 * (1 + |-z| + |-z + x|) ^ 3 * |x| := h2
        _ ≤ 10 * (2 * Q + 1) ^ 3 * |x| := by gcongr
  · simp only [if_neg ha]
    rw [← hxdef]
    have hfl := rbt_flam z (z - x)
    rw [hlp] at hfl
    obtain ⟨-, h2, h3⟩ := hfl
    have hc : (1 + |z| + |z - x|) ^ 3 ≤ (2 * Q + 1) ^ 3 := by
      apply cube_mono _ Q (by positivity)
      have : |z - x| ≤ z + 1 := by
        calc |z - x| ≤ |z| + |x| := abs_sub _ _
          _ ≤ z + 1 := by rw [abs_of_nonneg hz0]; linarith
      rw [abs_of_nonneg hz0]; linarith
    have hts : z - x - z = -x := by ring
    rw [hts] at h2 h3
    rw [abs_neg] at h2
    rw [neg_sq] at h3
    try rw [← hz]
    constructor
    · have : -millsLam (z - x) - -(aCoef p / (1 - p)) -
          -(aCoef p / (1 - p)) * (z - -(aCoef p / (1 - p))) * x =
          -(millsLam (z - x) - aCoef p / (1 - p) +
            aCoef p / (1 - p) * (aCoef p / (1 - p) + z) * -x) := by ring
      rw [this, abs_neg]
      calc _ ≤ 10 * (1 + |z| + |z - x|) ^ 3 * x ^ 2 := h3
        _ ≤ 10 * (2 * Q + 1) ^ 3 * x ^ 2 := by gcongr
    · have : -(aCoef p / (1 - p)) * (-(aCoef p / (1 - p)) - z) =
          aCoef p / (1 - p) * (aCoef p / (1 - p) + z) := by ring
      rw [this]
      calc _ ≤ 10 * (1 + |z| + |z - x|) ^ 3 * |x| := h2
        _ ≤ 10 * (2 * Q + 1) ^ 3 * |x| := by gcongr
lemma alphaS_symm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : ℕ)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : alphaS p d H v W i j = alphaS p d H v W j i := by
  unfold alphaS
  rw [ip_symm v W i j]
  by_cases ha : H.Adj i j
  · rw [if_pos ha, if_pos ha.symm]
  · have hb : ¬ H.Adj j i := fun h => ha h.symm
    rw [if_neg ha, if_neg hb]
lemma lamS_symm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : ℕ)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : lamS p d H v W i j = lamS p d H v W j i := by
  unfold lamS
  rw [alphaS_symm p d H v W i j]
  by_cases ha : H.Adj i j
  · rw [if_pos ha, if_pos ha.symm]
  · have hb : ¬ H.Adj j i := fun h => ha h.symm
    rw [if_neg ha, if_neg hb]
noncomputable def Ssum {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n) (i j : Fin n) : ℝ :=
  ∑ r : Fin n, if v < r then lam p H i r * lam p H j r else 0
lemma qS_eq {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n) (i j : Fin n) :
    qS p d H v i j = lam p H i j * (zp p - lam p H i j) * Ssum p H v i j / Real.sqrt d := rfl
lemma Ssum_symm {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n) (i j : Fin n) :
    Ssum p H v i j = Ssum p H v j i := by
  unfold Ssum
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring
lemma qS_symm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n) (i j : Fin n) :
    qS p d H v i j = qS p d H v j i := by
  rw [qS_eq, qS_eq, lam_symm p H i j, Ssum_symm]
lemma sum_gt_tail {n : ℕ} (v : Fin n) (f : Fin n → ℝ) :
    (∑ r : Fin n, if v < r then f r else 0) = ∑ r ∈ tailSet n (v.val + 1), f r := by
  unfold tailSet
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  have : v < r ↔ v.val + 1 ≤ r.val := by rw [Fin.lt_def]; omega
  simp only [this]
lemma Ssum_bound {K : ℝ} {n : ℕ} {p : ℝ} {H : SimpleGraph (Fin n)} (hK : 0 ≤ K) (hp0 : 0 < p)
    (hp1 : p < 1) (hE : InEw K n p H) (v : Fin n) (i j : Fin n) (hij : i ≠ j) :
    |Ssum p H v i j| ≤ kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) := by
  unfold Ssum
  rw [sum_gt_tail v (fun r => lam p H i r * lam p H j r)]
  exact tail_lam2 hK hp0 hp1 hE _ i j hij
noncomputable def Gm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  lamS p d H v.val W i j + qS p d H v i j
lemma Gm_symm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : Gm p d H v W i j = Gm p d H v W j i := by
  unfold Gm; rw [lamS_symm, qS_symm]
lemma rbtM_eq {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) :
    rbtM p d H v W i j =
      if v < i ∧ v < j ∧ i ≠ j then Real.sqrt d / 2 * Gm p d H v W i j else 0 := by
  unfold rbtM
  rcases lt_trichotomy i j with h | h | h
  · by_cases hv : v < i
    · rw [if_pos ⟨hv, h⟩, if_pos ⟨hv, lt_trans hv h, ne_of_lt h⟩]; rfl
    · rw [if_neg (fun h' => hv h'.1), if_neg (fun h' => lt_asymm h h'.2),
        if_neg (fun h' => hv h'.1)]
  · subst h
    rw [if_neg (fun h' => lt_irrefl _ h'.2), if_neg (fun h' => lt_irrefl _ h'.2),
      if_neg (fun h' => h'.2.2 rfl)]
  · by_cases hv : v < j
    · rw [if_neg (fun h' => lt_asymm h h'.2), if_pos ⟨hv, h⟩,
        if_pos ⟨lt_trans hv h, hv, ne_of_gt h⟩]
      rw [Gm_symm]; rfl
    · rw [if_neg (fun h' => lt_asymm h h'.2), if_neg (fun h' => hv h'.1),
        if_neg (fun h' => hv h'.2.1)]
lemma rbtM_symm {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : rbtM p d H v W i j = rbtM p d H v W j i := by
  rw [rbtM_eq, rbtM_eq, Gm_symm p d H v W i j]
  by_cases h : v < i ∧ v < j ∧ i ≠ j
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, Ne.symm h.2.2⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.1, h'.1, Ne.symm h'.2.2⟩)]
end RBH
open MeasureTheory
namespace RBH
open RGGThreshold
noncomputable def rr (n d : ℕ) : ℝ := Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d)
lemma rr_nonneg (n d : ℕ) : 0 ≤ rr n d := by
  unfold rr; positivity
lemma ip_bound {n : ℕ} {d : ℕ} {v : Fin n} {W : Fin n → Fin n → ℝ} (hW : projWn d v.val W)
    (i j : Fin n) (hi : v < i) (hj : v < j) (hij : i ≠ j) :
    |ipUpTo v.val W i j| ≤ 10 * Real.sqrt (n * Real.log n) / d := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hW.2 i j (by rw [Fin.lt_def] at hi; omega) h
  · rw [ip_symm]; exact hW.2 j i (by rw [Fin.lt_def] at hj; omega) h
lemma ipv_bound {n : ℕ} {d : ℕ} {v : Fin n} {W : Fin n → Fin n → ℝ} (hW : projWn d v.val W)
    (i : Fin n) (hi : v < i) :
    |ipUpTo v.val W i v| ≤ 10 * Real.sqrt (n * Real.log n) / d := by
  rw [ip_symm]; exact hW.2 v i (by omega) hi
lemma x_bound {n : ℕ} {d : ℕ} {v : Fin n} {W : Fin n → Fin n → ℝ} (hW : projWn d v.val W)
    (i j : Fin n) (hi : v < i) (hj : v < j) (hij : i ≠ j) :
    |Real.sqrt d * ipUpTo v.val W i j| ≤ rr n d := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ip_bound hW i j hi hj hij) (Real.sqrt_nonneg _)
lemma S_scale (K : ℝ) (hK : 0 ≤ K) (n d : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hn : 1 ≤ (n : ℝ) * Real.log n) (hd : 0 < d) :
    (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) / Real.sqrt d ≤ (K + 2) * rr n d / 10 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdr
  set s := Real.sqrt ((n : ℝ) * Real.log n) with hs
  have hs1 : 1 ≤ s := by rw [hs]; rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn
  have h1 : Real.sqrt (p ^ 2 * n * Real.log n) = p * s := by
    rw [hs, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hp0.le]
  have hrr : rr n d = 10 * s / Real.sqrt d := by
    unfold rr; rw [← hs]
    rw [show Real.sqrt d * (10 * s / d) = 10 * s * (Real.sqrt d / d) by ring,
      Real.sqrt_div_self']
    ring
  rw [h1, hrr, div_le_iff₀ hsd]
  have : (K + 2) * (10 * s / Real.sqrt d) / 10 * Real.sqrt d = (K + 2) * s := by
    field_simp
  rw [this]
  have hs0 : 0 ≤ s := by linarith
  have a1 : K * (p * s) ≤ K * s := by
    have := mul_le_mul_of_nonneg_right hp1 hs0
    nlinarith
  nlinarith
lemma Gm_expand {K : ℝ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
    {W : Fin n → Fin n → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 3)
    (hW : projWn d v.val W) (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (hr1 : rr n d ≤ 1)
    (i j : Fin n) (hi : v < i) (hj : v < j) (hij : i ≠ j) :
    |Gm p d H v W i j - lam p H i j - lam p H i j * (zp p - lam p H i j) *
        (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d)| ≤
      10 * (2 * Q + 1) ^ 3 * rr n d ^ 2 := by
  have hx := x_bound hW i j hi hj hij
  obtain ⟨h1, -⟩ := lamS_expand p hp0 hp1 d H v.val W i j hij Q hzQ (le_trans hx hr1)
  have : Gm p d H v W i j - lam p H i j - lam p H i j * (zp p - lam p H i j) *
        (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d) =
      lamS p d H v.val W i j - lam p H i j -
        lam p H i j * (zp p - lam p H i j) * (Real.sqrt d * ipUpTo v.val W i j) := by
    unfold Gm; rw [qS_eq]; ring
  rw [this]
  refine le_trans h1 ?_
  have hx2 : (Real.sqrt d * ipUpTo v.val W i j) ^ 2 ≤ rr n d ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have : 0 ≤ 10 * (2 * Q + 1) ^ 3 := by
    have : 0 ≤ Q := by linarith [(rbf52_zp p hp0 hp1).1]
    positivity
  exact mul_le_mul_of_nonneg_left hx2 this
lemma Gm_sub {K : ℝ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
    {W : Fin n → Fin n → ℝ} (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hE : InEw K n p H)
    (hW : projWn d v.val W) (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (hr1 : rr n d ≤ 1)
    (hn : 1 ≤ (n : ℝ) * Real.log n) (hd : 0 < d)
    (i j : Fin n) (hi : v < i) (hj : v < j) (hij : i ≠ j) :
    |Gm p d H v W i j - lam p H i j| ≤ 300 * Q ^ 4 * (K + 2) * rr n d := by
  have hz := rbf52_zp p hp0 hp1
  have hQ1 : 5 / 4 ≤ Q := by linarith [hz.1]
  have hr0 := rr_nonneg n d
  have hx := x_bound hW i j hi hj hij
  have hfine := Gm_expand (K := K) hp0 hp1 hW Q hzQ hr1 i j hi hj hij (H := H)
  have hl := abs_lam_le p hp0 hp1 H i j
  have hzl : |zp p - lam p H i j| ≤ 2 * Q := by
    calc |zp p - lam p H i j| ≤ |zp p| + |lam p H i j| := abs_sub _ _
      _ ≤ 2 * Q := by rw [abs_of_nonneg (by linarith [hz.1])]; linarith
  have hS := Ssum_bound hK hp0 (by linarith) hE v i j hij
  have hk := kap_le p hp0 hp1
  have hk0 := kap_nonneg p hp0 (by linarith)
  have hsc := S_scale K hK n d p hp0 (by linarith) hn hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hSd : |Ssum p H v i j / Real.sqrt d| ≤ 3 * Q ^ 2 * ((K + 2) * rr n d / 10) := by
    rw [abs_div, abs_of_pos hsd, div_le_iff₀ hsd]
    have hk2 : kap p ^ 2 ≤ 3 * Q ^ 2 := by
      have : kap p ≤ 3 / 2 * Q := by linarith
      nlinarith
    have hT : 0 ≤ K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p := by positivity
    have := (div_le_iff₀ hsd).mp hsc
    calc |Ssum p H v i j| ≤ kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) := hS
      _ ≤ 3 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) :=
          mul_le_mul_of_nonneg_right hk2 hT
      _ ≤ 3 * Q ^ 2 * ((K + 2) * rr n d / 10 * Real.sqrt d) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hsum : |Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d| ≤
      rr n d + 3 * Q ^ 2 * ((K + 2) * rr n d / 10) :=
    le_trans (abs_add_le _ _) (add_le_add hx hSd)
  have hmain : |lam p H i j * (zp p - lam p H i j) *
      (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d)| ≤
      Q * (2 * Q) * (rr n d + 3 * Q ^ 2 * ((K + 2) * rr n d / 10)) := by
    rw [abs_mul, abs_mul]
    apply mul_le_mul (mul_le_mul (by linarith) hzl (abs_nonneg _) (by linarith)) hsum
      (abs_nonneg _) (by positivity)
  have hcube : 10 * (2 * Q + 1) ^ 3 * rr n d ^ 2 ≤ 10 * (3 * Q) ^ 3 * rr n d := by
    have h1 : (2 * Q + 1) ^ 3 ≤ (3 * Q) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h2 : rr n d ^ 2 ≤ rr n d := by nlinarith
    calc 10 * (2 * Q + 1) ^ 3 * rr n d ^ 2 ≤ 10 * (3 * Q) ^ 3 * rr n d ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  have htot := abs_sub_le (Gm p d H v W i j - lam p H i j)
    (lam p H i j * (zp p - lam p H i j) *
      (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d)) 0
  rw [sub_zero] at htot
  have e1 : |Gm p d H v W i j - lam p H i j| ≤
      10 * (2 * Q + 1) ^ 3 * rr n d ^ 2 +
        Q * (2 * Q) * (rr n d + 3 * Q ^ 2 * ((K + 2) * rr n d / 10)) := by
    have := abs_add_le (Gm p d H v W i j - lam p H i j - lam p H i j * (zp p - lam p H i j) *
        (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d))
      (lam p H i j * (zp p - lam p H i j) *
        (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d))
    rw [sub_add_cancel] at this
    linarith
  refine le_trans e1 ?_
  have hQ4 : Q ^ 2 ≤ Q ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hQ34 : Q ^ 3 ≤ Q ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hK2 : 2 ≤ K + 2 := by linarith
  have : 10 * (3 * Q) ^ 3 * rr n d + Q * (2 * Q) * (rr n d + 3 * Q ^ 2 * ((K + 2) * rr n d / 10))
      = rr n d * (270 * Q ^ 3 + 2 * Q ^ 2 + 3 / 5 * Q ^ 4 * (K + 2)) := by ring
  have h2 : 270 * Q ^ 3 + 2 * Q ^ 2 + 3 / 5 * Q ^ 4 * (K + 2) ≤ 300 * Q ^ 4 * (K + 2) := by
    nlinarith
  calc _ ≤ 10 * (3 * Q) ^ 3 * rr n d +
        Q * (2 * Q) * (rr n d + 3 * Q ^ 2 * ((K + 2) * rr n d / 10)) := by linarith
    _ = rr n d * (270 * Q ^ 3 + 2 * Q ^ 2 + 3 / 5 * Q ^ 4 * (K + 2)) := this
    _ ≤ rr n d * (300 * Q ^ 4 * (K + 2)) := mul_le_mul_of_nonneg_left h2 hr0
    _ = _ := by ring
lemma kap_bound {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
    {W : Fin n → Fin n → ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 3)
    (hW : projWn d v.val W) (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (hr1 : rr n d ≤ 1) (i j : Fin n) :
    0 ≤ rbtKap p d H v W i j ∧
      rbtKap p d H v W i j ≤ d / 2 * (2 * Q * |lam p H i j| + 10 * (2 * Q + 1) ^ 3 * rr n d) := by
  have hz := rbf52_zp p hp0 hp1
  have hQ0 : 0 ≤ Q := by linarith [hz.1]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold rbtKap
  split_ifs with h
  · obtain ⟨hvi, hij⟩ := h
    have hx := x_bound hW i j hvi (lt_trans hvi hij) (ne_of_lt hij)
    obtain ⟨-, h2⟩ := lamS_expand p hp0 hp1 d H v.val W i j (ne_of_lt hij) Q hzQ (le_trans hx hr1)
    have hnn := (rbt_flam 0 (alphaS p d H v.val W i j)).1
    constructor
    · exact div_nonneg (mul_nonneg hnn hd0) (by norm_num)
    · set g := millsLam (alphaS p d H v.val W i j) * (millsLam (alphaS p d H v.val W i j) +
        alphaS p d H v.val W i j)
      have hl := abs_lam_le p hp0 hp1 H i j
      have hlz : |lam p H i j * (lam p H i j - zp p)| ≤ 2 * Q * |lam p H i j| := by
        rw [abs_mul, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        calc |lam p H i j - zp p| ≤ |lam p H i j| + |zp p| := abs_sub _ _
          _ ≤ 2 * Q := by rw [abs_of_nonneg (show 0 ≤ zp p by linarith [hz.1])]; linarith
      have hg : g ≤ 2 * Q * |lam p H i j| + 10 * (2 * Q + 1) ^ 3 * rr n d := by
        have a := le_abs_self (g - lam p H i j * (lam p H i j - zp p))
        have b := le_abs_self (lam p H i j * (lam p H i j - zp p))
        have c : 10 * (2 * Q + 1) ^ 3 * |Real.sqrt d * ipUpTo v.val W i j| ≤
            10 * (2 * Q + 1) ^ 3 * rr n d := mul_le_mul_of_nonneg_left hx (by positivity)
        linarith
      have : g * d / 2 = d / 2 * g := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
  · constructor
    · exact le_refl 0
    · have : 0 ≤ 2 * Q * |lam p H i j| + 10 * (2 * Q + 1) ^ 3 * rr n d := by
        have := rr_nonneg n d; positivity
      positivity
end RBH
open MeasureTheory
namespace RBH
open RGGThreshold
noncomputable def E1v (C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)
noncomputable def E2v (C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)
noncomputable def rho (n d : ℕ) : ℝ := 10 * Real.sqrt (n * Real.log n) / d
lemma rho_nonneg (n d : ℕ) : 0 ≤ rho n d := by unfold rho; positivity
section Agg
variable {K C₁ : ℝ} {B₁ : ℕ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
  {W : Fin n → Fin n → ℝ} {m e f : Fin n → ℝ}
lemma lamv_mul_le (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (i : Fin n)
    (x : ℝ) (hx : |x| ≤ rho n d) :
    |lam p H v i * (zp p - lam p H v i) * x| ≤ |lam p H v i| * (2 * Q * rho n d) := by
  have hz := rbf52_zp p hp0 hp1
  have hl := abs_lam_le p hp0 hp1 H v i
  have hzl : |zp p - lam p H v i| ≤ 2 * Q := by
    calc |zp p - lam p H v i| ≤ |zp p| + |lam p H v i| := abs_sub _ _
      _ ≤ 2 * Q := by rw [abs_of_nonneg (show 0 ≤ zp p by linarith [hz.1])]; linarith
  rw [abs_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hzl hx (abs_nonneg _) (by linarith))
    (abs_nonneg _)
lemma m_dec (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (i : Fin n) :
    |m i - (if v < i then lam p H v i / Real.sqrt d else 0)| ≤
      |lam p H v i| * (2 * Q * rho n d) + E1v C₁ B₁ n d := by
  have hE1 : 0 ≤ E1v C₁ B₁ n d := by
    unfold E1v
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  by_cases hi : v < i
  · rw [if_pos hi]
    have h1 : |m i - (lam p H v i / Real.sqrt d +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v)| ≤ E1v C₁ B₁ n d :=
      hyp.2.2.2.2.1 i hi
    have h2 := lamv_mul_le (H := H) (v := v) hp0 hp1 Q hzQ i (ipUpTo v.val W i v)
      (ipv_bound hyp.2.2.1 i hi)
    have := abs_add_le (m i - (lam p H v i / Real.sqrt d +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v))
      (lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v)
    have e : m i - (lam p H v i / Real.sqrt d +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v) +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v =
        m i - lam p H v i / Real.sqrt d := by ring
    rw [e] at this
    linarith
  · rw [if_neg hi, (hyp.2.2.2.1 i hi).1, sub_zero, abs_zero]
    have := rho_nonneg n d
    positivity
lemma m_abs (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (i : Fin n) :
    |m i| ≤ |lam p H v i| * (1 / Real.sqrt d + 2 * Q * rho n d) + E1v C₁ B₁ n d := by
  have h := m_dec hp0 hp1 Q hzQ hyp hC i
  have h2 : |(if v < i then lam p H v i / Real.sqrt d else 0)| ≤ |lam p H v i| * (1 / Real.sqrt d) := by
    split_ifs
    · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]; ring_nf; rfl
    · rw [abs_zero]; positivity
  have := abs_add_le (m i - (if v < i then lam p H v i / Real.sqrt d else 0))
    (if v < i then lam p H v i / Real.sqrt d else 0)
  rw [sub_add_cancel] at this
  nlinarith
lemma e_abs (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (i : Fin n) :
    |e i| ≤ (1 + Q * Q) / d + E2v C₁ B₁ n d := by
  have hE2 : 0 ≤ E2v C₁ B₁ n d := by
    unfold E2v
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  by_cases hi : v < i
  · have h1 : |e i - (1 + zp p * lam p H v i) / d| ≤ E2v C₁ B₁ n d := hyp.2.2.2.2.2.1 i hi
    have hl := abs_lam_le p hp0 hp1 H v i
    have h2 : |(1 + zp p * lam p H v i) / d| ≤ (1 + Q * Q) / d := by
      rw [abs_div, abs_of_nonneg hd0]
      apply div_le_div_of_nonneg_right _ hd0
      calc |1 + zp p * lam p H v i| ≤ |1| + |zp p * lam p H v i| := abs_add_le _ _
        _ ≤ 1 + Q * Q := by
          rw [abs_one, abs_mul, abs_of_nonneg (show 0 ≤ zp p by linarith [hz.1])]
          have : zp p * |lam p H v i| ≤ Q * Q :=
            mul_le_mul (by linarith) (by linarith) (abs_nonneg _) hQ
          linarith
    have := abs_add_le (e i - (1 + zp p * lam p H v i) / d) ((1 + zp p * lam p H v i) / d)
    rw [sub_add_cancel] at this
    linarith
  · rw [(hyp.2.2.2.1 i hi).2.1, abs_zero]; positivity
lemma Mm_pt (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (hd : 0 < d) (γ : ℝ) (hγ : 0 ≤ γ)
    (i : Fin n) (hi : v < i)
    (hG : ∀ j, v < j → i ≠ j → |Gm p d H v W i j - lam p H i j| ≤ γ) (j : Fin n) :
    |rbtM p d H v W i j * m j - (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0)| ≤
      Real.sqrt d / 2 * (2 * Q * rho n d * (|lam p H i j| * |lam p H v j|) +
        E1v C₁ B₁ n d * |lam p H i j| + γ * |m j|) := by
  have hE1 : 0 ≤ E1v C₁ B₁ n d := by
    unfold E1v
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hρ := rho_nonneg n d
  have hU0 : 0 ≤ Real.sqrt d / 2 * (2 * Q * rho n d * (|lam p H i j| * |lam p H v j|) +
        E1v C₁ B₁ n d * |lam p H i j| + γ * |m j|) := by positivity
  by_cases hj : v < j
  · rw [if_pos hj]
    by_cases hij : i = j
    · subst hij
      rw [rbtM_eq, if_neg (fun h => h.2.2 rfl), lam_self]
      simp only [zero_mul, mul_zero, sub_zero, abs_zero]
      positivity
    · rw [rbtM_eq, if_pos ⟨hi, hj, hij⟩]
      have hG' := hG j hj hij
      have hmd := m_dec hp0 hp1 Q hzQ hyp hC j
      rw [if_pos hj] at hmd
      have hsdp : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
      have e : Real.sqrt d / 2 * Gm p d H v W i j * m j - 1 / 2 * (lam p H i j * lam p H v j) =
          Real.sqrt d / 2 * (lam p H i j * (m j - lam p H v j / Real.sqrt d) +
            (Gm p d H v W i j - lam p H i j) * m j) := by
        field_simp; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hmj := abs_nonneg (m j)
      calc |lam p H i j * (m j - lam p H v j / Real.sqrt d) +
            (Gm p d H v W i j - lam p H i j) * m j|
          ≤ |lam p H i j| * |m j - lam p H v j / Real.sqrt d| +
              |Gm p d H v W i j - lam p H i j| * |m j| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |lam p H i j| * (|lam p H v j| * (2 * Q * rho n d) + E1v C₁ B₁ n d) + γ * |m j| :=
            add_le_add (mul_le_mul_of_nonneg_left hmd (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hG' hmj)
        _ = _ := by ring
  · rw [if_neg hj, rbtM_eq, if_neg (fun h => hj h.2.1)]
    simp only [zero_mul, sub_zero, abs_zero]
    exact hU0
lemma sum_abs_m (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) :
    ∑ j, |m j| ≤ 2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) +
        n * E1v C₁ B₁ n d := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hk := kap_le p hp0 hp1
  have hkQ : kap p ≤ 2 * Q := by linarith
  have hρ := rho_nonneg n d
  calc ∑ j, |m j| ≤ ∑ j, (|lam p H v j| * (1 / Real.sqrt d + 2 * Q * rho n d) +
        E1v C₁ B₁ n d) := Finset.sum_le_sum fun j _ => m_abs hp0 hp1 Q hzQ hyp hC j
    _ = (∑ j, |lam p H v j|) * (1 / Real.sqrt d + 2 * Q * rho n d) + n * E1v C₁ B₁ n d := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]; simp
    _ ≤ _ := by
        have h1 := le_trans (sum_abs_lam hK hp0 (by linarith) hyp.1 v)
          (mul_le_mul_of_nonneg_right hkQ (by positivity))
        have : 0 ≤ 1 / Real.sqrt d + 2 * Q * rho n d := by positivity
        have := mul_le_mul_of_nonneg_right h1 this
        linarith
lemma Mm_bound (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁)
    (hn : 1 ≤ (n : ℝ) * Real.log n) (hd : 0 < d) (γ : ℝ) (hγ : 0 ≤ γ)
    (hG : ∀ i j, v < i → v < j → i ≠ j → |Gm p d H v W i j - lam p H i j| ≤ γ) (i : Fin n) :
    |∑ j, rbtM p d H v W i j * m j| ≤
      3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n)) +
      Real.sqrt d / 2 * (2 * Q * rho n d * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
        E1v C₁ B₁ n d * (2 * Q * (K * p * n)) +
        γ * (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) + n * E1v C₁ B₁ n d)) := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hk := kap_le p hp0 hp1
  have hk0 := kap_nonneg p hp0 (by linarith)
  have hkQ : kap p ≤ 2 * Q := by linarith
  have hk2 : kap p ^ 2 ≤ 3 * Q ^ 2 := by
    have : kap p ≤ 3 / 2 * Q := by linarith
    nlinarith
  have hE : InEw K n p H := hyp.1
  have hE1 : 0 ≤ E1v C₁ B₁ n d := by
    unfold E1v
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
  have hρ := rho_nonneg n d
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hP0 : 0 ≤ p * Real.sqrt (n * Real.log n) := by positivity
  have hs3 := sum_abs_m hK hp0 hp1 Q hzQ hyp hC
  have hX : 0 ≤ 2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) +
      n * E1v C₁ B₁ n d := le_trans (Finset.sum_nonneg fun j _ => abs_nonneg (m j)) hs3
  by_cases hi : v < i
  swap
  · have : ∀ j, rbtM p d H v W i j * m j = 0 := by
      intro j; rw [rbtM_eq, if_neg (fun h => hi h.1), zero_mul]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_const_zero, abs_zero]
    positivity
  have hpt := Mm_pt hK hp0 hp1 Q hzQ hyp hC hd γ hγ i hi (fun j hj hij => hG i j hi hj hij)
  have hTsum : |∑ j, (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0)| ≤
      3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n)) := by
    have : ∑ j, (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0) =
        1 / 2 * ∑ j ∈ tailSet n (v.val + 1), lam p H i j * lam p H v j := by
      rw [← sum_gt_tail v (fun j => lam p H i j * lam p H v j), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := tail_lam2 hK hp0 (by linarith) hE (v.val + 1) i v (ne_of_gt hi)
    have hs1 : 1 ≤ Real.sqrt (n * Real.log n) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn
    have h2 : K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p ≤
        (K + 2) * (p * Real.sqrt (n * Real.log n)) := by
      rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hp0.le]
      nlinarith
    have h3 : kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) ≤
        3 * Q ^ 2 * ((K + 2) * (p * Real.sqrt (n * Real.log n))) :=
      mul_le_mul hk2 h2 (by positivity) (by positivity)
    nlinarith
  have hs1 : ∑ j, |lam p H i j| * |lam p H v j| ≤ 3 * Q ^ 2 * (K * p ^ 2 * n) :=
    le_trans (sum_abs_lam2 hK hp0 (by linarith) hE i v (ne_of_gt hi))
      (mul_le_mul_of_nonneg_right hk2 (by positivity))
  have hs2 : ∑ j, |lam p H i j| ≤ 2 * Q * (K * p * n) :=
    le_trans (sum_abs_lam hK hp0 (by linarith) hE i)
      (mul_le_mul_of_nonneg_right hkQ (by positivity))
  have hUsum : ∑ j, Real.sqrt d / 2 * (2 * Q * rho n d * (|lam p H i j| * |lam p H v j|) +
        E1v C₁ B₁ n d * |lam p H i j| + γ * |m j|) ≤
      Real.sqrt d / 2 * (2 * Q * rho n d * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
        E1v C₁ B₁ n d * (2 * Q * (K * p * n)) +
        γ * (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) + n * E1v C₁ B₁ n d)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have a1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 2 * Q * rho n d by positivity)
    have a2 := mul_le_mul_of_nonneg_left hs2 hE1
    have a3 := mul_le_mul_of_nonneg_left hs3 hγ
    linarith
  have hdiff : |∑ j, rbtM p d H v W i j * m j -
      ∑ j, (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0)| ≤
      ∑ j, Real.sqrt d / 2 * (2 * Q * rho n d * (|lam p H i j| * |lam p H v j|) +
        E1v C₁ B₁ n d * |lam p H i j| + γ * |m j|) := by
    rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hpt j)
  have := abs_add_le (∑ j, rbtM p d H v W i j * m j -
      ∑ j, (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0))
    (∑ j, (if v < j then 1 / 2 * (lam p H i j * lam p H v j) else 0))
  rw [sub_add_cancel] at this
  linarith
end Agg
end RBH
open MeasureTheory
namespace RBH
open RGGThreshold
lemma halfvar_split {n : ℕ} (M : Fin n → Fin n → ℝ) (hM : ∀ i j, M i j = M j i)
    (m e : Fin n → ℝ) :
    qfHalfVar M m e = ∑ i, ∑ j, M i j ^ 2 * e i * e j -
      ∑ i, ∑ j, M i j ^ 2 * m i ^ 2 * m j ^ 2 +
      2 * ∑ i, (e i - m i ^ 2) * ((∑ j, M i j * m j) ^ 2 - ∑ j, M i j ^ 2 * m j ^ 2) := by
  unfold qfHalfVar
  have hsw : ∑ i, ∑ j, (e i - m i ^ 2) * (M i j ^ 2 * m j ^ 2) =
      ∑ i, ∑ j, (e j - m j ^ 2) * (M i j ^ 2 * m i ^ 2) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hM j i]
  have h2 : ∑ i, (e i - m i ^ 2) * ((∑ j, M i j * m j) ^ 2 - ∑ j, M i j ^ 2 * m j ^ 2) =
      ∑ i, (e i - m i ^ 2) * (∑ j, M i j * m j) ^ 2 -
        ∑ i, ∑ j, (e i - m i ^ 2) * (M i j ^ 2 * m j ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, Finset.mul_sum]
  have h3 : ∑ i, ∑ j, M i j ^ 2 * (e i - m i ^ 2) * (e j - m j ^ 2) =
      ∑ i, ∑ j, (M i j ^ 2 * e i * e j - M i j ^ 2 * m i ^ 2 * m j ^ 2 -
        (e i - m i ^ 2) * (M i j ^ 2 * m j ^ 2) - (e j - m j ^ 2) * (M i j ^ 2 * m i ^ 2)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [Finset.sum_sub_distrib] at h3
  rw [h2, h3]
  linarith
lemma sum_half {n : ℕ} (κ : Fin n → Fin n → ℝ) (e : Fin n → ℝ) :
    ∑ i, ∑ j, κ i j * e i * e j = ∑ i, ∑ j, (κ i j + κ j i) / 2 * e i * e j := by
  have h : ∑ i, ∑ j, κ j i * e i * e j = ∑ i, ∑ j, κ i j * e i * e j := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ i, ∑ j, (κ i j + κ j i) / 2 * e i * e j =
      (∑ i, ∑ j, κ i j * e i * e j + ∑ i, ∑ j, κ j i * e i * e j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2, h]; ring
noncomputable def gS {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  millsLam (alphaS p d H v.val W i j) * (millsLam (alphaS p d H v.val W i j) +
    alphaS p d H v.val W i j)
lemma Mk_pt {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) :
    rbtM p d H v W i j ^ 2 - (rbtKap p d H v W i j + rbtKap p d H v W j i) / 2 =
      if v < i ∧ v < j ∧ i ≠ j then
        d / 4 * (Gm p d H v W i j ^ 2 - gS p d H v W i j) else 0 := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [rbtM_eq]
  unfold rbtKap
  by_cases h : v < i ∧ v < j ∧ i ≠ j
  · rw [if_pos h, if_pos h]
    rcases lt_or_gt_of_ne h.2.2 with hij | hji
    · rw [if_pos ⟨h.1, hij⟩, if_neg (fun h' => lt_asymm hij h'.2)]
      rw [mul_pow, div_pow, Real.sq_sqrt hd0]
      unfold gS; ring
    · rw [if_neg (fun h' => lt_asymm hji h'.2), if_pos ⟨h.2.1, hji⟩,
        alphaS_symm p d H v.val W j i]
      rw [mul_pow, div_pow, Real.sq_sqrt hd0]
      unfold gS; ring
  · rw [if_neg h, if_neg h, if_neg (fun h' => h ⟨h'.1, lt_trans h'.1 h'.2, ne_of_lt h'.2⟩),
      if_neg (fun h' => h ⟨lt_trans h'.1 h'.2, h'.1, ne_of_gt h'.2⟩)]
    ring
lemma P1_eq {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (e : Fin n → ℝ) :
    ∑ i, ∑ j, rbtM p d H v W i j ^ 2 * e i * e j - qfMeanY (rbtKap p d H v W) e =
      ∑ i, ∑ j, (if v < i ∧ v < j ∧ i ≠ j then
        d / 4 * (Gm p d H v W i j ^ 2 - gS p d H v W i j) else 0) * e i * e j := by
  unfold qfMeanY
  rw [sum_half (rbtKap p d H v W) e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Mk_pt]; ring
lemma sum_upper {n : ℕ} (v : Fin n) (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, (if v < i ∧ i < j then F i j else 0) =
      ((∑ i, ∑ j, if v < i ∧ v < j then F i j else 0) - ∑ i, if v < i then F i i else 0) / 2 := by
  have hpt : ∀ i j, (if v < i ∧ v < j then F i j else 0) =
      (if v < i ∧ i < j then F i j else 0) + (if v < j ∧ j < i then F j i else 0) +
        (if j = i then (if v < i then F i i else 0) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · have h1 : ¬ (j < i) := lt_asymm h
      have h2 : ¬ (j = i) := ne_of_gt h
      rw [if_neg (show ¬(v < j ∧ j < i) from fun h' => h1 h'.2), if_neg h2]
      by_cases hv : v < i
      · rw [if_pos (show v < i ∧ v < j from ⟨hv, lt_trans hv h⟩),
          if_pos (show v < i ∧ i < j from ⟨hv, h⟩)]; ring
      · rw [if_neg (show ¬(v < i ∧ v < j) from fun h' => hv h'.1),
          if_neg (show ¬(v < i ∧ i < j) from fun h' => hv h'.1)]; ring
    · subst h
      rw [if_neg (show ¬(v < i ∧ i < i) from fun h' => lt_irrefl _ h'.2), if_pos rfl]
      by_cases hv : v < i
      · rw [if_pos (show v < i ∧ v < i from ⟨hv, hv⟩), if_pos hv]; ring
      · rw [if_neg (show ¬(v < i ∧ v < i) from fun h' => hv h'.1), if_neg hv]; ring
    · have h1 : ¬ (i < j) := lt_asymm h
      have h2 : ¬ (j = i) := ne_of_lt h
      rw [if_neg (show ¬(v < i ∧ i < j) from fun h' => h1 h'.2), if_neg h2]
      by_cases hv : v < j
      · rw [if_pos (show v < i ∧ v < j from ⟨lt_trans hv h, hv⟩),
          if_pos (show v < j ∧ j < i from ⟨hv, h⟩), hF]; ring
      · rw [if_neg (show ¬(v < i ∧ v < j) from fun h' => hv h'.2),
          if_neg (show ¬(v < j ∧ j < i) from fun h' => hv h'.1)]; ring
  have hsw : ∑ i, ∑ j, (if v < j ∧ j < i then F j i else 0) =
      ∑ i, ∑ j, (if v < i ∧ i < j then F i j else 0) := by
    conv_lhs => rw [Finset.sum_comm]
  have hdiag : ∑ i, ∑ j, (if j = i then (if v < i then F i i else 0) else 0) =
      ∑ i, if v < i then F i i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq']; simp
  have : ∑ i, ∑ j, (if v < i ∧ v < j then F i j else 0) =
      ∑ i, ∑ j, (if v < i ∧ i < j then F i j else 0) +
        ∑ i, ∑ j, (if v < j ∧ j < i then F j i else 0) +
        ∑ i, ∑ j, (if j = i then (if v < i then F i i else 0) else 0) := by
    simp only [hpt, Finset.sum_add_distrib]
  rw [this, hsw, hdiag]; ring
lemma T3_eq {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n) :
    rbtT3 p H v = ∑ r, if v < r then (1 + lam p H v r * (zp p - lam p H v r)) *
      (((∑ i, if v < i then lam p H r i * lam p H v i else 0) ^ 2 -
        ∑ i, if v < i then lam p H r i ^ 2 * lam p H v i ^ 2 else 0) / 2) else 0 := by
  unfold rbtT3
  refine Finset.sum_congr rfl fun r _ => ?_
  set c := 1 + lam p H v r * (zp p - lam p H v r)
  by_cases hr : v < r
  · rw [if_pos hr]
    have e1 : ∀ i j, (if v < r ∧ v < i ∧ i < j then
        lam p H v i * lam p H v j * lam p H r i * lam p H r j * c else 0) =
        if v < i ∧ i < j then c * ((lam p H r i * lam p H v i) * (lam p H r j * lam p H v j))
          else 0 := by
      intro i j
      by_cases h : v < i ∧ i < j
      · rw [if_pos ⟨hr, h⟩, if_pos h]; ring
      · rw [if_neg (fun h' => h h'.2), if_neg h]
    simp only [e1]
    rw [sum_upper v (fun i j => c * ((lam p H r i * lam p H v i) * (lam p H r j * lam p H v j)))
      (fun i j => by ring)]
    have e2 : (∑ i, ∑ j, if v < i ∧ v < j then
        c * ((lam p H r i * lam p H v i) * (lam p H r j * lam p H v j)) else 0) =
        c * (∑ i, if v < i then lam p H r i * lam p H v i else 0) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : v < i
      · by_cases hj : v < j
        · rw [if_pos ⟨hi, hj⟩, if_pos hi, if_pos hj]
        · rw [if_neg (fun h' => hj h'.2), if_neg hj]; ring
      · rw [if_neg (fun h' => hi h'.1), if_neg hi]; ring
    have e3 : (∑ i, if v < i then
        c * ((lam p H r i * lam p H v i) * (lam p H r i * lam p H v i)) else 0) =
        c * ∑ i, if v < i then lam p H r i ^ 2 * lam p H v i ^ 2 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [e2, e3]; ring
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun h' => hr h'.1)]
end RBH
open MeasureTheory
namespace RBH
open RGGThreshold
noncomputable def Ebd (Q C₁ : ℝ) (B₁ n d : ℕ) : ℝ := (1 + Q * Q) / d + E2v C₁ B₁ n d
noncomputable def Tmd (K Q C₁ : ℝ) (B₁ : ℕ) (p : ℝ) (n d : ℕ) : ℝ :=
  (2 * Q * (K * Real.sqrt (p * n * Real.log n) + p) +
    Q * (4 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p))) / d +
    E2v C₁ B₁ n d * (2 * Q * (K * p * n))
noncomputable def gam (K Q : ℝ) (n d : ℕ) : ℝ := 300 * Q ^ 4 * (K + 2) * rr n d
noncomputable def GR (K Q : ℝ) (n d : ℕ) : ℝ :=
  gam K Q n d * (gam K Q n d + 2 * Q) + 10 * (2 * Q + 1) ^ 3 * rr n d
lemma E2v_nonneg (C₁ : ℝ) (hC : 0 ≤ C₁) (B₁ n d : ℕ) : 0 ≤ E2v C₁ B₁ n d := by
  unfold E2v
  have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  positivity
lemma E1v_nonneg (C₁ : ℝ) (hC : 0 ≤ C₁) (B₁ n d : ℕ) : 0 ≤ E1v C₁ B₁ n d := by
  unfold E1v
  have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
  positivity
section P1
variable {K C₁ : ℝ} {B₁ : ℕ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
  {W : Fin n → Fin n → ℝ} {m e f : Fin n → ℝ}
lemma lam_e_row (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (i : Fin n) (hi : v < i) :
    |∑ j, lam p H i j * e j| ≤ Tmd K Q C₁ B₁ p n d := by
  have hz := rbf52_zp p hp0 hp1
  have hz0 : 0 ≤ zp p := by linarith [hz.1]
  have hQ : 0 ≤ Q := by linarith
  have hk := kap_le p hp0 hp1
  have hk0 := kap_nonneg p hp0 (by linarith)
  have hkQ : kap p ≤ 2 * Q := by linarith
  have hk2 : kap p ^ 2 ≤ 4 * Q ^ 2 := by nlinarith
  have hE : InEw K n p H := hyp.1
  have hE2 := E2v_nonneg C₁ hC B₁ n d
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set η : Fin n → ℝ := fun j => e j - (if v < j then (1 + zp p * lam p H v j) / d else 0) with hη
  have hηb : ∀ j, |η j| ≤ E2v C₁ B₁ n d := by
    intro j
    by_cases hj : v < j
    · simp only [hη, if_pos hj]; exact hyp.2.2.2.2.2.1 j hj
    · simp only [hη, if_neg hj, (hyp.2.2.2.1 j hj).2.1, sub_zero, abs_zero]; exact hE2
  have e1 : ∀ j, lam p H i j * e j = (1 / (d : ℝ)) * ((if v < j then lam p H i j else 0) +
      zp p * (if v < j then lam p H i j * lam p H v j else 0)) + lam p H i j * η j := by
    intro j
    simp only [hη]
    split_ifs <;> ring
  have hsum : ∑ j, lam p H i j * e j = (1 / (d : ℝ)) *
      (∑ j ∈ tailSet n (v.val + 1), lam p H i j +
        zp p * ∑ j ∈ tailSet n (v.val + 1), lam p H i j * lam p H v j) +
      ∑ j, lam p H i j * η j := by
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_gt_tail v (fun j => lam p H i j), sum_gt_tail v (fun j => lam p H i j * lam p H v j)]
  have hX := tail_lam hK hp0 (by linarith) hE (v.val + 1) i
  have hY := tail_lam2 hK hp0 (by linarith) hE (v.val + 1) i v (ne_of_gt hi)
  have hZ : |∑ j, lam p H i j * η j| ≤ E2v C₁ B₁ n d * (2 * Q * (K * p * n)) := by
    calc |∑ j, lam p H i j * η j| ≤ ∑ j, |lam p H i j * η j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |lam p H i j| * E2v C₁ B₁ n d := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hηb j) (abs_nonneg _)
      _ = (∑ j, |lam p H i j|) * E2v C₁ B₁ n d := by rw [Finset.sum_mul]
      _ ≤ (kap p * (K * p * n)) * E2v C₁ B₁ n d :=
          mul_le_mul_of_nonneg_right (sum_abs_lam hK hp0 (by linarith) hE i) hE2
      _ ≤ (2 * Q * (K * p * n)) * E2v C₁ B₁ n d :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkQ (by positivity)) hE2
      _ = _ := by ring
  have hX' : |∑ j ∈ tailSet n (v.val + 1), lam p H i j| ≤
      2 * Q * (K * Real.sqrt (p * n * Real.log n) + p) :=
    le_trans hX (mul_le_mul_of_nonneg_right hkQ (by positivity))
  have hY' : |∑ j ∈ tailSet n (v.val + 1), lam p H i j * lam p H v j| ≤
      4 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) :=
    le_trans hY (mul_le_mul_of_nonneg_right hk2 (by positivity))
  have hzY : |zp p * ∑ j ∈ tailSet n (v.val + 1), lam p H i j * lam p H v j| ≤
      Q * (4 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p)) := by
    rw [abs_mul, abs_of_nonneg hz0]
    exact mul_le_mul (by linarith) hY' (abs_nonneg _) hQ
  rw [hsum]
  unfold Tmd
  have hdi : 0 ≤ 1 / (d : ℝ) := by positivity
  calc _ ≤ |1 / (d : ℝ) * (∑ j ∈ tailSet n (v.val + 1), lam p H i j +
        zp p * ∑ j ∈ tailSet n (v.val + 1), lam p H i j * lam p H v j)| +
        |∑ j, lam p H i j * η j| := abs_add_le _ _
    _ ≤ 1 / (d : ℝ) * (2 * Q * (K * Real.sqrt (p * n * Real.log n) + p) +
          Q * (4 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p))) +
        E2v C₁ B₁ n d * (2 * Q * (K * p * n)) := by
        rw [abs_mul, abs_of_nonneg hdi]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hdi) hZ
        exact le_trans (abs_add_le _ _) (add_le_add hX' hzY)
    _ = _ := by ring
lemma P1_bound (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (hr1 : rr n d ≤ 1)
    (hn : 1 ≤ (n : ℝ) * Real.log n) (hd : 0 < d) :
    ∑ i, ∑ j, rbtM p d H v W i j ^ 2 * e i * e j - qfMeanY (rbtKap p d H v W) e ≤
      d / 4 * Q * (n * (Ebd Q C₁ B₁ n d * Tmd K Q C₁ B₁ p n d)) +
        d / 4 * (n * (n * (GR K Q n d * Ebd Q C₁ B₁ n d ^ 2))) := by
  have hz := rbf52_zp p hp0 hp1
  have hz0 : 0 ≤ zp p := by linarith [hz.1]
  have hQ : 0 ≤ Q := by linarith
  have hE : InEw K n p H := hyp.1
  have hW := hyp.2.2.1
  have hE2 := E2v_nonneg C₁ hC B₁ n d
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr0 := rr_nonneg n d
  have hEb0 : 0 ≤ Ebd Q C₁ B₁ n d := by unfold Ebd; positivity
  have hTm0 : 0 ≤ Tmd K Q C₁ B₁ p n d := by unfold Tmd; positivity
  have hgam0 : 0 ≤ gam K Q n d := by unfold gam; positivity
  have hGR0 : 0 ≤ GR K Q n d := by unfold GR; positivity
  have heb : ∀ i, |e i| ≤ Ebd Q C₁ B₁ n d := fun i => e_abs hp0 hp1 Q hzQ hyp hC i
  set R : Fin n → Fin n → ℝ := fun i j =>
    (Gm p d H v W i j - lam p H i j) * (Gm p d H v W i j + lam p H i j) -
      (gS p d H v W i j - lam p H i j * (lam p H i j - zp p)) with hR
  have hpt : ∀ i j, (if v < i ∧ v < j ∧ i ≠ j then
      d / 4 * (Gm p d H v W i j ^ 2 - gS p d H v W i j) else 0) * e i * e j =
      d / 4 * zp p * (lam p H i j * e i * e j) +
        (if v < i ∧ v < j ∧ i ≠ j then d / 4 * R i j else 0) * e i * e j := by
    intro i j
    by_cases h : v < i ∧ v < j ∧ i ≠ j
    · rw [if_pos h, if_pos h]; simp only [hR]; ring
    · rw [if_neg h, if_neg h]
      have : lam p H i j * e i * e j = 0 := by
        by_cases hi : v < i
        · by_cases hj : v < j
          · have hij : i = j := by
              by_contra hne; exact h ⟨hi, hj, hne⟩
            subst hij; rw [lam_self]; ring
          · rw [(hyp.2.2.2.1 j hj).2.1]; ring
        · rw [(hyp.2.2.2.1 i hi).2.1]; ring
      rw [this]; ring
  rw [P1_eq]
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA : |∑ i, ∑ j, lam p H i j * e i * e j| ≤
      n * (Ebd Q C₁ B₁ n d * Tmd K Q C₁ B₁ p n d) := by
    have : ∑ i, ∑ j, lam p H i j * e i * e j = ∑ i, e i * ∑ j, lam p H i j * e j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this]
    calc |∑ i, e i * ∑ j, lam p H i j * e j| ≤ ∑ i, |e i * ∑ j, lam p H i j * e j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, Ebd Q C₁ B₁ n d * Tmd K Q C₁ B₁ p n d := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          by_cases hi : v < i
          · exact mul_le_mul (heb i) (lam_e_row hK hp0 hp1 Q hzQ hyp hC i hi) (abs_nonneg _)
              hEb0
          · rw [(hyp.2.2.2.1 i hi).2.1, abs_zero, zero_mul]; positivity
      _ = _ := by simp
  have hA' : d / 4 * zp p * ∑ i, ∑ j, lam p H i j * e i * e j ≤
      d / 4 * Q * (n * (Ebd Q C₁ B₁ n d * Tmd K Q C₁ B₁ p n d)) := by
    have h1 := le_abs_self (∑ i, ∑ j, lam p H i j * e i * e j)
    have h2 : 0 ≤ d / 4 * zp p := by positivity
    calc d / 4 * zp p * ∑ i, ∑ j, lam p H i j * e i * e j ≤
        d / 4 * zp p * |∑ i, ∑ j, lam p H i j * e i * e j| := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ d / 4 * Q * |∑ i, ∑ j, lam p H i j * e i * e j| :=
          mul_le_mul_of_nonneg_right (by gcongr; linarith) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  have hRb : ∀ i j, v < i → v < j → i ≠ j → |R i j| ≤ GR K Q n d := by
    intro i j hi hj hij
    have hG := Gm_sub hK hp0 hp1 hE hW Q hzQ hr1 hn hd i j hi hj hij
    have hl := abs_lam_le p hp0 hp1 H i j
    have hx := x_bound hW i j hi hj hij
    obtain ⟨-, hg⟩ := lamS_expand p hp0 hp1 d H v.val W i j hij Q hzQ (le_trans hx hr1)
    have hg' : |gS p d H v W i j - lam p H i j * (lam p H i j - zp p)| ≤
        10 * (2 * Q + 1) ^ 3 * rr n d := by
      unfold gS
      exact le_trans hg (mul_le_mul_of_nonneg_left hx (by positivity))
    have hGp : |Gm p d H v W i j + lam p H i j| ≤ gam K Q n d + 2 * Q := by
      have : Gm p d H v W i j + lam p H i j = (Gm p d H v W i j - lam p H i j) + 2 * lam p H i j := by
        ring
      rw [this]
      calc _ ≤ |Gm p d H v W i j - lam p H i j| + |2 * lam p H i j| := abs_add_le _ _
        _ ≤ gam K Q n d + 2 * Q := by
            rw [abs_mul, abs_two]; unfold gam; linarith
    have hGm : |Gm p d H v W i j - lam p H i j| ≤ gam K Q n d := by unfold gam; exact hG
    simp only [hR]
    unfold GR
    calc _ ≤ |(Gm p d H v W i j - lam p H i j) * (Gm p d H v W i j + lam p H i j)| +
          |gS p d H v W i j - lam p H i j * (lam p H i j - zp p)| := abs_sub _ _
      _ ≤ gam K Q n d * (gam K Q n d + 2 * Q) + 10 * (2 * Q + 1) ^ 3 * rr n d := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul hGm hGp (abs_nonneg _) hgam0) hg'
  have hB : ∑ i, ∑ j, (if v < i ∧ v < j ∧ i ≠ j then d / 4 * R i j else 0) * e i * e j ≤
      d / 4 * (n * (n * (GR K Q n d * Ebd Q C₁ B₁ n d ^ 2))) := by
    have hpt2 : ∀ i j, (if v < i ∧ v < j ∧ i ≠ j then d / 4 * R i j else 0) * e i * e j ≤
        d / 4 * (GR K Q n d * Ebd Q C₁ B₁ n d ^ 2) := by
      intro i j
      have hee : |e i * e j| ≤ Ebd Q C₁ B₁ n d ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (heb i) (heb j) (abs_nonneg _) hEb0
      by_cases h : v < i ∧ v < j ∧ i ≠ j
      · rw [if_pos h]
        have hr := hRb i j h.1 h.2.1 h.2.2
        have : d / 4 * R i j * e i * e j = d / 4 * (R i j * (e i * e j)) := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc R i j * (e i * e j) ≤ |R i j * (e i * e j)| := le_abs_self _
          _ = |R i j| * |e i * e j| := abs_mul _ _
          _ ≤ GR K Q n d * Ebd Q C₁ B₁ n d ^ 2 := mul_le_mul hr hee (abs_nonneg _) hGR0
      · rw [if_neg h]; simp only [zero_mul]; positivity
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, d / 4 * (GR K Q n d * Ebd Q C₁ B₁ n d ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt2 i j
      _ = _ := by simp; ring
  linarith
end P1
end RBH
open MeasureTheory
namespace RBH
open RGGThreshold
noncomputable def tj {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (v r j : Fin n) : ℝ :=
  if v < j then 1 / 2 * (lam p H r j * lam p H v j) else 0
noncomputable def Uj (K Q C₁ : ℝ) (B₁ : ℕ) {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n))
    (v : Fin n) (m : Fin n → ℝ) (r j : Fin n) : ℝ :=
  Real.sqrt d / 2 * (2 * Q * rho n d * (|lam p H r j| * |lam p H v j|) +
    E1v C₁ B₁ n d * |lam p H r j| + gam K Q n d * |m j|)
noncomputable def SUd (K Q C₁ : ℝ) (B₁ : ℕ) (p : ℝ) (n d : ℕ) : ℝ :=
  Real.sqrt d / 2 * (2 * Q * rho n d * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
    E1v C₁ B₁ n d * (2 * Q * (K * p * n)) +
    gam K Q n d * (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) + n * E1v C₁ B₁ n d))
noncomputable def UMd (K Q C₁ : ℝ) (B₁ : ℕ) (n d : ℕ) : ℝ :=
  Real.sqrt d / 2 * (2 * Q * rho n d * (Q * Q) + E1v C₁ B₁ n d * Q +
    gam K Q n d * (Q * (1 / Real.sqrt d + 2 * Q * rho n d) + E1v C₁ B₁ n d))
noncomputable def Abd (K Q p : ℝ) (n : ℕ) : ℝ :=
  3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n))
noncomputable def dmd (Q C₁ : ℝ) (B₁ n d : ℕ) : ℝ := Q * (2 * Q * rho n d) + E1v C₁ B₁ n d
noncomputable def dsd (Q C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  E2v C₁ B₁ n d + dmd Q C₁ B₁ n d * (2 * Q / Real.sqrt d + dmd Q C₁ B₁ n d)
noncomputable def Btd (K Q p : ℝ) (n : ℕ) : ℝ := 3 / 4 * Q ^ 4 * (K * p ^ 2 * n)
noncomputable def sBd (Q : ℝ) (d : ℕ) : ℝ := (1 + Q * (2 * Q)) / d
noncomputable def Dlt (K Q C₁ : ℝ) (B₁ : ℕ) (p : ℝ) (n d : ℕ) : ℝ :=
  2 * dsd Q C₁ B₁ n d * ((Abd K Q p n + SUd K Q C₁ B₁ p n d) ^ 2 + 2 * Btd K Q p n +
      2 * UMd K Q C₁ B₁ n d * SUd K Q C₁ B₁ p n d) +
    2 * sBd Q d * (SUd K Q C₁ B₁ p n d * (2 * Abd K Q p n + SUd K Q C₁ B₁ p n d) +
      (UMd K Q C₁ B₁ n d + Q ^ 2) * SUd K Q C₁ B₁ p n d)
section P2
variable {K C₁ : ℝ} {B₁ : ℕ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
  {W : Fin n → Fin n → ℝ} {m e f : Fin n → ℝ}
lemma Mm_pt2 (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (hr1 : rr n d ≤ 1)
    (hn : 1 ≤ (n : ℝ) * Real.log n) (hd : 0 < d) (i : Fin n) (hi : v < i) (j : Fin n) :
    |rbtM p d H v W i j * m j - tj p H v i j| ≤ Uj K Q C₁ B₁ p d H v m i j := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hE : InEw K n p H := hyp.1
  have hW := hyp.2.2.1
  have hE1 := E1v_nonneg C₁ hC B₁ n d
  have hρ := rho_nonneg n d
  have hr0 := rr_nonneg n d
  have hgam0 : 0 ≤ gam K Q n d := by unfold gam; positivity
  have hU0 : 0 ≤ Uj K Q C₁ B₁ p d H v m i j := by unfold Uj; positivity
  by_cases hj : v < j
  · by_cases hij : i = j
    · subst hij
      rw [rbtM_eq, if_neg (fun h => h.2.2 rfl)]
      simp only [tj, if_pos hj, lam_self, zero_mul, mul_zero, sub_zero, abs_zero]
      exact hU0
    · rw [rbtM_eq, if_pos ⟨hi, hj, hij⟩]
      simp only [tj, if_pos hj]
      have hG := Gm_sub hK hp0 hp1 hE hW Q hzQ hr1 hn hd i j hi hj hij
      have hmd := m_dec hp0 hp1 Q hzQ hyp hC j
      rw [if_pos hj] at hmd
      have hsdp : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
      have e : Real.sqrt d / 2 * Gm p d H v W i j * m j - 1 / 2 * (lam p H i j * lam p H v j) =
          Real.sqrt d / 2 * (lam p H i j * (m j - lam p H v j / Real.sqrt d) +
            (Gm p d H v W i j - lam p H i j) * m j) := by
        field_simp; ring
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      unfold Uj
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hmj := abs_nonneg (m j)
      have hG' : |Gm p d H v W i j - lam p H i j| ≤ gam K Q n d := by unfold gam; exact hG
      calc |lam p H i j * (m j - lam p H v j / Real.sqrt d) +
            (Gm p d H v W i j - lam p H i j) * m j|
          ≤ |lam p H i j| * |m j - lam p H v j / Real.sqrt d| +
              |Gm p d H v W i j - lam p H i j| * |m j| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |lam p H i j| * (|lam p H v j| * (2 * Q * rho n d) + E1v C₁ B₁ n d) +
              gam K Q n d * |m j| :=
            add_le_add (mul_le_mul_of_nonneg_left hmd (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hG' hmj)
        _ = _ := by ring
  · rw [rbtM_eq, if_neg (fun h => hj h.2.1)]
    simp only [tj, if_neg hj, zero_mul, sub_zero, abs_zero]
    exact hU0
lemma Usum (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (i : Fin n) (hi : v < i) :
    ∑ j, Uj K Q C₁ B₁ p d H v m i j ≤ SUd K Q C₁ B₁ p n d := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hk := kap_le p hp0 hp1
  have hk0 := kap_nonneg p hp0 (by linarith)
  have hkQ : kap p ≤ 2 * Q := by linarith
  have hk2 : kap p ^ 2 ≤ 3 * Q ^ 2 := by
    have : kap p ≤ 3 / 2 * Q := by linarith
    nlinarith
  have hE : InEw K n p H := hyp.1
  have hE1 := E1v_nonneg C₁ hC B₁ n d
  have hρ := rho_nonneg n d
  have hr0 := rr_nonneg n d
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hγ0 : 0 ≤ gam K Q n d := by unfold gam; positivity
  have hs1 : ∑ j, |lam p H i j| * |lam p H v j| ≤ 3 * Q ^ 2 * (K * p ^ 2 * n) :=
    le_trans (sum_abs_lam2 hK hp0 (by linarith) hE i v (ne_of_gt hi))
      (mul_le_mul_of_nonneg_right hk2 (by positivity))
  have hs2 : ∑ j, |lam p H i j| ≤ 2 * Q * (K * p * n) :=
    le_trans (sum_abs_lam hK hp0 (by linarith) hE i)
      (mul_le_mul_of_nonneg_right hkQ (by positivity))
  have hs3 : ∑ j, |m j| ≤ 2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho n d) +
      n * E1v C₁ B₁ n d := by
    calc ∑ j, |m j| ≤ ∑ j, (|lam p H v j| * (1 / Real.sqrt d + 2 * Q * rho n d) +
          E1v C₁ B₁ n d) := Finset.sum_le_sum fun j _ => m_abs hp0 hp1 Q hzQ hyp hC j
      _ = (∑ j, |lam p H v j|) * (1 / Real.sqrt d + 2 * Q * rho n d) + n * E1v C₁ B₁ n d := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]; simp
      _ ≤ _ := by
          have := le_trans (sum_abs_lam hK hp0 (by linarith) hE v)
            (mul_le_mul_of_nonneg_right hkQ (by positivity))
          have : 0 ≤ 1 / Real.sqrt d + 2 * Q * rho n d := by positivity
          nlinarith
  have : ∑ j, Uj K Q C₁ B₁ p d H v m i j = Real.sqrt d / 2 *
      (2 * Q * rho n d * (∑ j, |lam p H i j| * |lam p H v j|) +
        E1v C₁ B₁ n d * (∑ j, |lam p H i j|) + gam K Q n d * ∑ j, |m j|) := by
    simp only [Uj, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [this]
  unfold SUd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 2 * Q * rho n d by positivity)
  have a2 := mul_le_mul_of_nonneg_left hs2 hE1
  have a3 := mul_le_mul_of_nonneg_left hs3 hγ0
  linarith
lemma Umax (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (i j : Fin n) :
    Uj K Q C₁ B₁ p d H v m i j ≤ UMd K Q C₁ B₁ n d := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hE1 := E1v_nonneg C₁ hC B₁ n d
  have hρ := rho_nonneg n d
  have hr0 := rr_nonneg n d
  have hγ0 : 0 ≤ gam K Q n d := by unfold gam; positivity
  have l1 := abs_lam_le p hp0 hp1 H i j
  have l2 := abs_lam_le p hp0 hp1 H v j
  have hm := m_abs hp0 hp1 Q hzQ hyp hC j
  have hm' : |m j| ≤ Q * (1 / Real.sqrt d + 2 * Q * rho n d) + E1v C₁ B₁ n d := by
    have : |lam p H v j| * (1 / Real.sqrt d + 2 * Q * rho n d) ≤
        Q * (1 / Real.sqrt d + 2 * Q * rho n d) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  unfold Uj UMd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a1 : |lam p H i j| * |lam p H v j| ≤ Q * Q :=
    mul_le_mul (by linarith) (by linarith) (abs_nonneg _) hQ
  have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * Q * rho n d by positivity)
  have b2 := mul_le_mul_of_nonneg_left (show |lam p H i j| ≤ Q by linarith) hE1
  have b3 := mul_le_mul_of_nonneg_left hm' hγ0
  linarith
lemma tj_sum_abs (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hE : InEw K n p H) (hn : 1 ≤ (n : ℝ) * Real.log n) (i : Fin n) (hi : v < i) :
    |∑ j, tj p H v i j| ≤ Abd K Q p n := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hk := kap_le p hp0 hp1
  have hk0 := kap_nonneg p hp0 (by linarith)
  have hk2 : kap p ^ 2 ≤ 3 * Q ^ 2 := by
    have : kap p ≤ 3 / 2 * Q := by linarith
    nlinarith
  have : ∑ j, tj p H v i j = 1 / 2 * ∑ j ∈ tailSet n (v.val + 1), lam p H i j * lam p H v j := by
    rw [← sum_gt_tail v (fun j => lam p H i j * lam p H v j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [tj]; split_ifs <;> ring
  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := tail_lam2 hK hp0 (by linarith) hE (v.val + 1) i v (ne_of_gt hi)
  have hs1 : 1 ≤ Real.sqrt (n * Real.log n) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn
  have h2 : K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p ≤
      (K + 2) * (p * Real.sqrt (n * Real.log n)) := by
    rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hp0.le]
    nlinarith
  have h3 : kap p ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) ≤
      3 * Q ^ 2 * ((K + 2) * (p * Real.sqrt (n * Real.log n))) :=
    mul_le_mul hk2 h2 (by positivity) (by positivity)
  unfold Abd
  nlinarith
lemma tj_sq_sum (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hE : InEw K n p H) (i : Fin n) (hi : v < i) :
    ∑ j, tj p H v i j ^ 2 ≤ Btd K Q p n := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hk := kap_le p hp0 hp1
  have hk0 := kap_nonneg p hp0 (by linarith)
  have hk2 : kap p ^ 2 ≤ 3 * Q ^ 2 := by
    have : kap p ≤ 3 / 2 * Q := by linarith
    nlinarith
  have hs1 : ∑ j, |lam p H i j| * |lam p H v j| ≤ 3 * Q ^ 2 * (K * p ^ 2 * n) :=
    le_trans (sum_abs_lam2 hK hp0 (by linarith) hE i v (ne_of_gt hi))
      (mul_le_mul_of_nonneg_right hk2 (by positivity))
  have hpt : ∀ j, tj p H v i j ^ 2 ≤ Q ^ 2 / 4 * (|lam p H i j| * |lam p H v j|) := by
    intro j
    have l1 := abs_lam_le p hp0 hp1 H i j
    have l2 := abs_lam_le p hp0 hp1 H v j
    have hprod : |lam p H i j| * |lam p H v j| ≤ Q ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (abs_nonneg _) hQ
    have hp0' : 0 ≤ |lam p H i j| * |lam p H v j| := by positivity
    simp only [tj]
    split_ifs
    · have : (1 / 2 * (lam p H i j * lam p H v j)) ^ 2 =
          1 / 4 * ((|lam p H i j| * |lam p H v j|) * (|lam p H i j| * |lam p H v j|)) := by
        rw [← abs_mul, ← sq, sq_abs]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hprod hp0'
      nlinarith
    · rw [sq, zero_mul]; positivity
  calc ∑ j, tj p H v i j ^ 2 ≤ ∑ j, Q ^ 2 / 4 * (|lam p H i j| * |lam p H v j|) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = Q ^ 2 / 4 * ∑ j, |lam p H i j| * |lam p H v j| := by rw [Finset.mul_sum]
    _ ≤ Q ^ 2 / 4 * (3 * Q ^ 2 * (K * p ^ 2 * n)) :=
        mul_le_mul_of_nonneg_left hs1 (by positivity)
    _ = _ := by unfold Btd; ring
lemma tj_abs (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (i j : Fin n) :
    2 * |tj p H v i j| ≤ Q ^ 2 := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have l1 := abs_lam_le p hp0 hp1 H i j
  have l2 := abs_lam_le p hp0 hp1 H v j
  have hprod : |lam p H i j| * |lam p H v j| ≤ Q ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (abs_nonneg _) hQ
  simp only [tj]
  split_ifs
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  · rw [abs_zero, mul_zero]; positivity
lemma sig_dev (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (hd : 0 < d) (i : Fin n) (hi : v < i) :
    |(e i - m i ^ 2) - (1 + lam p H v i * (zp p - lam p H v i)) / d| ≤ dsd Q C₁ B₁ n d := by
  have hz := rbf52_zp p hp0 hp1
  have hQ : 0 ≤ Q := by linarith [hz.1]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hE1 := E1v_nonneg C₁ hC B₁ n d
  have hρ := rho_nonneg n d
  have l1 := le_trans (abs_lam_le p hp0 hp1 H v i) hzQ
  have he := hyp.2.2.2.2.2.1 i hi
  have hmd := m_dec hp0 hp1 Q hzQ hyp hC i
  rw [if_pos hi] at hmd
  set μ := lam p H v i / Real.sqrt d with hμ
  have hmd' : |m i - μ| ≤ dmd Q C₁ B₁ n d := by
    unfold dmd
    have : |lam p H v i| * (2 * Q * rho n d) ≤ Q * (2 * Q * rho n d) :=
      mul_le_mul_of_nonneg_right l1 (by positivity)
    linarith
  have hμb : |μ| ≤ Q / Real.sqrt d := by
    rw [hμ, abs_div, abs_of_pos hsd]; exact div_le_div_of_nonneg_right l1 hsd.le
  have hsum : |m i + μ| ≤ 2 * Q / Real.sqrt d + dmd Q C₁ B₁ n d := by
    have : m i + μ = (m i - μ) + 2 * μ := by ring
    rw [this]
    calc _ ≤ |m i - μ| + |2 * μ| := abs_add_le _ _
      _ ≤ dmd Q C₁ B₁ n d + 2 * (Q / Real.sqrt d) := by
          rw [abs_mul, abs_two]; linarith
      _ = _ := by ring
  have hμ2 : μ ^ 2 = lam p H v i ^ 2 / d := by
    rw [hμ, div_pow, Real.sq_sqrt hd0.le]
  have hid : (e i - m i ^ 2) - (1 + lam p H v i * (zp p - lam p H v i)) / d =
      (e i - (1 + zp p * lam p H v i) / d) - (m i - μ) * (m i + μ) := by
    have : (m i - μ) * (m i + μ) = m i ^ 2 - lam p H v i ^ 2 / d := by rw [← hμ2]; ring
    rw [this]; field_simp; ring
  rw [hid]
  have hdm0 : 0 ≤ dmd Q C₁ B₁ n d := by unfold dmd; positivity
  unfold dsd
  calc _ ≤ |e i - (1 + zp p * lam p H v i) / d| + |(m i - μ) * (m i + μ)| := abs_sub _ _
    _ ≤ E2v C₁ B₁ n d + dmd Q C₁ B₁ n d * (2 * Q / Real.sqrt d + dmd Q C₁ B₁ n d) := by
        rw [abs_mul]
        exact add_le_add he (mul_le_mul hmd' hsum (abs_nonneg _) hdm0)
set_option maxHeartbeats 400000 in
lemma per_r (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (hr1 : rr n d ≤ 1)
    (hn : 1 ≤ (n : ℝ) * Real.log n) (hd : 0 < d) (i : Fin n) (hi : v < i) :
    |2 * ((e i - m i ^ 2) * ((∑ j, rbtM p d H v W i j * m j) ^ 2 -
        ∑ j, rbtM p d H v W i j ^ 2 * m j ^ 2)) -
      (1 + lam p H v i * (zp p - lam p H v i)) / d *
        (((∑ j, if v < j then lam p H i j * lam p H v j else 0) ^ 2 -
          ∑ j, if v < j then lam p H i j ^ 2 * lam p H v j ^ 2 else 0) / 2)| ≤
      Dlt K Q C₁ B₁ p n d := by
  have hz := rbf52_zp p hp0 hp1
  have hz0 : 0 ≤ zp p := by linarith [hz.1]
  have hQ : 0 ≤ Q := by linarith
  have hE : InEw K n p H := hyp.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hE1 := E1v_nonneg C₁ hC B₁ n d
  have hE2 := E2v_nonneg C₁ hC B₁ n d
  have hρ := rho_nonneg n d
  have hr0 := rr_nonneg n d
  have hγ0 : 0 ≤ gam K Q n d := by unfold gam; positivity
  set M := rbtM p d H v W
  set t : Fin n → ℝ := fun j => tj p H v i j with ht
  set D : Fin n → ℝ := fun j => M i j * m j - t j with hD
  set U : Fin n → ℝ := fun j => Uj K Q C₁ B₁ p d H v m i j with hU
  have hDU : ∀ j, |D j| ≤ U j := fun j => Mm_pt2 hK hp0 hp1 Q hzQ hyp hC hr1 hn hd i hi j
  have hU0 : ∀ j, 0 ≤ U j := fun j => le_trans (abs_nonneg _) (hDU j)
  have hSU := Usum hK hp0 hp1 Q hzQ hyp hC i hi
  have hUM : ∀ j, U j ≤ UMd K Q C₁ B₁ n d := fun j => Umax hK hp0 hp1 Q hzQ hyp hC i j
  have hSU0 : 0 ≤ SUd K Q C₁ B₁ p n d := le_trans (Finset.sum_nonneg fun j _ => hU0 j) hSU
  have hUM0 : 0 ≤ UMd K Q C₁ B₁ n d := le_trans (hU0 i) (hUM i)
  have hAb := tj_sum_abs hK hp0 hp1 Q hzQ hE hn i hi
  have hAb0 : 0 ≤ Abd K Q p n := le_trans (abs_nonneg _) hAb
  have hBt := tj_sq_sum hK hp0 hp1 Q hzQ hE i hi
  have hBt0 : 0 ≤ Btd K Q p n := le_trans (Finset.sum_nonneg fun j _ => sq_nonneg _) hBt
  have hds := sig_dev hp0 hp1 Q hzQ hyp hC hd i hi
  have hds0 : 0 ≤ dsd Q C₁ B₁ n d := le_trans (abs_nonneg _) hds
  have hA : (∑ j, if v < j then lam p H i j * lam p H v j else 0) = 2 * ∑ j, t j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ht, tj]; split_ifs <;> ring
  have hB : (∑ j, if v < j then lam p H i j ^ 2 * lam p H v j ^ 2 else 0) = 4 * ∑ j, t j ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ht, tj]; split_ifs <;> ring
  have ha : ∑ j, M i j * m j = ∑ j, t j + ∑ j, D j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hD]; ring
  have hb : ∑ j, M i j ^ 2 * m j ^ 2 = ∑ j, (t j + D j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hD]; ring
  rw [hA, hB, ha, hb]
  set T := ∑ j, t j
  set S := ∑ j, D j
  set T2 := ∑ j, t j ^ 2
  set b := ∑ j, (t j + D j) ^ 2
  set σ := e i - m i ^ 2
  set s := (1 + lam p H v i * (zp p - lam p H v i)) / d
  have hS : |S| ≤ SUd K Q C₁ B₁ p n d :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun j _ => hDU j) hSU)
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hbB : b ≤ 2 * Btd K Q p n + 2 * UMd K Q C₁ B₁ n d * SUd K Q C₁ B₁ p n d := by
    have h1 : b ≤ ∑ j, (2 * t j ^ 2 + 2 * (U j * U j)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := abs_le.mp (hDU j)
      nlinarith [sq_nonneg (t j - D j), hU0 j]
    have h2 : ∑ j, U j * U j ≤ UMd K Q C₁ B₁ n d * SUd K Q C₁ B₁ p n d := by
      calc ∑ j, U j * U j ≤ ∑ j, UMd K Q C₁ B₁ n d * U j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hUM j) (hU0 j)
        _ = UMd K Q C₁ B₁ n d * ∑ j, U j := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hSU hUM0
    have h3 : ∑ j, (2 * t j ^ 2 + 2 * (U j * U j)) = 2 * T2 + 2 * ∑ j, U j * U j := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hbT : |b - T2| ≤ (UMd K Q C₁ B₁ n d + Q ^ 2) * SUd K Q C₁ B₁ p n d := by
    have : b - T2 = ∑ j, D j * (2 * t j + D j) := by
      simp only [b, T2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this]
    calc _ ≤ ∑ j, |D j * (2 * t j + D j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (UMd K Q C₁ B₁ n d + Q ^ 2) * U j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have h1 : |2 * t j + D j| ≤ Q ^ 2 + UMd K Q C₁ B₁ n d := by
            have := tj_abs (H := H) (v := v) hp0 hp1 Q hzQ i j
            calc _ ≤ |2 * t j| + |D j| := abs_add_le _ _
              _ ≤ Q ^ 2 + UMd K Q C₁ B₁ n d := by
                  rw [abs_mul, abs_two]; simp only [ht]
                  linarith [hDU j, hUM j]
          calc |D j| * |2 * t j + D j| ≤ U j * (Q ^ 2 + UMd K Q C₁ B₁ n d) :=
                mul_le_mul (hDU j) h1 (abs_nonneg _) (hU0 j)
            _ = _ := by ring
      _ = (UMd K Q C₁ B₁ n d + Q ^ 2) * ∑ j, U j := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSU (by positivity)
  have haT : |(T + S) ^ 2 - T ^ 2| ≤
      SUd K Q C₁ B₁ p n d * (2 * Abd K Q p n + SUd K Q C₁ B₁ p n d) := by
    have : (T + S) ^ 2 - T ^ 2 = S * (2 * T + S) := by ring
    rw [this, abs_mul]
    apply mul_le_mul hS _ (abs_nonneg _) hSU0
    calc |2 * T + S| ≤ |2 * T| + |S| := abs_add_le _ _
      _ ≤ 2 * Abd K Q p n + SUd K Q C₁ B₁ p n d := by rw [abs_mul, abs_two]; linarith
  have hab : |(T + S) ^ 2 - b| ≤ (Abd K Q p n + SUd K Q C₁ B₁ p n d) ^ 2 + 2 * Btd K Q p n +
      2 * UMd K Q C₁ B₁ n d * SUd K Q C₁ B₁ p n d := by
    have h1 : |T + S| ≤ Abd K Q p n + SUd K Q C₁ B₁ p n d :=
      le_trans (abs_add_le _ _) (add_le_add hAb hS)
    have h2 : (T + S) ^ 2 ≤ (Abd K Q p n + SUd K Q C₁ B₁ p n d) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc |(T + S) ^ 2 - b| ≤ |(T + S) ^ 2| + |b| := abs_sub _ _
      _ = (T + S) ^ 2 + b := by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hb0]
      _ ≤ _ := by linarith
  have hs : |s| ≤ sBd Q d := by
    have l1 := le_trans (abs_lam_le p hp0 hp1 H v i) hzQ
    have hzl : |zp p - lam p H v i| ≤ 2 * Q := by
      calc |zp p - lam p H v i| ≤ |zp p| + |lam p H v i| := abs_sub _ _
        _ ≤ 2 * Q := by rw [abs_of_nonneg hz0]; linarith
    unfold sBd
    simp only [s]
    rw [abs_div, abs_of_pos hd0]
    apply div_le_div_of_nonneg_right _ hd0.le
    calc _ ≤ |1| + |lam p H v i * (zp p - lam p H v i)| := abs_add_le _ _
      _ ≤ 1 + Q * (2 * Q) := by
          rw [abs_one, abs_mul]
          have := mul_le_mul l1 hzl (abs_nonneg _) hQ
          linarith
  have hs0 : 0 ≤ sBd Q d := le_trans (abs_nonneg _) hs
  have hid : 2 * (σ * ((T + S) ^ 2 - b)) - s * (((2 * T) ^ 2 - 4 * T2) / 2) =
      2 * ((σ - s) * ((T + S) ^ 2 - b)) + 2 * (s * (((T + S) ^ 2 - T ^ 2) - (b - T2))) := by
    ring
  rw [hid]
  unfold Dlt
  have k1 : |2 * ((σ - s) * ((T + S) ^ 2 - b))| ≤ 2 * dsd Q C₁ B₁ n d *
      ((Abd K Q p n + SUd K Q C₁ B₁ p n d) ^ 2 + 2 * Btd K Q p n +
        2 * UMd K Q C₁ B₁ n d * SUd K Q C₁ B₁ p n d) := by
    rw [abs_mul, abs_two, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hds hab (abs_nonneg _) hds0) (by norm_num)
  have k2 : |2 * (s * (((T + S) ^ 2 - T ^ 2) - (b - T2)))| ≤ 2 * sBd Q d *
      (SUd K Q C₁ B₁ p n d * (2 * Abd K Q p n + SUd K Q C₁ B₁ p n d) +
        (UMd K Q C₁ B₁ n d + Q ^ 2) * SUd K Q C₁ B₁ p n d) := by
    rw [abs_mul, abs_two, abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul hs _ (abs_nonneg _) hs0
    exact le_trans (abs_sub _ _) (add_le_add haT hbT)
  exact le_trans (abs_add_le _ _) (add_le_add k1 k2)
lemma P2_bound (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (hr1 : rr n d ≤ 1)
    (hn : 1 ≤ (n : ℝ) * Real.log n) (hd : 0 < d) (hDl : 0 ≤ Dlt K Q C₁ B₁ p n d) :
    2 * ∑ i, (e i - m i ^ 2) * ((∑ j, rbtM p d H v W i j * m j) ^ 2 -
        ∑ j, rbtM p d H v W i j ^ 2 * m j ^ 2) ≤
      rbtT3 p H v / d + n * Dlt K Q C₁ B₁ p n d := by
  rw [T3_eq, Finset.sum_div, Finset.mul_sum]
  have hpt : ∀ i, 2 * ((e i - m i ^ 2) * ((∑ j, rbtM p d H v W i j * m j) ^ 2 -
        ∑ j, rbtM p d H v W i j ^ 2 * m j ^ 2)) -
      (if v < i then (1 + lam p H v i * (zp p - lam p H v i)) *
        (((∑ j, if v < j then lam p H i j * lam p H v j else 0) ^ 2 -
          ∑ j, if v < j then lam p H i j ^ 2 * lam p H v j ^ 2 else 0) / 2) else 0) / d ≤
      Dlt K Q C₁ B₁ p n d := by
    intro i
    by_cases hi : v < i
    · rw [if_pos hi]
      have := per_r hK hp0 hp1 Q hzQ hyp hC hr1 hn hd i hi
      have e : (1 + lam p H v i * (zp p - lam p H v i)) *
          (((∑ j, if v < j then lam p H i j * lam p H v j else 0) ^ 2 -
            ∑ j, if v < j then lam p H i j ^ 2 * lam p H v j ^ 2 else 0) / 2) / d =
          (1 + lam p H v i * (zp p - lam p H v i)) / d *
          (((∑ j, if v < j then lam p H i j * lam p H v j else 0) ^ 2 -
            ∑ j, if v < j then lam p H i j ^ 2 * lam p H v j ^ 2 else 0) / 2) := by ring
      rw [e]
      exact le_trans (le_abs_self _) this
    · rw [if_neg hi, (hyp.2.2.2.1 i hi).1, (hyp.2.2.2.1 i hi).2.1]
      simp only [zero_div, sub_zero]
      have : (0 : ℝ) - 0 ^ 2 = 0 := by ring
      rw [this, zero_mul, mul_zero]; exact hDl
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith
end P2
end RBH
open MeasureTheory
open RBH RGGThreshold in
theorem solution : ∀ (K C₁ : ℝ) (B₁ n : ℕ) (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ) (Q : ℝ),
    let rr : ℝ := Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d)
    let rho : ℝ := 10 * Real.sqrt (n * Real.log n) / d
    let E1 : ℝ := C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)
    let E2 : ℝ := C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)
    let gam : ℝ := 300 * Q ^ 4 * (K + 2) * rr
    let GR : ℝ := gam * (gam + 2 * Q) + 10 * (2 * Q + 1) ^ 3 * rr
    let Ebd : ℝ := (1 + Q * Q) / d + E2
    let Tmd : ℝ := (2 * Q * (K * Real.sqrt (p * n * Real.log n) + p) +
      Q * (4 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p))) / d +
      E2 * (2 * Q * (K * p * n))
    let SUd : ℝ := Real.sqrt d / 2 * (2 * Q * rho * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
      E1 * (2 * Q * (K * p * n)) +
      gam * (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho) + n * E1))
    let UMd : ℝ := Real.sqrt d / 2 * (2 * Q * rho * (Q * Q) + E1 * Q +
      gam * (Q * (1 / Real.sqrt d + 2 * Q * rho) + E1))
    let Abd : ℝ := 3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n))
    let dmd : ℝ := Q * (2 * Q * rho) + E1
    let dsd : ℝ := E2 + dmd * (2 * Q / Real.sqrt d + dmd)
    let Btd : ℝ := 3 / 4 * Q ^ 4 * (K * p ^ 2 * n)
    let sBd : ℝ := (1 + Q * (2 * Q)) / d
    let Dlt : ℝ := 2 * dsd * ((Abd + SUd) ^ 2 + 2 * Btd + 2 * UMd * SUd) +
      2 * sBd * (SUd * (2 * Abd + SUd) + (UMd + Q ^ 2) * SUd)
    0 ≤ K → 0 < p → p ≤ 1 / 3 → zp p + 1 ≤ Q → RbtHyp K C₁ B₁ p d H v W m e f → 0 ≤ C₁ →
    rr ≤ 1 → 1 ≤ (n : ℝ) * Real.log n → 0 < d →
    2 * ∑ i, (e i - m i ^ 2) * ((∑ j, rbtM p d H v W i j * m j) ^ 2 -
        ∑ j, rbtM p d H v W i j ^ 2 * m j ^ 2) ≤ rbtT3 p H v / d + n * Dlt := by
  intro K C₁ B₁ n p d H v W m e f Q
  intro rr rho E1 E2 gam GR Ebd Tmd SUd UMd Abd dmd dsd Btd sBd Dlt
  intro hK hp0 hp1 hzQ hyp hC hr1 hn hd
  have hDl : 0 ≤ RBH.Dlt K Q C₁ B₁ p n d := by
    have h1 := E1v_nonneg C₁ hC B₁ n d
    have h2 := E2v_nonneg C₁ hC B₁ n d
    have h3 := rho_nonneg n d
    have hQ : 0 ≤ Q := by linarith [(rbf52_zp p hp0 hp1).1]
    have h4 : 0 ≤ RBH.gam K Q n d := by
      have := rr_nonneg n d; unfold RBH.gam; positivity
    unfold RBH.Dlt RBH.dsd RBH.dmd RBH.Abd RBH.SUd RBH.Btd RBH.UMd RBH.sBd
    positivity
  exact P2_bound hK hp0 hp1 Q hzQ hyp hC hr1 hn hd hDl
