-- Prove2me | solution 1 for RGGThreshold.rbt_f1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:48:58.755754+00:00
-- url     : https://prove2.me/submissions/9cf4d3f3-e19d-4234-a00c-60624c142e8b

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf
import Theorems.hex_3a.hex_b7.Thm_RGGThreshold_rbf52_zp
import Theorems.hex_6c.hex_e7.Thm_RGGThreshold_rbt_flam

open MeasureTheory
namespace RBJ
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

end RBJ

open MeasureTheory
namespace RBJ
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

end RBJ

open MeasureTheory
namespace RBJ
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

end RBJ

open MeasureTheory
namespace RBJ
open RGGThreshold

noncomputable def E1v (C₁ : ℝ) (B₁ n d : ℕ) : ℝ :=
  C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)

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

end Agg

end RBJ

open MeasureTheory Filter Topology
namespace RBJ
open RGGThreshold

lemma eventually_logpow_le (c : ℝ) (a : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * Real.log n ^ a ≤ n := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 a one_ne_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n ^ a / (1 * (n : ℝ) + 0)) atTop (𝓝 0) :=
    h.comp tendsto_natCast_atTop_atTop
  have hc : (0 : ℝ) < 1 / (|c| + 1) := by positivity
  have h3 := (h2.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h3
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h4, h5⟩ := hN n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [one_mul, add_zero] at h4
  rw [div_lt_iff₀ hn0] at h4
  have hL : 0 ≤ Real.log n ^ a := pow_nonneg (Real.log_natCast_nonneg n) a
  have : Real.log n ^ a * (|c| + 1) ≤ n := by
    have hcp : (0 : ℝ) < |c| + 1 := by positivity
    have e : 1 / (|c| + 1) * (n : ℝ) * (|c| + 1) = n := by field_simp
    have := mul_lt_mul_of_pos_right h4 hcp
    linarith
  have hc' : c ≤ |c| + 1 := by linarith [le_abs_self c]
  nlinarith

lemma log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma range_facts (C : ℝ) (B : ℕ) (n : ℕ) (p : ℝ) (d : ℕ) (hn : 3 ≤ n) (hC : 1 ≤ C)
    (hR : RbtRange C B n p d) :
    0 < p ∧ p ≤ 1 / 3 ∧ 1 ≤ (n : ℝ) * p ^ 5 ∧ Real.log n ^ (5 * B) ≤ (n : ℝ) * p ^ 5 ∧
      C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d ∧ (n : ℝ) ^ 3 * p ^ 3 ≤ d ∧
      (n : ℝ) ^ 12 ≤ (d : ℝ) ^ 5 ∧ 3 ≤ d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hR
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL1 : 1 ≤ Real.log n := log_ge_one hn
  have hLB : 1 ≤ Real.log n ^ B := one_le_pow₀ hL1
  have hr : (0 : ℝ) < (n : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hp0 : 0 < p := lt_of_lt_of_le (mul_pos hr (by linarith)) h1
  have hr5 : ((n : ℝ) ^ (-(1 / 5 : ℝ))) ^ 5 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    exact Real.rpow_neg_one _
  have hp5 : (n : ℝ)⁻¹ * Real.log n ^ (5 * B) ≤ p ^ 5 := by
    have := pow_le_pow_left₀ (by positivity) h1 5
    rw [mul_pow, hr5, ← pow_mul, mul_comm B 5] at this
    exact this
  have hnp : Real.log n ^ (5 * B) ≤ (n : ℝ) * p ^ 5 := by
    have := mul_le_mul_of_nonneg_left hp5 hn0.le
    rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at this
    exact this
  have hd5 : (n : ℝ) ^ 12 ≤ (d : ℝ) ^ 5 := by
    have := pow_le_pow_left₀ (by positivity) h4 5
    rw [← Real.rpow_natCast ((n : ℝ) ^ (12 / 5 : ℝ)), ← Real.rpow_mul hn0.le] at this
    norm_num at this
    exact_mod_cast this
  have hd3 : 3 ≤ d := by
    have h12 : (3 : ℝ) ^ 12 ≤ (n : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) 12
    have : (3 : ℝ) ^ 5 ≤ (d : ℝ) ^ 5 := by nlinarith
    have : (3 : ℝ) ≤ d := (pow_le_pow_iff_left₀ (by norm_num) (Nat.cast_nonneg _) (by norm_num)).mp this
    exact_mod_cast this
  exact ⟨hp0, h2, le_trans (one_le_pow₀ hL1) hnp, hnp, h3, h5, hd5, hd3⟩

lemma zp_le_Q (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hnp : 1 ≤ (n : ℝ) * p) :
    zp p + 1 ≤ Real.log n + 3 := by
  obtain ⟨-, h2, -⟩ := rbf52_zp p hp0 hp1
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h | h
    · exact h
    · rw [← h] at hnp; linarith
  have h1p : 1 / p ≤ n := by rw [div_le_iff₀ hp0]; linarith
  have hlog : Real.log (1 / p) ≤ Real.log n := Real.log_le_log (by positivity) h1p
  have hL0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hs : Real.sqrt (2 * Real.log (1 / p)) ≤ Real.log n + 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

end RBJ

open MeasureTheory
namespace RBJ
open RGGThreshold

lemma rr_eq (n d : ℕ) (hd : 0 < d) :
    rr n d = 10 * Real.sqrt (n * Real.log n) / Real.sqrt d := by
  unfold rr
  rw [show Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d) =
    10 * Real.sqrt (n * Real.log n) * (Real.sqrt d / d) by ring, Real.sqrt_div_self']
  ring

lemma rho_eq (n d : ℕ) (hd : 0 < d) : rho n d = rr n d / Real.sqrt d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  unfold rho rr
  field_simp

lemma rpow_three_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

lemma rpow_five_halves (x : ℝ) (hx : 0 ≤ x) : x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_two,
    Real.sqrt_eq_rpow]

lemma Rerr_eq (n d : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    Rerr n d p = n * Real.sqrt n * Real.sqrt p / d +
      ((n : ℝ) ^ 3 * p ^ 2 + (n : ℝ) ^ 2 * Real.sqrt n) / (d * Real.sqrt d) +
      (n : ℝ) ^ 4 * p ^ 2 / (d : ℝ) ^ 2 := by
  unfold Rerr
  rw [rpow_three_halves _ (Nat.cast_nonneg n), rpow_five_halves _ (Nat.cast_nonneg n),
    rpow_three_halves _ (Nat.cast_nonneg d), ← Real.sqrt_eq_rpow]

end RBJ

open MeasureTheory
namespace RBJ
open RGGThreshold

lemma half_sum {n : ℕ} (v : Fin n) (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then f i j else 0) =
      2 * ∑ i, ∑ j, if v < i ∧ i < j then f i j else 0 := by
  have h1 : ∀ i j, (if v < i ∧ v < j ∧ i ≠ j then f i j else 0) =
      (if v < i ∧ i < j then f i j else 0) + (if v < j ∧ j < i then f i j else 0) := by
    intro i j
    by_cases c1 : v < i ∧ i < j
    · have c2 : ¬ (v < j ∧ j < i) := fun h => lt_asymm c1.2 h.2
      have c3 : v < i ∧ v < j ∧ i ≠ j := ⟨c1.1, lt_trans c1.1 c1.2, ne_of_lt c1.2⟩
      rw [if_pos c3, if_pos c1, if_neg c2, add_zero]
    · by_cases c2 : v < j ∧ j < i
      · have c3 : v < i ∧ v < j ∧ i ≠ j := ⟨lt_trans c2.1 c2.2, c2.1, ne_of_gt c2.2⟩
        rw [if_pos c3, if_neg c1, if_pos c2, zero_add]
      · have c3 : ¬ (v < i ∧ v < j ∧ i ≠ j) := by
          rintro ⟨a, b, c⟩
          rcases lt_or_gt_of_ne c with h | h
          · exact c1 ⟨a, h⟩
          · exact c2 ⟨b, h⟩
        rw [if_neg c3, if_neg c1, if_neg c2, add_zero]
  have h2 : (∑ i, ∑ j, if v < j ∧ j < i then f i j else 0) =
      ∑ i, ∑ j, if v < i ∧ i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hf]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h1 i j))]
  simp only [Finset.sum_add_distrib]
  rw [h2]; ring

lemma sum_swap_cond {n : ℕ} (v : Fin n) (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then f j i else 0) =
      ∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then f i j else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : v < i ∧ v < j ∧ i ≠ j
  · rw [if_pos ⟨h.2.1, h.1, h.2.2.symm⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩), if_neg h]

section Main
variable {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ)

noncomputable def aV (i : Fin n) : ℝ := lam p H v i / Real.sqrt d

noncomputable def bV (i : Fin n) : ℝ := lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v

noncomputable def ghV (i j : Fin n) : ℝ :=
  lam p H i j * (zp p - lam p H i j) *
    (Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d)

noncomputable def mainV (i j : Fin n) : ℝ :=
  Real.sqrt d / 2 * (lam p H i j * aV p d H v i * aV p d H v j +
    ghV p d H v W i j * aV p d H v i * aV p d H v j +
    lam p H i j * (aV p d H v i * bV p H v W j + bV p H v W i * aV p d H v j))

noncomputable def f1 (i j : Fin n) : ℝ := lam p H v i * lam p H v j * lam p H i j

noncomputable def f2 (i j : Fin n) : ℝ :=
  lam p H v i * lam p H v j * (lam p H i j * (zp p - lam p H i j)) * Ssum p H v i j

noncomputable def f3 (i j : Fin n) : ℝ :=
  lam p H i j * lam p H v i * lam p H v j * (zp p - lam p H i j) * ipUpTo v.val W i j

noncomputable def f4 (i j : Fin n) : ℝ :=
  lam p H i j * lam p H v i * lam p H v j * (zp p - lam p H v j) * ipUpTo v.val W j v

lemma mainV_split (hd : 0 < d) (i j : Fin n) :
    mainV p d H v W i j = 1 / (2 * Real.sqrt d) * f1 p H v i j + 1 / (2 * d) * f2 p H v i j +
      1 / 2 * f3 p H v W i j + 1 / 2 * f4 p H v W i j + 1 / 2 * f4 p H v W j i := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
  unfold mainV aV bV ghV f1 f2 f3 f4
  rw [lam_symm p H j i]
  set σ := Real.sqrt d with hσ
  rw [← hsq]
  field_simp
  ring

lemma f1_symm (i j : Fin n) : f1 p H v i j = f1 p H v j i := by
  unfold f1; rw [lam_symm p H i j]; ring

lemma f2_symm (i j : Fin n) : f2 p H v i j = f2 p H v j i := by
  unfold f2; rw [lam_symm p H i j, Ssum_symm]; ring

lemma f3_symm (i j : Fin n) : f3 p H v W i j = f3 p H v W j i := by
  unfold f3; rw [lam_symm p H i j, ip_symm]; ring

lemma sum_f1 : (∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then f1 p H v i j else 0) = 2 * rbtT1 p H v := by
  rw [half_sum v _ (f1_symm p H v)]; rfl

lemma T2_eq : rbtT2 p H v = ∑ i, ∑ j, if v < i ∧ i < j then f2 p H v i j else 0 := by
  unfold rbtT2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : v < i ∧ i < j
  · rw [if_pos h]; unfold f2 Ssum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    by_cases hr : v < r
    · rw [if_pos ⟨hr, h.1, h.2⟩, if_pos hr, lam_symm p H r i, lam_symm p H r j]; ring
    · rw [if_neg (fun h' => hr h'.1), if_neg hr, mul_zero]
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun r _ => if_neg (fun h' => h ⟨h'.2.1, h'.2.2⟩))

lemma sum_f2 : (∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then f2 p H v i j else 0) = 2 * rbtT2 p H v := by
  rw [half_sum v _ (f2_symm p H v), T2_eq]

noncomputable def FA (i j r : Fin n) : ℝ :=
  lam p H i j * lam p H i r * lam p H j r * (zp p - lam p H i j) * ipUpTo v.val W i j

lemma Avert_FA : Avert p H v W = ∑ i, ∑ j, ∑ r,
    if v ≤ i ∧ i < j ∧ v ≤ r ∧ (i = v ∨ r = v) then FA p H v W i j r else 0 := rfl

lemma Avert_pt (i j r : Fin n) :
    (if v ≤ i ∧ i < j ∧ v ≤ r ∧ (i = v ∨ r = v) then FA p H v W i j r else 0) =
    (if i = v then (if v < j ∧ v < r then FA p H v W i j r else 0) else 0) +
    (if v < i ∧ i < j ∧ r = v then FA p H v W i j r else 0) := by
  by_cases hi : i = v
  · subst hi
    rw [if_pos rfl, if_neg (show ¬ (i < i ∧ i < j ∧ r = i) from fun h => lt_irrefl _ h.1), add_zero]
    by_cases hr : r = i
    · subst hr
      unfold FA; rw [lam_self]; simp
    · by_cases hj : i < j
      · by_cases hr2 : i < r
        · rw [if_pos ⟨le_refl _, hj, hr2.le, Or.inl rfl⟩, if_pos ⟨hj, hr2⟩]
        · have : ¬ i ≤ r := fun h => hr2 (lt_of_le_of_ne h (Ne.symm hr))
          rw [if_neg (fun h => this h.2.2.1), if_neg (fun h => hr2 h.2)]
      · rw [if_neg (fun h => hj h.2.1), if_neg (fun h => hj h.1)]
  · rw [if_neg hi, zero_add]
    by_cases h : v < i ∧ i < j ∧ r = v
    · rw [if_pos h, if_pos ⟨h.1.le, h.2.1, h.2.2 ▸ le_refl _, Or.inr h.2.2⟩]
    · rw [if_neg h]
      refine if_neg ?_
      rintro ⟨h1, h2, h3, h4⟩
      rcases h4 with h4 | h4
      · exact hi h4
      · exact h ⟨lt_of_le_of_ne h1 (Ne.symm hi), h2, h4⟩

lemma partA : (∑ i, ∑ j, ∑ r,
    (if i = v then (if v < j ∧ v < r then FA p H v W i j r else 0) else (0 : ℝ))) =
    ∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then f4 p H v W i j else 0 := by
  rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ v) h)]
  simp only [if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hij : i = j
  · subst hij
    rw [if_neg (show ¬ (v < i ∧ v < i ∧ i ≠ i) from fun h => h.2.2 rfl)]
    unfold FA; rw [lam_self]; simp
  · by_cases h : v < i ∧ v < j
    · rw [if_pos ⟨h.2, h.1⟩, if_pos ⟨h.1, h.2, hij⟩]
      unfold FA f4; rw [lam_symm p H j i, ip_symm v.val W v j]; ring
    · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]

lemma partB : (∑ i, ∑ j, ∑ r,
    (if v < i ∧ i < j ∧ r = v then FA p H v W i j r else (0 : ℝ))) =
    ∑ i, ∑ j, if v < i ∧ i < j then f3 p H v W i j else 0 := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  by_cases h : v < i ∧ i < j
  · rw [if_pos h, Finset.sum_eq_single v (fun b _ hb => if_neg (fun h' => hb h'.2.2))
      (fun h => absurd (Finset.mem_univ v) h), if_pos ⟨h.1, h.2, rfl⟩]
    unfold FA f3; rw [lam_symm p H i v, lam_symm p H j v]
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun r _ => if_neg (fun h' => h ⟨h'.1, h'.2.1⟩))

lemma Avert_eq :
    Avert p H v W = (∑ i, ∑ j, if v < i ∧ i < j then f3 p H v W i j else 0) +
      ∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then f4 p H v W i j else 0 := by
  rw [Avert_FA]
  simp only [Avert_pt, Finset.sum_add_distrib]
  rw [partA, partB]; ring

lemma mainV_sum (hd : 0 < d) :
    (∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then mainV p d H v W i j else 0) =
      rbtT1 p H v / Real.sqrt d + rbtT2 p H v / d + Avert p H v W := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have e : ∀ i j, (if v < i ∧ v < j ∧ i ≠ j then mainV p d H v W i j else 0) =
      1 / (2 * Real.sqrt d) * (if v < i ∧ v < j ∧ i ≠ j then f1 p H v i j else 0) +
      1 / (2 * d) * (if v < i ∧ v < j ∧ i ≠ j then f2 p H v i j else 0) +
      1 / 2 * (if v < i ∧ v < j ∧ i ≠ j then f3 p H v W i j else 0) +
      1 / 2 * (if v < i ∧ v < j ∧ i ≠ j then f4 p H v W i j else 0) +
      1 / 2 * (if v < i ∧ v < j ∧ i ≠ j then f4 p H v W j i else 0) := by
    intro i j
    by_cases h : v < i ∧ v < j ∧ i ≠ j
    · simp only [if_pos h]; exact mainV_split p d H v W hd i j
    · simp only [if_neg h]; ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => e i j))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_f1, sum_f2, sum_swap_cond v (f4 p H v W), half_sum v _ (f3_symm p H v W), Avert_eq]
  field_simp
  ring

end Main

end RBJ

open MeasureTheory
namespace RBJ
open RGGThreshold

noncomputable def cA (ω β γ : ℝ) : ℝ := β ^ 2 + γ * (ω + β) * β + γ * ω * β
noncomputable def cB (ω β γ E1 : ℝ) : ℝ := (ω + β + γ * (ω + β)) * E1
noncomputable def cC (γ E1 : ℝ) : ℝ := (1 + γ) * E1 ^ 2
noncomputable def cD (Eη ω β : ℝ) : ℝ := Eη * (ω + β) ^ 2
noncomputable def cE (Eη ω β E1 : ℝ) : ℝ := Eη * (ω + β) * E1
noncomputable def cF (Eη E1 : ℝ) : ℝ := Eη * E1 ^ 2

lemma pt_alg (G lm g η ai aj bi bj mi mj Ui Uj ω β γ Eη E1 : ℝ)
    (hG : G = lm + g + η) (hg : |g| ≤ γ * |lm|) (hη : |η| ≤ Eη)
    (hai : |ai| ≤ ω * Ui) (haj : |aj| ≤ ω * Uj)
    (hδi : |mi - ai| ≤ β * Ui + E1) (hδj : |mj - aj| ≤ β * Uj + E1)
    (hεi : |mi - ai - bi| ≤ E1) (hεj : |mj - aj - bj| ≤ E1)
    (hUi : 0 ≤ Ui) (hUj : 0 ≤ Uj) (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hE1 : 0 ≤ E1) :
    |G * mi * mj - (lm * ai * aj + g * ai * aj + lm * (ai * bj + bi * aj))| ≤
      cA ω β γ * (|lm| * Ui * Uj) + cB ω β γ E1 * (|lm| * (Ui + Uj)) + cC γ E1 * |lm| +
        cD Eη ω β * (Ui * Uj) + cE Eη ω β E1 * (Ui + Uj) + cF Eη E1 := by
  have hEη : 0 ≤ Eη := le_trans (abs_nonneg _) hη
  have hmi : |mi| ≤ (ω + β) * Ui + E1 := by
    calc |mi| = |ai + (mi - ai)| := by ring_nf
      _ ≤ |ai| + |mi - ai| := abs_add_le _ _
      _ ≤ ω * Ui + (β * Ui + E1) := add_le_add hai hδi
      _ = _ := by ring
  have hmj : |mj| ≤ (ω + β) * Uj + E1 := by
    calc |mj| = |aj + (mj - aj)| := by ring_nf
      _ ≤ |aj| + |mj - aj| := abs_add_le _ _
      _ ≤ ω * Uj + (β * Uj + E1) := add_le_add haj hδj
      _ = _ := by ring
  have key : G * mi * mj - (lm * ai * aj + g * ai * aj + lm * (ai * bj + bi * aj)) =
      lm * (ai * (mj - aj - bj) + (mi - ai - bi) * aj + (mi - ai) * (mj - aj)) +
        g * (mi * (mj - aj) + aj * (mi - ai)) + η * (mi * mj) := by
    rw [hG]; ring
  rw [key]
  have p1 : |ai * (mj - aj - bj)| ≤ ω * Ui * E1 := by
    rw [abs_mul]; exact mul_le_mul hai hεj (abs_nonneg _) (by positivity)
  have p2 : |(mi - ai - bi) * aj| ≤ E1 * (ω * Uj) := by
    rw [abs_mul]; exact mul_le_mul hεi haj (abs_nonneg _) hE1
  have p3 : |(mi - ai) * (mj - aj)| ≤ (β * Ui + E1) * (β * Uj + E1) := by
    rw [abs_mul]; exact mul_le_mul hδi hδj (abs_nonneg _) (by positivity)
  have q1 : |mi * (mj - aj)| ≤ ((ω + β) * Ui + E1) * (β * Uj + E1) := by
    rw [abs_mul]; exact mul_le_mul hmi hδj (abs_nonneg _) (by positivity)
  have q2 : |aj * (mi - ai)| ≤ ω * Uj * (β * Ui + E1) := by
    rw [abs_mul]; exact mul_le_mul haj hδi (abs_nonneg _) (by positivity)
  have r1 : |mi * mj| ≤ ((ω + β) * Ui + E1) * ((ω + β) * Uj + E1) := by
    rw [abs_mul]; exact mul_le_mul hmi hmj (abs_nonneg _) (by positivity)
  have t1 : |lm * (ai * (mj - aj - bj) + (mi - ai - bi) * aj + (mi - ai) * (mj - aj))| ≤
      |lm| * (ω * Ui * E1 + E1 * (ω * Uj) + (β * Ui + E1) * (β * Uj + E1)) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine le_trans (abs_add_three _ _ _) ?_
    linarith
  have t2 : |g * (mi * (mj - aj) + aj * (mi - ai))| ≤
      γ * |lm| * (((ω + β) * Ui + E1) * (β * Uj + E1) + ω * Uj * (β * Ui + E1)) := by
    rw [abs_mul]
    refine mul_le_mul hg ?_ (abs_nonneg _) (by positivity)
    refine le_trans (abs_add_le _ _) ?_
    linarith
  have t3 : |η * (mi * mj)| ≤ Eη * (((ω + β) * Ui + E1) * ((ω + β) * Uj + E1)) := by
    rw [abs_mul]; exact mul_le_mul hη r1 (abs_nonneg _) hEη
  calc _ ≤ |lm * (ai * (mj - aj - bj) + (mi - ai - bi) * aj + (mi - ai) * (mj - aj))| +
        |g * (mi * (mj - aj) + aj * (mi - ai))| + |η * (mi * mj)| := abs_add_three _ _ _
    _ ≤ _ := add_le_add (add_le_add t1 t2) t3
    _ = _ := by unfold cA cB cC cD cE cF; ring

lemma sum_bound {n : ℕ} (v : Fin n) (ℓ : Fin n → Fin n → ℝ) (U : Fin n → ℝ)
    (X : Fin n → Fin n → ℝ) (c A B C' D E F R Tri : ℝ)
    (hℓ0 : ∀ i j, 0 ≤ ℓ i j) (hℓs : ∀ i j, ℓ i j = ℓ j i) (hU0 : ∀ i, 0 ≤ U i)
    (hrow : ∀ i, ∑ j, ℓ i j ≤ R) (hU : ∑ i, U i ≤ R)
    (hTri : (∑ i, ∑ j, if v < i ∧ i < j then ℓ i j * U i * U j else 0) ≤ Tri)
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C') (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hX : ∀ i j, v < i → v < j → i ≠ j → X i j ≤ c * (A * (ℓ i j * U i * U j) +
      B * (ℓ i j * (U i + U j)) + C' * ℓ i j + D * (U i * U j) + E * (U i + U j) + F)) :
    (∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then X i j else 0) ≤
      c * (A * (2 * Tri) + B * (2 * R ^ 2) + C' * (n * R) + D * R ^ 2 + E * (2 * (n * R)) +
        F * n ^ 2) := by
  have hR : 0 ≤ R := le_trans (Finset.sum_nonneg (fun i _ => hU0 i)) hU
  have hSU0 : 0 ≤ ∑ i, U i := Finset.sum_nonneg (fun i _ => hU0 i)
  have step1 : (∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then X i j else 0) ≤
      ∑ i, ∑ j, c * (A * (if v < i ∧ v < j ∧ i ≠ j then ℓ i j * U i * U j else 0) +
        B * (ℓ i j * (U i + U j)) + C' * ℓ i j + D * (U i * U j) + E * (U i + U j) + F) := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    by_cases h : v < i ∧ v < j ∧ i ≠ j
    · rw [if_pos h, if_pos h]; exact hX i j h.1 h.2.1 h.2.2
    · rw [if_neg h, if_neg h]
      have := hℓ0 i j; have := hU0 i; have := hU0 j
      positivity
  have sA : (∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then ℓ i j * U i * U j else 0) ≤ 2 * Tri := by
    rw [half_sum v (fun i j => ℓ i j * U i * U j) (fun i j => by rw [hℓs]; ring)]
    linarith
  have sB1 : (∑ i, ∑ j, ℓ i j * U i) ≤ R ^ 2 := by
    calc (∑ i, ∑ j, ℓ i j * U i) = ∑ i, U i * ∑ j, ℓ i j := by
          refine Finset.sum_congr rfl (fun i _ => ?_); rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_); ring
      _ ≤ ∑ i, U i * R := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hU0 i))
      _ = (∑ i, U i) * R := by rw [Finset.sum_mul]
      _ ≤ R * R := mul_le_mul_of_nonneg_right hU hR
      _ = R ^ 2 := by ring
  have sB2 : (∑ i, ∑ j, ℓ i j * U j) ≤ R ^ 2 := by
    rw [Finset.sum_comm]
    calc (∑ j, ∑ i, ℓ i j * U j) = ∑ j, ∑ i, ℓ j i * U j := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
          rw [hℓs]
      _ ≤ R ^ 2 := sB1
  have sB : (∑ i, ∑ j, ℓ i j * (U i + U j)) ≤ 2 * R ^ 2 := by
    have : (∑ i, ∑ j, ℓ i j * (U i + U j)) = (∑ i, ∑ j, ℓ i j * U i) + ∑ i, ∑ j, ℓ i j * U j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_); ring
    linarith
  have sC : (∑ i, ∑ j, ℓ i j) ≤ n * R := by
    calc (∑ i, ∑ j, ℓ i j) ≤ ∑ _i : Fin n, R := Finset.sum_le_sum (fun i _ => hrow i)
      _ = n * R := by simp
  have sD : (∑ i, ∑ j, U i * U j) ≤ R ^ 2 := by
    rw [← Finset.sum_mul_sum]
    calc (∑ i, U i) * (∑ j, U j) ≤ R * R := mul_le_mul hU hU hSU0 hR
      _ = R ^ 2 := by ring
  have sE : (∑ i : Fin n, ∑ j : Fin n, (U i + U j)) ≤ 2 * (n * R) := by
    have : (∑ i : Fin n, ∑ j : Fin n, (U i + U j)) = 2 * (n * ∑ i, U i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [this]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := mul_le_mul_of_nonneg_left hU hn0
    linarith
  have eq2 : (∑ i, ∑ j, c * (A * (if v < i ∧ v < j ∧ i ≠ j then ℓ i j * U i * U j else 0) +
        B * (ℓ i j * (U i + U j)) + C' * ℓ i j + D * (U i * U j) + E * (U i + U j) + F)) =
      c * (A * (∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then ℓ i j * U i * U j else 0) +
        B * (∑ i, ∑ j, ℓ i j * (U i + U j)) + C' * (∑ i, ∑ j, ℓ i j) +
        D * (∑ i, ∑ j, U i * U j) + E * (∑ i : Fin n, ∑ j : Fin n, (U i + U j)) +
        F * (n : ℝ) ^ 2) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [eq2] at step1
  refine le_trans step1 (mul_le_mul_of_nonneg_left ?_ hc)
  have := mul_le_mul_of_nonneg_left sA hA
  have := mul_le_mul_of_nonneg_left sB hB
  have := mul_le_mul_of_nonneg_left sC hC
  have := mul_le_mul_of_nonneg_left sD hD
  have := mul_le_mul_of_nonneg_left sE hE
  linarith

end RBJ

open MeasureTheory
namespace RBJ
open RGGThreshold

noncomputable def gam (K Q : ℝ) (n d : ℕ) : ℝ := 2 * Q * (rr n d + Q ^ 2 * (K + 2) * rr n d)
noncomputable def Eeta (Q : ℝ) (n d : ℕ) : ℝ := 10 * (2 * Q + 1) ^ 3 * rr n d ^ 2

section QF
variable {K C₁ : ℝ} {B₁ : ℕ} {n : ℕ} {p : ℝ} {d : ℕ} {H : SimpleGraph (Fin n)} {v : Fin n}
  {W : Fin n → Fin n → ℝ} {m e f : Fin n → ℝ}

lemma gh_bound (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hE : InEw K n p H)
    (hW : projWn d v.val W) (Q : ℝ) (hzQ : zp p + 1 ≤ Q) (hn : 1 ≤ (n : ℝ) * Real.log n)
    (hd : 0 < d) (i j : Fin n) (hi : v < i) (hj : v < j) (hij : i ≠ j) :
    |ghV p d H v W i j| ≤ gam K Q n d * |lam p H i j| := by
  obtain ⟨hz, -, -⟩ := zfacts p hp0 hp1
  have hl := abs_le.mp (abs_lam_le p hp0 hp1 H i j)
  have hzl : |zp p - lam p H i j| ≤ 2 * Q := by
    rw [abs_le]; constructor <;> linarith [hl.1, hl.2]
  have hx := x_bound hW i j hi hj hij
  have hS := Ssum_bound hK hp0 (by linarith) hE v i j hij
  have hsc := S_scale K hK n d p hp0 (by linarith) hn hd
  have hk0 := kap_nonneg p hp0 (by linarith)
  have hk := kap_le p hp0 hp1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hr0 := rr_nonneg n d
  have hQ0 : 0 ≤ Q := by linarith
  have hS' : |Ssum p H v i j / Real.sqrt d| ≤ Q ^ 2 * (K + 2) * rr n d := by
    rw [abs_div, abs_of_pos hs]
    have h1 : |Ssum p H v i j| / Real.sqrt d ≤
        kap p ^ 2 * ((K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) / Real.sqrt d) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hS hs.le
    have hk2 : kap p ^ 2 ≤ (3 / 2 * Q) ^ 2 := by
      apply pow_le_pow_left₀ hk0; linarith
    have h2 : kap p ^ 2 * ((K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p) / Real.sqrt d) ≤
        (3 / 2 * Q) ^ 2 * ((K + 2) * rr n d / 10) :=
      mul_le_mul hk2 hsc (by positivity) (by positivity)
    have h3 : (3 / 2 * Q) ^ 2 * ((K + 2) * rr n d / 10) ≤ Q ^ 2 * (K + 2) * rr n d := by
      have : 0 ≤ Q ^ 2 * (K + 2) * rr n d := by positivity
      nlinarith
    linarith
  have hsum : |Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d| ≤
      rr n d + Q ^ 2 * (K + 2) * rr n d :=
    le_trans (abs_add_le _ _) (add_le_add hx hS')
  unfold ghV gam
  rw [abs_mul, abs_mul]
  calc |lam p H i j| * |zp p - lam p H i j| *
        |Real.sqrt d * ipUpTo v.val W i j + Ssum p H v i j / Real.sqrt d| ≤
      |lam p H i j| * (2 * Q) * (rr n d + Q ^ 2 * (K + 2) * rr n d) := by gcongr
    _ = _ := by ring

lemma pt_main (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (hn : 1 ≤ (n : ℝ) * Real.log n)
    (hd : 0 < d) (hr1 : rr n d ≤ 1) (i j : Fin n) (hi : v < i) (hj : v < j) (hij : i ≠ j) :
    Real.sqrt d / 2 * Gm p d H v W i j * m i * m j - mainV p d H v W i j ≤
      Real.sqrt d / 2 *
        (cA (1 / Real.sqrt d) (2 * Q * rho n d) (gam K Q n d) *
            (|lam p H i j| * |lam p H v i| * |lam p H v j|) +
          cB (1 / Real.sqrt d) (2 * Q * rho n d) (gam K Q n d) (E1v C₁ B₁ n d) *
            (|lam p H i j| * (|lam p H v i| + |lam p H v j|)) +
          cC (gam K Q n d) (E1v C₁ B₁ n d) * |lam p H i j| +
          cD (Eeta Q n d) (1 / Real.sqrt d) (2 * Q * rho n d) * (|lam p H v i| * |lam p H v j|) +
          cE (Eeta Q n d) (1 / Real.sqrt d) (2 * Q * rho n d) (E1v C₁ B₁ n d) *
            (|lam p H v i| + |lam p H v j|) +
          cF (Eeta Q n d) (E1v C₁ B₁ n d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hQ0 : 0 ≤ Q := by linarith [(zfacts p hp0 hp1).1]
  have hE1 : 0 ≤ E1v C₁ B₁ n d := by
    unfold E1v
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
  have hrho := rho_nonneg n d
  have hgam : 0 ≤ gam K Q n d := by unfold gam; have := rr_nonneg n d; positivity
  have hG := Gm_expand (K := K) (H := H) hp0 hp1 hyp.2.2.1 Q hzQ hr1 i j hi hj hij
  have ha : ∀ k : Fin n, |aV p d H v k| ≤ 1 / Real.sqrt d * |lam p H v k| := by
    intro k; unfold aV; rw [abs_div, abs_of_pos hs]; apply le_of_eq; ring
  have hδ : ∀ k : Fin n, v < k →
      |m k - aV p d H v k| ≤ 2 * Q * rho n d * |lam p H v k| + E1v C₁ B₁ n d := by
    intro k hk
    have := m_dec hp0 hp1 Q hzQ hyp hC k
    rw [if_pos hk] at this
    unfold aV; linarith [mul_comm (|lam p H v k|) (2 * Q * rho n d)]
  have hε : ∀ k : Fin n, v < k →
      |m k - aV p d H v k - bV p H v W k| ≤ E1v C₁ B₁ n d := by
    intro k hk
    have := hyp.2.2.2.2.1 k hk
    unfold aV bV E1v
    rw [show m k - lam p H v k / Real.sqrt d - lam p H v k * (zp p - lam p H v k) *
      ipUpTo v.val W k v = m k - (lam p H v k / Real.sqrt d +
        lam p H v k * (zp p - lam p H v k) * ipUpTo v.val W k v) by ring]
    exact this
  have h := pt_alg (Gm p d H v W i j) (lam p H i j) (ghV p d H v W i j)
    (Gm p d H v W i j - lam p H i j - ghV p d H v W i j) (aV p d H v i) (aV p d H v j)
    (bV p H v W i) (bV p H v W j) (m i) (m j) |lam p H v i| |lam p H v j| (1 / Real.sqrt d)
    (2 * Q * rho n d) (gam K Q n d) (Eeta Q n d) (E1v C₁ B₁ n d) (by ring)
    (gh_bound hK hp0 hp1 hyp.1 hyp.2.2.1 Q hzQ hn hd i j hi hj hij)
    (by unfold ghV Eeta; exact hG) (ha i) (ha j) (hδ i hi) (hδ j hj) (hε i hi) (hε j hj)
    (abs_nonneg _) (abs_nonneg _) (by positivity) (by positivity) hgam hE1
  have e : Real.sqrt d / 2 * Gm p d H v W i j * m i * m j - mainV p d H v W i j =
      Real.sqrt d / 2 * (Gm p d H v W i j * m i * m j -
        (lam p H i j * aV p d H v i * aV p d H v j +
          ghV p d H v W i j * aV p d H v i * aV p d H v j +
          lam p H i j * (aV p d H v i * bV p H v W j + bV p H v W i * aV p d H v j))) := by
    unfold mainV; ring
  rw [e]
  have hc : 0 ≤ Real.sqrt d / 2 := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc) ?_
  refine mul_le_mul_of_nonneg_left (le_trans h (le_of_eq ?_)) hc
  ring

lemma qf_le (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (Q : ℝ) (hzQ : zp p + 1 ≤ Q)
    (hyp : RbtHyp K C₁ B₁ p d H v W m e f) (hC : 0 ≤ C₁) (hn : 1 ≤ (n : ℝ) * Real.log n)
    (hd : 0 < d) (hr1 : rr n d ≤ 1) :
    qfMean (rbtM p d H v W) m ≤ rbtT1 p H v / Real.sqrt d + rbtT2 p H v / d + Avert p H v W +
      Real.sqrt d / 2 *
        (cA (1 / Real.sqrt d) (2 * Q * rho n d) (gam K Q n d) *
            (2 * (kap p ^ 3 * (K * p ^ 3 * n ^ 2))) +
          cB (1 / Real.sqrt d) (2 * Q * rho n d) (gam K Q n d) (E1v C₁ B₁ n d) *
            (2 * (kap p * (K * p * n)) ^ 2) +
          cC (gam K Q n d) (E1v C₁ B₁ n d) * (n * (kap p * (K * p * n))) +
          cD (Eeta Q n d) (1 / Real.sqrt d) (2 * Q * rho n d) * (kap p * (K * p * n)) ^ 2 +
          cE (Eeta Q n d) (1 / Real.sqrt d) (2 * Q * rho n d) (E1v C₁ B₁ n d) *
            (2 * (n * (kap p * (K * p * n)))) +
          cF (Eeta Q n d) (E1v C₁ B₁ n d) * n ^ 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hQ0 : 0 ≤ Q := by linarith [(zfacts p hp0 hp1).1]
  have hE1 : 0 ≤ E1v C₁ B₁ n d := by
    unfold E1v
    have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
  have hrho := rho_nonneg n d
  have hgam : 0 ≤ gam K Q n d := by unfold gam; have := rr_nonneg n d; positivity
  have hEη : 0 ≤ Eeta Q n d := by unfold Eeta; positivity
  have hp1' : p < 1 := by linarith
  have e1 : qfMean (rbtM p d H v W) m = ∑ i, ∑ j,
      if v < i ∧ v < j ∧ i ≠ j then Real.sqrt d / 2 * Gm p d H v W i j * m i * m j else 0 := by
    unfold qfMean
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [rbtM_eq]
    split_ifs <;> ring
  have e2 : (∑ i, ∑ j,
      if v < i ∧ v < j ∧ i ≠ j then Real.sqrt d / 2 * Gm p d H v W i j * m i * m j else (0 : ℝ)) =
      (∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then
        Real.sqrt d / 2 * Gm p d H v W i j * m i * m j - mainV p d H v W i j else 0) +
      ∑ i, ∑ j, if v < i ∧ v < j ∧ i ≠ j then mainV p d H v W i j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> ring
  rw [e1, e2, mainV_sum p d H v W hd]
  have hb := sum_bound v (fun i j => |lam p H i j|) (fun i => |lam p H v i|)
    (fun i j => Real.sqrt d / 2 * Gm p d H v W i j * m i * m j - mainV p d H v W i j)
    (Real.sqrt d / 2) (cA (1 / Real.sqrt d) (2 * Q * rho n d) (gam K Q n d))
    (cB (1 / Real.sqrt d) (2 * Q * rho n d) (gam K Q n d) (E1v C₁ B₁ n d))
    (cC (gam K Q n d) (E1v C₁ B₁ n d)) (cD (Eeta Q n d) (1 / Real.sqrt d) (2 * Q * rho n d))
    (cE (Eeta Q n d) (1 / Real.sqrt d) (2 * Q * rho n d) (E1v C₁ B₁ n d))
    (cF (Eeta Q n d) (E1v C₁ B₁ n d)) (kap p * (K * p * n)) (kap p ^ 3 * (K * p ^ 3 * n ^ 2))
    (fun i j => abs_nonneg _) (fun i j => by rw [lam_symm]) (fun i => abs_nonneg _)
    (fun i => sum_abs_lam hK hp0 hp1' hyp.1 i) (sum_abs_lam hK hp0 hp1' hyp.1 v)
    (by
      refine le_trans (le_of_eq ?_) (tri_lam hK hp0 hp1' hyp.1 v)
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      split_ifs
      · rw [abs_mul, abs_mul]; ring
      · rfl)
    (by positivity) (by unfold cA; positivity) (by unfold cB; positivity)
    (by unfold cC; positivity) (by unfold cD; positivity) (by unfold cE; positivity)
    (by unfold cF; positivity)
    (fun i j hi hj hij => pt_main hK hp0 hp1 Q hzQ hyp hC hn hd hr1 i j hi hj hij)
  beta_reduce at hb
  linarith

end QF

end RBJ

open MeasureTheory
namespace RBJ
open RGGThreshold

section Sc
variable {s t q w P β γ Eη E1 R Tri : ℝ}

lemma sc_mono (hs : 1 ≤ s) (ht : 0 < t) (hst : s ^ 2 * t ≤ 1) :
    t ≤ 1 ∧ s ^ 3 * t ^ 2 ≤ 1 ∧ s ^ 5 * t ^ 4 ≤ 1 := by
  have hs0 : 0 ≤ s := by linarith
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hs2 ht.le]
  have h4 : s ^ 4 * t ^ 2 ≤ 1 := by
    have : (s ^ 2 * t) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hst
    nlinarith
  have h3 : s ^ 3 * t ^ 2 ≤ 1 := by
    have : s ^ 3 * t ^ 2 ≤ s ^ 4 * t ^ 2 := by
      have : s ^ 3 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have h5 : s ^ 5 * t ^ 4 ≤ 1 := by
    have : s ^ 5 * t ^ 4 = (s ^ 4 * t ^ 2) * (s * t ^ 2) := by ring
    have hst2 : s * t ^ 2 ≤ 1 := by nlinarith
    rw [this]
    calc (s ^ 4 * t ^ 2) * (s * t ^ 2) ≤ 1 * 1 :=
          mul_le_mul h4 hst2 (by positivity) (by norm_num)
      _ = 1 := by ring
  exact ⟨ht1, h3, h5⟩

lemma tA (hs : 1 ≤ s) (ht : 0 < t) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hP : 1 ≤ P)
    (hβ0 : 0 ≤ β) (hβt : β ≤ t) (hβ : β ≤ 20 * P ^ 2 * s * t ^ 2)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 40 * P ^ 5 * s * t) (hT0 : 0 ≤ Tri) (hT : Tri ≤ 8 * P ^ 4 * q ^ 6 * s ^ 4) :
    1 / t / 2 * (cA t β γ * (2 * Tri)) ≤ 22400 * P ^ 11 * (s ^ 6 * q ^ 4 * t ^ 3) := by
  have hs0 : 0 ≤ s := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hcA : cA t β γ ≤ 2800 * P ^ 7 * (s ^ 2 * t ^ 4) := by
    unfold cA
    have b1 : β ^ 2 ≤ (20 * P ^ 2 * s * t ^ 2) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
    have b2 : γ * (t + β) * β ≤ (40 * P ^ 5 * s * t) * (2 * t) * (20 * P ^ 2 * s * t ^ 2) := by
      apply mul_le_mul _ hβ hβ0 (by positivity)
      exact mul_le_mul hγ (by linarith) (by linarith) (by positivity)
    have b3 : γ * t * β ≤ (40 * P ^ 5 * s * t) * t * (20 * P ^ 2 * s * t ^ 2) := by
      apply mul_le_mul _ hβ hβ0 (by positivity)
      exact mul_le_mul_of_nonneg_right hγ ht.le
    have hP47 : P ^ 4 ≤ P ^ 7 := pow_le_pow_right₀ hP (by norm_num)
    have : (20 * P ^ 2 * s * t ^ 2) ^ 2 ≤ 400 * P ^ 7 * (s ^ 2 * t ^ 4) := by
      have : (20 * P ^ 2 * s * t ^ 2) ^ 2 = 400 * P ^ 4 * (s ^ 2 * t ^ 4) := by ring
      rw [this]
      have : 0 ≤ s ^ 2 * t ^ 4 := by positivity
      nlinarith
    nlinarith
  have hq64 : q ^ 6 ≤ q ^ 4 := pow_le_pow_of_le_one hq0 hq1 (by norm_num)
  have hcA0 : 0 ≤ cA t β γ := by unfold cA; positivity
  calc 1 / t / 2 * (cA t β γ * (2 * Tri)) = cA t β γ * Tri / t := by field_simp
    _ ≤ 2800 * P ^ 7 * (s ^ 2 * t ^ 4) * (8 * P ^ 4 * q ^ 6 * s ^ 4) / t := by
        gcongr
    _ = 22400 * P ^ 11 * (s ^ 6 * q ^ 6 * t ^ 3) := by field_simp; ring
    _ ≤ 22400 * P ^ 11 * (s ^ 6 * q ^ 4 * t ^ 3) := by gcongr

lemma tB (hs : 1 ≤ s) (ht : 0 < t) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hP : 1 ≤ P) (hw0 : 0 ≤ w)
    (hw : s ^ 2 * w = t ^ 2)
    (hβ0 : 0 ≤ β) (hβt : β ≤ t) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hE10 : 0 ≤ E1) (hE1 : E1 ≤ P * (s ^ 2 * t ^ 3 + w))
    (hR0 : 0 ≤ R) (hR : R ≤ 2 * P ^ 2 * q ^ 2 * s ^ 2) :
    1 / t / 2 * (cB t β γ E1 * (2 * R ^ 2)) ≤
      16 * P ^ 11 * (s ^ 6 * q ^ 4 * t ^ 3 + s ^ 3 * q * t ^ 2) := by
  have hs0 : 0 ≤ s := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hcB : cB t β γ E1 ≤ 4 * t * E1 := by
    unfold cB
    have : γ * (t + β) ≤ 1 * (2 * t) := mul_le_mul hγ1 (by linarith) (by linarith) (by norm_num)
    nlinarith
  have hR2 : R ^ 2 ≤ (2 * P ^ 2 * q ^ 2 * s ^ 2) ^ 2 := pow_le_pow_left₀ hR0 hR 2
  have hcB0 : 0 ≤ cB t β γ E1 := by unfold cB; positivity
  have step : 1 / t / 2 * (cB t β γ E1 * (2 * R ^ 2)) ≤ 4 * E1 * R ^ 2 := by
    have : 1 / t / 2 * (cB t β γ E1 * (2 * R ^ 2)) = cB t β γ E1 / t * R ^ 2 := by
      field_simp
    rw [this]
    have : cB t β γ E1 / t ≤ 4 * E1 := by rw [div_le_iff₀ ht]; linarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg R)
    linarith
  have e2 : 4 * E1 * R ^ 2 ≤ 4 * (P * (s ^ 2 * t ^ 3 + w)) * (2 * P ^ 2 * q ^ 2 * s ^ 2) ^ 2 := by
    gcongr
  have e3 : 4 * (P * (s ^ 2 * t ^ 3 + w)) * (2 * P ^ 2 * q ^ 2 * s ^ 2) ^ 2 =
      16 * P ^ 5 * (s ^ 6 * q ^ 4 * t ^ 3 + q ^ 4 * s ^ 2 * (s ^ 2 * w)) := by ring
  rw [hw] at e3
  have hq3 : q ^ 4 ≤ q := by
    have : q ^ 4 ≤ q ^ 1 := pow_le_pow_of_le_one hq0 hq1 (by norm_num)
    simpa using this
  have hs23 : s ^ 2 ≤ s ^ 3 := pow_le_pow_right₀ hs (by norm_num)
  have m1 : q ^ 4 * s ^ 2 * t ^ 2 ≤ s ^ 3 * q * t ^ 2 := by
    have : q ^ 4 * s ^ 2 ≤ q * s ^ 3 := mul_le_mul hq3 hs23 (by positivity) hq0
    nlinarith [sq_nonneg t]
  have hP5 : P ^ 5 ≤ P ^ 11 := pow_le_pow_right₀ hP (by norm_num)
  have hX : 0 ≤ s ^ 6 * q ^ 4 * t ^ 3 + s ^ 3 * q * t ^ 2 := by positivity
  have : 16 * P ^ 5 * (s ^ 6 * q ^ 4 * t ^ 3 + q ^ 4 * s ^ 2 * t ^ 2) ≤
      16 * P ^ 5 * (s ^ 6 * q ^ 4 * t ^ 3 + s ^ 3 * q * t ^ 2) := by gcongr
  have : 16 * P ^ 5 * (s ^ 6 * q ^ 4 * t ^ 3 + s ^ 3 * q * t ^ 2) ≤
      16 * P ^ 11 * (s ^ 6 * q ^ 4 * t ^ 3 + s ^ 3 * q * t ^ 2) := by gcongr
  linarith

lemma E1sq (hs : 1 ≤ s) (hP : 1 ≤ P) (hw0 : 0 ≤ w) (hE10 : 0 ≤ E1)
    (hE1 : E1 ≤ P * (s ^ 2 * t ^ 3 + w)) (ht : 0 < t) :
    E1 ^ 2 ≤ 2 * P ^ 2 * (s ^ 4 * t ^ 6 + w ^ 2) := by
  have := pow_le_pow_left₀ hE10 hE1 2
  have h2 : (P * (s ^ 2 * t ^ 3 + w)) ^ 2 ≤ 2 * P ^ 2 * (s ^ 4 * t ^ 6 + w ^ 2) := by
    nlinarith [sq_nonneg (s ^ 2 * t ^ 3 - w), sq_nonneg P]
  linarith

lemma tC (hs : 1 ≤ s) (ht : 0 < t) (hst : s ^ 2 * t ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hP : 1 ≤ P) (hw0 : 0 ≤ w) (hw : s ^ 2 * w = t ^ 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hE10 : 0 ≤ E1) (hE1 : E1 ≤ P * (s ^ 2 * t ^ 3 + w))
    (hR0 : 0 ≤ R) (hR : R ≤ 2 * P ^ 2 * q ^ 2 * s ^ 2) :
    1 / t / 2 * (cC γ E1 * (s ^ 2 * R)) ≤ 8 * P ^ 11 * (s ^ 5 * t ^ 3) := by
  have hs0 : 0 ≤ s := by linarith
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨ht1, h3, -⟩ := sc_mono hs ht hst
  have hE := E1sq hs hP hw0 hE10 hE1 ht
  have step : 1 / t / 2 * (cC γ E1 * (s ^ 2 * R)) ≤ E1 ^ 2 * (s ^ 2 * R) / t := by
    unfold cC
    rw [show 1 / t / 2 * ((1 + γ) * E1 ^ 2 * (s ^ 2 * R)) =
      (1 + γ) / 2 * (E1 ^ 2 * (s ^ 2 * R) / t) by field_simp]
    have : 0 ≤ E1 ^ 2 * (s ^ 2 * R) / t := by positivity
    have : (1 + γ) / 2 ≤ 1 := by linarith
    nlinarith
  have e2 : E1 ^ 2 * (s ^ 2 * R) / t ≤
      2 * P ^ 2 * (s ^ 4 * t ^ 6 + w ^ 2) * (s ^ 2 * (2 * P ^ 2 * q ^ 2 * s ^ 2)) / t := by
    gcongr
  have e3 : 2 * P ^ 2 * (s ^ 4 * t ^ 6 + w ^ 2) * (s ^ 2 * (2 * P ^ 2 * q ^ 2 * s ^ 2)) / t =
      4 * P ^ 4 * q ^ 2 * (s ^ 5 * t ^ 3 * (s ^ 3 * t ^ 2) + (s ^ 2 * w) ^ 2 / t) := by
    field_simp; ring
  rw [hw] at e3
  have e4 : (t ^ 2) ^ 2 / t = t ^ 3 := by field_simp
  rw [e4] at e3
  have m1 : s ^ 5 * t ^ 3 * (s ^ 3 * t ^ 2) ≤ s ^ 5 * t ^ 3 := by
    have : 0 ≤ s ^ 5 * t ^ 3 := by positivity
    nlinarith
  have m2 : t ^ 3 ≤ s ^ 5 * t ^ 3 := by
    have : 1 ≤ s ^ 5 := one_le_pow₀ hs
    have : 0 ≤ t ^ 3 := by positivity
    nlinarith
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
  have hP4 : P ^ 4 ≤ P ^ 11 := pow_le_pow_right₀ hP (by norm_num)
  have : 4 * P ^ 4 * q ^ 2 * (s ^ 5 * t ^ 3 * (s ^ 3 * t ^ 2) + t ^ 3) ≤
      4 * P ^ 11 * 1 * (s ^ 5 * t ^ 3 + s ^ 5 * t ^ 3) := by
    gcongr
  linarith

lemma tD (hs : 1 ≤ s) (ht : 0 < t) (hq0 : 0 ≤ q) (hP : 1 ≤ P)
    (hβ0 : 0 ≤ β) (hβt : β ≤ t) (hEη0 : 0 ≤ Eη) (hEη : Eη ≤ 27000 * P ^ 5 * s ^ 2 * t ^ 2)
    (hR0 : 0 ≤ R) (hR : R ≤ 2 * P ^ 2 * q ^ 2 * s ^ 2) :
    1 / t / 2 * (cD Eη t β * R ^ 2) ≤ 216000 * P ^ 11 * (s ^ 6 * q ^ 4 * t ^ 3) := by
  have hs0 : 0 ≤ s := by linarith
  have hP0 : 0 ≤ P := by linarith
  unfold cD
  have h1 : (t + β) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hR2 : R ^ 2 ≤ (2 * P ^ 2 * q ^ 2 * s ^ 2) ^ 2 := pow_le_pow_left₀ hR0 hR 2
  calc 1 / t / 2 * (Eη * (t + β) ^ 2 * R ^ 2) ≤
      1 / t / 2 * ((27000 * P ^ 5 * s ^ 2 * t ^ 2) * (2 * t) ^ 2 * (2 * P ^ 2 * q ^ 2 * s ^ 2) ^ 2) := by
        gcongr
    _ = 216000 * P ^ 9 * (s ^ 6 * q ^ 4 * t ^ 3) := by field_simp; ring
    _ ≤ 216000 * P ^ 11 * (s ^ 6 * q ^ 4 * t ^ 3) := by
        have h := pow_le_pow_right₀ hP (show 9 ≤ 11 by norm_num)
        have : 0 ≤ s ^ 6 * q ^ 4 * t ^ 3 := by positivity
        nlinarith

lemma tE (hs : 1 ≤ s) (ht : 0 < t) (hst : s ^ 2 * t ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hP : 1 ≤ P) (hw0 : 0 ≤ w) (hw : s ^ 2 * w = t ^ 2)
    (hβ0 : 0 ≤ β) (hβt : β ≤ t) (hEη0 : 0 ≤ Eη) (hEη : Eη ≤ 27000 * P ^ 5 * s ^ 2 * t ^ 2)
    (hE10 : 0 ≤ E1) (hE1 : E1 ≤ P * (s ^ 2 * t ^ 3 + w))
    (hR0 : 0 ≤ R) (hR : R ≤ 2 * P ^ 2 * q ^ 2 * s ^ 2) :
    1 / t / 2 * (cE Eη t β E1 * (2 * (s ^ 2 * R))) ≤ 216000 * P ^ 11 * (s ^ 5 * t ^ 3) := by
  have hs0 : 0 ≤ s := by linarith
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨ht1, h3, -⟩ := sc_mono hs ht hst
  unfold cE
  calc 1 / t / 2 * (Eη * (t + β) * E1 * (2 * (s ^ 2 * R))) ≤
      1 / t / 2 * ((27000 * P ^ 5 * s ^ 2 * t ^ 2) * (2 * t) * (P * (s ^ 2 * t ^ 3 + w)) *
        (2 * (s ^ 2 * (2 * P ^ 2 * q ^ 2 * s ^ 2)))) := by
        gcongr <;> linarith
    _ = 108000 * P ^ 8 * q ^ 2 * (s ^ 5 * t ^ 3 * (s ^ 3 * t ^ 2) + s ^ 4 * t ^ 2 * (s ^ 2 * w)) := by
        field_simp; ring
    _ = 108000 * P ^ 8 * q ^ 2 * (s ^ 5 * t ^ 3 * (s ^ 3 * t ^ 2) + s ^ 4 * t ^ 4) := by
        rw [hw]; ring
    _ ≤ 108000 * P ^ 11 * 1 * (s ^ 5 * t ^ 3 * 1 + s ^ 5 * t ^ 3) := by
        have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
        have hP8 : P ^ 8 ≤ P ^ 11 := pow_le_pow_right₀ hP (by norm_num)
        have m2 : s ^ 4 * t ^ 4 ≤ s ^ 5 * t ^ 3 := by
          have : s ^ 4 * t ^ 4 = s ^ 4 * t ^ 3 * t := by ring
          have h45 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs (by norm_num)
          rw [this]
          calc s ^ 4 * t ^ 3 * t ≤ s ^ 5 * t ^ 3 * 1 := by gcongr
            _ = _ := by ring
        gcongr
    _ = 216000 * P ^ 11 * (s ^ 5 * t ^ 3) := by ring

lemma tF (hs : 1 ≤ s) (ht : 0 < t) (hst : s ^ 2 * t ≤ 1)
    (hP : 1 ≤ P) (hw0 : 0 ≤ w) (hw : s ^ 2 * w = t ^ 2)
    (hEη0 : 0 ≤ Eη) (hEη : Eη ≤ 27000 * P ^ 5 * s ^ 2 * t ^ 2)
    (hE10 : 0 ≤ E1) (hE1 : E1 ≤ P * (s ^ 2 * t ^ 3 + w)) :
    1 / t / 2 * (cF Eη E1 * (s ^ 2) ^ 2) ≤ 54000 * P ^ 11 * (s ^ 5 * t ^ 3) := by
  have hs0 : 0 ≤ s := by linarith
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨ht1, h3, h5⟩ := sc_mono hs ht hst
  have hE := E1sq hs hP hw0 hE10 hE1 ht
  unfold cF
  calc 1 / t / 2 * (Eη * E1 ^ 2 * (s ^ 2) ^ 2) ≤
      1 / t / 2 * ((27000 * P ^ 5 * s ^ 2 * t ^ 2) * (2 * P ^ 2 * (s ^ 4 * t ^ 6 + w ^ 2)) *
        (s ^ 2) ^ 2) := by gcongr
    _ = 27000 * P ^ 7 * (s ^ 5 * t ^ 3 * (s ^ 5 * t ^ 4) + s ^ 2 * t * (s ^ 2 * w) ^ 2) := by
        field_simp
    _ = 27000 * P ^ 7 * (s ^ 5 * t ^ 3 * (s ^ 5 * t ^ 4) + s ^ 2 * t ^ 5) := by rw [hw]; ring_nf
    _ ≤ 27000 * P ^ 11 * (s ^ 5 * t ^ 3 * 1 + s ^ 5 * t ^ 3) := by
        have hP7 : P ^ 7 ≤ P ^ 11 := pow_le_pow_right₀ hP (by norm_num)
        have m2 : s ^ 2 * t ^ 5 ≤ s ^ 5 * t ^ 3 := by
          have h25 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs (by norm_num)
          have : t ^ 5 ≤ t ^ 3 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
          exact mul_le_mul h25 this (by positivity) (by positivity)
        gcongr
    _ = 54000 * P ^ 11 * (s ^ 5 * t ^ 3) := by ring

lemma sc_total (hs : 1 ≤ s) (ht : 0 < t) (hst : s ^ 2 * t ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hP : 1 ≤ P) (hw0 : 0 ≤ w) (hw : s ^ 2 * w = t ^ 2)
    (hβ0 : 0 ≤ β) (hβt : β ≤ t) (hβ : β ≤ 20 * P ^ 2 * s * t ^ 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ : γ ≤ 40 * P ^ 5 * s * t)
    (hEη0 : 0 ≤ Eη) (hEη : Eη ≤ 27000 * P ^ 5 * s ^ 2 * t ^ 2)
    (hE10 : 0 ≤ E1) (hE1 : E1 ≤ P * (s ^ 2 * t ^ 3 + w))
    (hR0 : 0 ≤ R) (hR : R ≤ 2 * P ^ 2 * q ^ 2 * s ^ 2)
    (hT0 : 0 ≤ Tri) (hT : Tri ≤ 8 * P ^ 4 * q ^ 6 * s ^ 4) :
    1 / t / 2 * (cA t β γ * (2 * Tri) + cB t β γ E1 * (2 * R ^ 2) + cC γ E1 * (s ^ 2 * R) +
        cD Eη t β * R ^ 2 + cE Eη t β E1 * (2 * (s ^ 2 * R)) + cF Eη E1 * (s ^ 2) ^ 2) ≤
      600000 * P ^ 11 * (s ^ 3 * q * t ^ 2 + s ^ 6 * q ^ 4 * t ^ 3 + s ^ 5 * t ^ 3) := by
  have a := tA hs ht hq0 hq1 hP hβ0 hβt hβ hγ0 hγ hT0 hT
  have b := tB hs ht hq0 hq1 hP hw0 hw hβ0 hβt hγ0 hγ1 hE10 hE1 hR0 hR
  have c := tC hs ht hst hq0 hq1 hP hw0 hw hγ0 hγ1 hE10 hE1 hR0 hR
  have d := tD hs ht hq0 hP hβ0 hβt hEη0 hEη hR0 hR
  have e := tE hs ht hst hq0 hq1 hP hw0 hw hβ0 hβt hEη0 hEη hE10 hE1 hR0 hR
  have f := tF hs ht hst hP hw0 hw hEη0 hEη hE10 hE1
  have hP11 : 0 ≤ P ^ 11 := by positivity
  have hs0 : 0 ≤ s := by linarith
  have x1 : 0 ≤ P ^ 11 * (s ^ 3 * q * t ^ 2) := by positivity
  have x2 : 0 ≤ P ^ 11 * (s ^ 6 * q ^ 4 * t ^ 3) := by positivity
  have x3 : 0 ≤ P ^ 11 * (s ^ 5 * t ^ 3) := by positivity
  rw [mul_add, mul_add, mul_add, mul_add, mul_add]
  nlinarith

end Sc

end RBJ

open MeasureTheory
namespace RBJ
open RGGThreshold

lemma small_X (K : ℝ) (hK : 0 ≤ K) (n d : ℕ) (L : ℝ) (hL : L = Real.log n) (hL1 : 1 ≤ L)
    (hn1 : (1 : ℝ) ≤ n) (hd2 : (n : ℝ) ^ 2 ≤ d) (hN : 1360 ^ 2 * (K + 2) ^ 2 * L ^ 7 ≤ n) :
    1360 * (K + 2) * L ^ 3 * (Real.sqrt (n * L) / Real.sqrt d) ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hd0 : (0 : ℝ) < d := by nlinarith
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hL0 : 0 ≤ L := by linarith
  set X := Real.sqrt (n * L) / Real.sqrt d with hX
  have hX0 : 0 ≤ X := by positivity
  have hX2 : X ^ 2 = n * L / d := by
    rw [hX, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd0.le]
  have hY0 : 0 ≤ 1360 * (K + 2) * L ^ 3 := by positivity
  have key : (1360 * (K + 2) * L ^ 3 * X) ^ 2 ≤ 1 := by
    rw [mul_pow, hX2]
    rw [show (1360 * (K + 2) * L ^ 3) ^ 2 * (n * L / d) =
      (1360 ^ 2 * (K + 2) ^ 2 * L ^ 7) * n / d by ring]
    rw [div_le_one hd0]
    have := mul_le_mul_of_nonneg_right hN hn0.le
    nlinarith
  have h0 : 0 ≤ 1360 * (K + 2) * L ^ 3 * X := by positivity
  nlinarith

lemma fin_basic (C : ℝ) (B : ℕ) (n : ℕ) (p : ℝ) (d : ℕ) (hn3 : 3 ≤ n) (hC1 : 1 ≤ C)
    (hR : RbtRange C B n p d) :
    0 < p ∧ p ≤ 1 / 3 ∧ 1 ≤ (n : ℝ) * p ∧ (n : ℝ) ^ 2 ≤ d ∧ 3 ≤ d := by
  obtain ⟨hp0, hp1, hnp5, -, -, -, hd5, hd3⟩ := range_facts _ _ n p d hn3 hC1 hR
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp1' : p ≤ 1 := by linarith
  have hp5 : p ^ 5 ≤ p := by
    calc p ^ 5 = p * p ^ 4 := by ring
      _ ≤ p * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hp0.le hp1') hp0.le
      _ = p := by ring
  have hnp : 1 ≤ (n : ℝ) * p := le_trans hnp5 (mul_le_mul_of_nonneg_left hp5 (by linarith))
  have hd2 : (n : ℝ) ^ 2 ≤ d := by
    have h10 : ((n : ℝ) ^ 2) ^ 5 ≤ (d : ℝ) ^ 5 := by
      have : (n : ℝ) ^ 10 ≤ (n : ℝ) ^ 12 := pow_le_pow_right₀ hn1 (by norm_num)
      rw [← pow_mul]; norm_num; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) hd0 (by norm_num)).mp h10
  exact ⟨hp0, hp1, hnp, hd2, hd3⟩

lemma fin_gam (K : ℝ) (hK : 0 ≤ K) (n d : ℕ) (hn3 : 3 ≤ n) (hd2 : (n : ℝ) ^ 2 ≤ d)
    (hd3 : 3 ≤ d) (hN : 1360 ^ 2 * (K + 2) ^ 2 * Real.log n ^ 7 ≤ n) :
    gam K (Real.log n + 3) n d ≤ 1 ∧ 2 * (Real.log n + 3) * rr n d ≤ 1 ∧ rr n d ≤ 1 := by
  have hL1 : 1 ≤ Real.log n := log_ge_one hn3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hX := small_X K hK n d (Real.log n) rfl hL1 hn1 hd2 hN
  have hX0 : 0 ≤ Real.sqrt (n * Real.log n) / Real.sqrt d := by positivity
  have hrrX : rr n d = 10 * (Real.sqrt (n * Real.log n) / Real.sqrt d) := by
    rw [rr_eq n d (by omega)]; ring
  set L := Real.log n
  set X := Real.sqrt (n * L) / Real.sqrt d
  set Q := L + 3 with hQ
  have hgamX : gam K Q n d ≤ 1 := by
    unfold gam; rw [hrrX]
    have h1 : 2 * Q * (10 * X + Q ^ 2 * (K + 2) * (10 * X)) =
        20 * Q * (1 + Q ^ 2 * (K + 2)) * X := by ring
    rw [h1]
    have h2 : 20 * Q * (1 + Q ^ 2 * (K + 2)) ≤ 1360 * (K + 2) * L ^ 3 := by
      have hQ2 : Q ^ 2 ≤ 16 * L ^ 2 := by rw [hQ]; nlinarith
      have hK2 : 2 ≤ K + 2 := by linarith
      have a : 1 + Q ^ 2 * (K + 2) ≤ 17 * L ^ 2 * (K + 2) := by
        have : 1 ≤ L ^ 2 * (K + 2) := by nlinarith
        have : Q ^ 2 * (K + 2) ≤ 16 * L ^ 2 * (K + 2) :=
          mul_le_mul_of_nonneg_right hQ2 (by linarith)
        linarith
      calc 20 * Q * (1 + Q ^ 2 * (K + 2)) ≤ 20 * (4 * L) * (17 * L ^ 2 * (K + 2)) := by
            gcongr; rw [hQ]; linarith
        _ = 1360 * (K + 2) * L ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right h2 hX0
    linarith
  have hr0 := rr_nonneg n d
  have hrr_le : 2 * Q * rr n d ≤ gam K Q n d := by
    unfold gam
    have : 0 ≤ Q * (Q ^ 2 * (K + 2) * rr n d) := by
      have : 0 ≤ Q := by rw [hQ]; linarith
      positivity
    nlinarith
  have hQ1 : 1 ≤ 2 * Q := by rw [hQ]; linarith
  have hr1 : rr n d ≤ 1 := by nlinarith
  exact ⟨hgamX, le_trans hrr_le hgamX, hr1⟩

lemma fin_P (K C₁ : ℝ) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (B₁ : ℕ) (L : ℝ) (hL1 : 1 ≤ L) :
    let G0 : ℝ := K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)
    let P := G0 * L ^ (2 * B₁ + 1)
    1 ≤ P ∧ L + 3 ≤ P ∧ K + 2 ≤ P ∧ L ≤ P ∧ C₁ * 8 ^ B₁ * L ^ (2 * B₁) ≤ P ∧
      C₁ * (4 * B₁) ^ B₁ * L ^ B₁ ≤ P := by
  intro G0 P
  have hA : 0 ≤ C₁ * (8 : ℝ) ^ B₁ := by positivity
  have hB : 0 ≤ C₁ * (4 * (B₁ : ℝ)) ^ B₁ := by positivity
  have hG0 : G0 = K + 6 + C₁ * 8 ^ B₁ + C₁ * (4 * (B₁ : ℝ)) ^ B₁ := by
    show K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) = _; ring
  have hG1 : 1 ≤ G0 := by rw [hG0]; linarith
  have hLL : L ≤ L ^ (2 * B₁ + 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (2 * B₁ + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hLB1 : 1 ≤ L ^ (2 * B₁ + 1) := one_le_pow₀ hL1
  have hGP : G0 ≤ P := by
    show G0 ≤ G0 * L ^ (2 * B₁ + 1)
    nlinarith
  have hGL : G0 * L ≤ P := by
    show G0 * L ≤ G0 * L ^ (2 * B₁ + 1)
    exact mul_le_mul_of_nonneg_left hLL (by linarith)
  have hLP : L ≤ P := by nlinarith
  refine ⟨by linarith, ?_, by rw [hG0] at hGP; linarith, hLP, ?_, ?_⟩
  · have : L + 3 ≤ G0 * L := by rw [hG0]; nlinarith
    linarith
  · have h1 : C₁ * 8 ^ B₁ ≤ G0 := by rw [hG0]; linarith
    have h2 : L ^ (2 * B₁) ≤ L ^ (2 * B₁ + 1) := pow_le_pow_right₀ hL1 (by omega)
    exact mul_le_mul h1 h2 (by positivity) (by linarith)
  · have h1 : C₁ * (4 * (B₁ : ℝ)) ^ B₁ ≤ G0 := by rw [hG0]; linarith
    have h2 : L ^ B₁ ≤ L ^ (2 * B₁ + 1) := pow_le_pow_right₀ hL1 (by omega)
    exact mul_le_mul h1 h2 (by positivity) (by linarith)

section Bounds
variable (K C₁ : ℝ) (B₁ : ℕ) (n d : ℕ) (p Q P : ℝ)

lemma b_beta (hn : (0 : ℝ) < n) (hd : (0 : ℝ) < d) (hL1 : 1 ≤ Real.log n) (hQ0 : 0 ≤ Q)
    (hQP : Q ≤ P) (hLP : Real.log n ≤ P) :
    2 * Q * rho n d ≤ 20 * P ^ 2 * Real.sqrt n * (1 / Real.sqrt d) ^ 2 := by
  have hL0 : 0 ≤ Real.log n := by linarith
  have hsL : Real.sqrt (Real.log n) ≤ Real.log n := by
    rw [Real.sqrt_le_left hL0]; nlinarith
  have e : 2 * Q * rho n d = 20 * (Q * Real.sqrt (Real.log n)) *
      (Real.sqrt n * (1 / Real.sqrt d) ^ 2) := by
    unfold rho; rw [Real.sqrt_mul hn.le, div_pow, Real.sq_sqrt hd.le]; ring
  rw [e]
  have : Q * Real.sqrt (Real.log n) ≤ P * P :=
    mul_le_mul hQP (le_trans hsL hLP) (Real.sqrt_nonneg _) (by linarith)
  have h0 : 0 ≤ Real.sqrt n * (1 / Real.sqrt d) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right this h0
  nlinarith

lemma b_gam (hK : 0 ≤ K) (hn : (0 : ℝ) < n) (hd : 0 < d) (hL1 : 1 ≤ Real.log n) (hQ0 : 0 ≤ Q)
    (hP1 : 1 ≤ P) (hQP : Q ≤ P) (hLP : Real.log n ≤ P) (hKP : K + 2 ≤ P) :
    gam K Q n d ≤ 40 * P ^ 5 * Real.sqrt n * (1 / Real.sqrt d) := by
  have hL0 : 0 ≤ Real.log n := by linarith
  have hsL : Real.sqrt (Real.log n) ≤ Real.log n := by
    rw [Real.sqrt_le_left hL0]; nlinarith
  have hsL0 := Real.sqrt_nonneg (Real.log n)
  unfold gam; rw [rr_eq n d hd, Real.sqrt_mul hn.le]
  have e : 2 * Q * (10 * (Real.sqrt n * Real.sqrt (Real.log n)) / Real.sqrt d +
      Q ^ 2 * (K + 2) * (10 * (Real.sqrt n * Real.sqrt (Real.log n)) / Real.sqrt d)) =
      20 * (Q * (1 + Q ^ 2 * (K + 2)) * Real.sqrt (Real.log n)) *
        (Real.sqrt n * (1 / Real.sqrt d)) := by ring
  rw [e]
  have hK2 : 0 ≤ K + 2 := by linarith
  have a : Q * (1 + Q ^ 2 * (K + 2)) * Real.sqrt (Real.log n) ≤ P * (1 + P ^ 2 * P) * P := by
    have : Q ^ 2 * (K + 2) ≤ P ^ 2 * P :=
      mul_le_mul (pow_le_pow_left₀ hQ0 hQP 2) hKP hK2 (by positivity)
    have h1 : 0 ≤ 1 + Q ^ 2 * (K + 2) := by positivity
    apply mul_le_mul _ (le_trans hsL hLP) hsL0 (by positivity)
    exact mul_le_mul hQP (by linarith) h1 (by linarith)
  have b : P * (1 + P ^ 2 * P) * P ≤ 2 * P ^ 5 := by
    have : 1 ≤ P ^ 3 := one_le_pow₀ hP1
    have : P * (1 + P ^ 2 * P) * P = P ^ 2 + P ^ 5 := by ring
    rw [this]
    have : P ^ 2 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
    linarith
  have h0 : 0 ≤ Real.sqrt n * (1 / Real.sqrt d) := by positivity
  have := mul_le_mul_of_nonneg_right (le_trans a b) h0
  nlinarith

lemma b_eta (hn : (0 : ℝ) < n) (hd : 0 < d) (hL1 : 1 ≤ Real.log n) (hQ0 : 0 ≤ Q)
    (hP1 : 1 ≤ P) (hQP : Q ≤ P) (hLP : Real.log n ≤ P) :
    Eeta Q n d ≤ 27000 * P ^ 5 * Real.sqrt n ^ 2 * (1 / Real.sqrt d) ^ 2 := by
  have hL0 : 0 ≤ Real.log n := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold Eeta; rw [rr_eq n d hd]
  have e : 10 * (2 * Q + 1) ^ 3 * (10 * Real.sqrt (n * Real.log n) / Real.sqrt d) ^ 2 =
      1000 * ((2 * Q + 1) ^ 3 * Real.log n) * (Real.sqrt n ^ 2 * (1 / Real.sqrt d) ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hn.le,
      Real.sq_sqrt hd0.le]; ring
  rw [e]
  have a : (2 * Q + 1) ^ 3 * Real.log n ≤ (3 * P) ^ 3 * P :=
    mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 3) hLP hL0 (by positivity)
  have b : (3 * P) ^ 3 * P ≤ 27 * P ^ 5 := by
    have : P ^ 4 ≤ P ^ 5 := pow_le_pow_right₀ hP1 (by norm_num)
    have : (3 * P) ^ 3 * P = 27 * P ^ 4 := by ring
    linarith
  have h0 : 0 ≤ Real.sqrt n ^ 2 * (1 / Real.sqrt d) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right (le_trans a b) h0
  nlinarith

lemma b_E1 (hC₁ : 0 ≤ C₁) (hn1 : (1 : ℝ) ≤ n) (hd1 : (1 : ℝ) ≤ d) (hL1 : 1 ≤ Real.log n)
    (hA : C₁ * 8 ^ B₁ * Real.log n ^ (2 * B₁) ≤ P)
    (hB : C₁ * (4 * B₁) ^ B₁ * Real.log n ^ B₁ ≤ P) :
    E1v C₁ B₁ n d ≤ P * (Real.sqrt n ^ 2 * (1 / Real.sqrt d) ^ 3 + 1 / ((n : ℝ) * d)) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hL0 : 0 ≤ Real.log n := by linarith
  have hlog := logd_le B₁ n d hn1 hd1
  unfold E1v
  have hCL : 0 ≤ C₁ * Real.log n ^ B₁ := by positivity
  have step : C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d) ≤
      C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * B₁) ^ B₁ * Real.sqrt d / n ^ 2) * n /
        (d * Real.sqrt d) := by
    gcongr
  have e : C₁ * Real.log n ^ B₁ * ((8 * Real.log n) ^ B₁ + (4 * B₁) ^ B₁ * Real.sqrt d / n ^ 2) *
      n / (d * Real.sqrt d) =
      C₁ * 8 ^ B₁ * Real.log n ^ (2 * B₁) * (Real.sqrt n ^ 2 * (1 / Real.sqrt d) ^ 3) +
        C₁ * (4 * B₁) ^ B₁ * Real.log n ^ B₁ * (1 / ((n : ℝ) * d)) := by
    rw [Real.sq_sqrt hn0.le, mul_pow, two_mul, pow_add]
    field_simp
    rw [show Real.sqrt d ^ 3 = Real.sqrt d ^ 2 * Real.sqrt d by ring, Real.sq_sqrt hd0.le]
    ring
  rw [e] at step
  refine le_trans step ?_
  have h1 : 0 ≤ Real.sqrt n ^ 2 * (1 / Real.sqrt d) ^ 3 := by positivity
  have h2 : 0 ≤ 1 / ((n : ℝ) * d) := by positivity
  have := mul_le_mul_of_nonneg_right hA h1
  have := mul_le_mul_of_nonneg_right hB h2
  nlinarith

lemma b_R (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (hzQ : zp p + 1 ≤ Q) (hQP : Q ≤ P)
    (hKP : K + 2 ≤ P) :
    kap p * (K * p * n) ≤ 2 * P ^ 2 * Real.sqrt p ^ 2 * Real.sqrt n ^ 2 ∧
      kap p ^ 3 * (K * p ^ 3 * n ^ 2) ≤ 8 * P ^ 4 * Real.sqrt p ^ 6 * Real.sqrt n ^ 4 := by
  have hk0 := kap_nonneg p hp0 (by linarith)
  have hk : kap p ≤ 3 / 2 * P := by have := kap_le p hp0 hp1; linarith
  have hP0 : 0 ≤ P := by linarith
  rw [show Real.sqrt p ^ 6 = (Real.sqrt p ^ 2) ^ 3 by ring,
    show Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 by ring, Real.sq_sqrt hp0.le,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  constructor
  · have : kap p * K ≤ 3 / 2 * P * P := mul_le_mul hk (by linarith) hK (by positivity)
    have h0 : 0 ≤ p * n := by positivity
    have := mul_le_mul_of_nonneg_right this h0
    have : 3 / 2 * P * P * (p * n) ≤ 2 * P ^ 2 * p * n := by
      have : 0 ≤ P ^ 2 * (p * n) := by positivity
      nlinarith
    nlinarith
  · have h3 : kap p ^ 3 ≤ (3 / 2 * P) ^ 3 := pow_le_pow_left₀ hk0 hk 3
    have : kap p ^ 3 * K ≤ (3 / 2 * P) ^ 3 * P := mul_le_mul h3 (by linarith) hK (by positivity)
    have h0 : 0 ≤ p ^ 3 * (n : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right this h0
    have : (3 / 2 * P) ^ 3 * P * (p ^ 3 * (n : ℝ) ^ 2) ≤ 8 * P ^ 4 * p ^ 3 * n ^ 2 := by
      have : 0 ≤ P ^ 4 * (p ^ 3 * (n : ℝ) ^ 2) := by positivity
      nlinarith
    nlinarith

lemma b_Rerr (hn : (0 : ℝ) < n) (hd : (0 : ℝ) < d) (hp0 : 0 < p) :
    Real.sqrt n ^ 3 * Real.sqrt p * (1 / Real.sqrt d) ^ 2 +
      Real.sqrt n ^ 6 * Real.sqrt p ^ 4 * (1 / Real.sqrt d) ^ 3 +
      Real.sqrt n ^ 5 * (1 / Real.sqrt d) ^ 3 ≤ Rerr n d p := by
  rw [Rerr_eq n d p hp0.le]
  have hs2 := Real.sq_sqrt hn.le
  have hq2 := Real.sq_sqrt hp0.le
  have hd2 := Real.sq_sqrt hd.le
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have a1 : Real.sqrt n ^ 3 * Real.sqrt p * (1 / Real.sqrt d) ^ 2 =
      n * Real.sqrt n * Real.sqrt p / d := by
    rw [show Real.sqrt n ^ 3 = Real.sqrt n ^ 2 * Real.sqrt n by ring, hs2, div_pow, hd2]; ring
  have a2 : Real.sqrt n ^ 6 * Real.sqrt p ^ 4 * (1 / Real.sqrt d) ^ 3 +
      Real.sqrt n ^ 5 * (1 / Real.sqrt d) ^ 3 =
      ((n : ℝ) ^ 3 * p ^ 2 + (n : ℝ) ^ 2 * Real.sqrt n) / (d * Real.sqrt d) := by
    rw [show Real.sqrt n ^ 6 = (Real.sqrt n ^ 2) ^ 3 by ring,
      show Real.sqrt p ^ 4 = (Real.sqrt p ^ 2) ^ 2 by ring,
      show Real.sqrt n ^ 5 = (Real.sqrt n ^ 2) ^ 2 * Real.sqrt n by ring, hs2, hq2, div_pow,
      show Real.sqrt d ^ 3 = Real.sqrt d ^ 2 * Real.sqrt d by ring, hd2]
    field_simp
  have a3 : 0 ≤ (n : ℝ) ^ 4 * p ^ 2 / (d : ℝ) ^ 2 := by positivity
  linarith

end Bounds

lemma fin_num (K C₁ : ℝ) (hK : 0 < K) (hC₁ : 0 < C₁) (B₁ : ℕ) (n : ℕ) (p : ℝ) (d : ℕ)
    (hn3 : 3 ≤ n) (hNn : 1360 ^ 2 * (K + 2) ^ 2 * Real.log n ^ 7 ≤ n) (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 3) (hnp : 1 ≤ (n : ℝ) * p) (hd2 : (n : ℝ) ^ 2 ≤ d) (hd3 : 3 ≤ d) :
    Real.sqrt d / 2 *
        (cA (1 / Real.sqrt d) (2 * (Real.log n + 3) * rho n d) (gam K (Real.log n + 3) n d) *
            (2 * (kap p ^ 3 * (K * p ^ 3 * n ^ 2))) +
          cB (1 / Real.sqrt d) (2 * (Real.log n + 3) * rho n d) (gam K (Real.log n + 3) n d)
            (E1v C₁ B₁ n d) * (2 * (kap p * (K * p * n)) ^ 2) +
          cC (gam K (Real.log n + 3) n d) (E1v C₁ B₁ n d) * (n * (kap p * (K * p * n))) +
          cD (Eeta (Real.log n + 3) n d) (1 / Real.sqrt d) (2 * (Real.log n + 3) * rho n d) *
            (kap p * (K * p * n)) ^ 2 +
          cE (Eeta (Real.log n + 3) n d) (1 / Real.sqrt d) (2 * (Real.log n + 3) * rho n d)
            (E1v C₁ B₁ n d) * (2 * (n * (kap p * (K * p * n)))) +
          cF (Eeta (Real.log n + 3) n d) (E1v C₁ B₁ n d) * n ^ 2) ≤
      600000 * (K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 11 *
        Real.log n ^ (11 * (2 * B₁ + 1)) * Rerr n d p := by
  have hG01 : 1 ≤ K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) := by
    have : 0 ≤ C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) := by positivity
    linarith
  have hL1 : 1 ≤ Real.log n := log_ge_one hn3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hzQ : zp p + 1 ≤ Real.log n + 3 := zp_le_Q n p hp0 hp1 hnp
  obtain ⟨hgam1, hrr2, hr1⟩ := fin_gam K hK.le n d hn3 hd2 hd3 hNn
  obtain ⟨hP1, hQP, hKP, hLP, hA, hB⟩ := fin_P K C₁ hK.le hC₁.le B₁ (Real.log n) hL1
  have hQ0 : 0 ≤ Real.log n + 3 := by linarith
  have hs1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hn1
  have ht0 : 0 < 1 / Real.sqrt d := by positivity
  have hst : Real.sqrt n ^ 2 * (1 / Real.sqrt d) ≤ 1 := by
    rw [Real.sq_sqrt hn0.le, ← div_eq_mul_one_div, div_le_one hsd]
    rw [show (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) by rw [Real.sqrt_sq hn0.le]]
    exact Real.sqrt_le_sqrt hd2
  have hq1 : Real.sqrt p ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsw : Real.sqrt n ^ 2 * (1 / ((n : ℝ) * d)) = (1 / Real.sqrt d) ^ 2 := by
    rw [Real.sq_sqrt hn0.le, div_pow, Real.sq_sqrt hd0.le]; field_simp
  have hβt : 2 * (Real.log n + 3) * rho n d ≤ 1 / Real.sqrt d := by
    rw [rho_eq n d (by omega)]
    have : 2 * (Real.log n + 3) * (rr n d / Real.sqrt d) =
      (2 * (Real.log n + 3) * rr n d) * (1 / Real.sqrt d) := by ring
    rw [this]
    exact mul_le_of_le_one_left ht0.le hrr2
  have hβ0 : 0 ≤ 2 * (Real.log n + 3) * rho n d := by have := rho_nonneg n d; positivity
  have hgam0 : 0 ≤ gam K (Real.log n + 3) n d := by unfold gam; have := rr_nonneg n d; positivity
  have hEη0 : 0 ≤ Eeta (Real.log n + 3) n d := by unfold Eeta; positivity
  have hE10 : 0 ≤ E1v C₁ B₁ n d := by
    unfold E1v
    have := Real.log_natCast_nonneg d
    have := Real.log_natCast_nonneg n
    positivity
  obtain ⟨hR, hT⟩ := b_R K n p _ _ hK.le hp0 hp1 hzQ hQP hKP
  have hsc := sc_total hs1 ht0 hst (Real.sqrt_nonneg p) hq1 hP1 (by positivity) hsw hβ0 hβt
    (b_beta n d _ _ hn0 hd0 hL1 hQ0 hQP hLP) hgam0 hgam1
    (b_gam K n d _ _ hK.le hn0 (by omega) hL1 hQ0 hP1 hQP hLP hKP) hEη0
    (b_eta n d _ _ hn0 (by omega) hL1 hQ0 hP1 hQP hLP) hE10
    (b_E1 C₁ B₁ n d _ hC₁.le hn1 hd1 hL1 hA hB)
    (mul_nonneg (kap_nonneg p hp0 (by linarith)) (by positivity)) hR
    (mul_nonneg (pow_nonneg (kap_nonneg p hp0 (by linarith)) 3) (by positivity)) hT
  rw [one_div_one_div, Real.sq_sqrt hn0.le] at hsc
  have hRe := b_Rerr n d p hn0 hd0 hp0
  have hfin : 600000 * ((K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) *
      Real.log n ^ (2 * B₁ + 1)) ^ 11 =
      600000 * (K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 11 *
        Real.log n ^ (11 * (2 * B₁ + 1)) := by
    rw [mul_pow, ← pow_mul, mul_comm (2 * B₁ + 1) 11, mul_assoc]
  have hCL0 : 0 ≤ 600000 * ((K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) *
      Real.log n ^ (2 * B₁ + 1)) ^ 11 := by
    have : 0 ≤ (K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) * Real.log n ^ (2 * B₁ + 1) :=
      mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    positivity
  refine le_trans hsc ?_
  rw [← hfin]
  exact mul_le_mul_of_nonneg_left hRe hCL0

theorem main_f1 : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ,
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RbtHyp K C₁ B₁ p d H v W m e f →
    qfMean (rbtM p d H v W) m ≤
      Avert p H v W + rbtT1 p H v / Real.sqrt d + rbtT2 p H v / d +
        C * Real.log n ^ B * Rerr n d p := by
  intro K hK C₁ hC₁ B₁
  obtain ⟨N₁, hN₁⟩ := eventually_logpow_le (1360 ^ 2 * (K + 2) ^ 2) 7
  have hG01 : 1 ≤ K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) := by
    have : 0 ≤ C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁) := by positivity
    linarith
  refine ⟨600000 * (K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 11, 11 * (2 * B₁ + 1),
    max N₁ 3, by positivity, ?_⟩
  intro n hn p d hR H v W m e f hyp
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hNn := hN₁ n (le_trans (le_max_left _ _) hn)
  have hC1 : (1 : ℝ) ≤ 600000 * (K + 6 + C₁ * (8 ^ B₁ + (4 * (B₁ : ℝ)) ^ B₁)) ^ 11 := by
    have := one_le_pow₀ (n := 11) hG01
    linarith
  obtain ⟨hp0, hp1, hnp, hd2, hd3⟩ := fin_basic _ _ n p d hn3 hC1 hR
  have hL1 : 1 ≤ Real.log n := log_ge_one hn3
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hzQ : zp p + 1 ≤ Real.log n + 3 := zp_le_Q n p hp0 hp1 hnp
  have hnL : 1 ≤ (n : ℝ) * Real.log n := one_le_mul_of_one_le_of_one_le hn1 hL1
  obtain ⟨-, -, hr1⟩ := fin_gam K hK.le n d hn3 hd2 hd3 hNn
  have hq := qf_le hK.le hp0 hp1 (Real.log n + 3) hzQ hyp hC₁.le hnL (by omega) hr1
  have h4 := fin_num K C₁ hK hC₁ B₁ n p d hn3 hNn hp0 hp1 hnp hd2 hd3
  linarith

end RBJ

theorem solution : ∀ K : ℝ, 0 < K → ∀ C₁ : ℝ, 0 < C₁ → ∀ B₁ : ℕ,
    ∃ (C : ℝ) (B N : ℕ), 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (d : ℕ), RGGThreshold.RbtRange C B n p d →
    ∀ (H : SimpleGraph (Fin n)) (v : Fin n) (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ),
    RGGThreshold.RbtHyp K C₁ B₁ p d H v W m e f →
    RGGThreshold.qfMean (RGGThreshold.rbtM p d H v W) m ≤
      RGGThreshold.Avert p H v W + RGGThreshold.rbtT1 p H v / Real.sqrt d +
        RGGThreshold.rbtT2 p H v / d + C * Real.log n ^ B * RGGThreshold.Rerr n d p :=
  RBJ.main_f1
