-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.constructive_moment_matching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:09:43.45985+00:00
-- url     : https://prove2.me/submissions/35a42f99-4889-4082-8d66-a0542e2170dc

import Mathlib
import Definitions.hex_cf.hex_e8.Def_WangRenyiEntropy_Noninteger_SamplingExperiment
import Definitions.hex_35.hex_81.Def_WangRenyiEntropy_Noninteger_MomentModel
section CMMpartA
open Finset Polynomial MeasureTheory
noncomputable section
namespace CMMAux
def lw (s : Finset ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ := ∏ k ∈ s.erase i, (v i - v k)⁻¹
lemma leadingCoeff_basisDivisor (x y : ℝ) (h : x ≠ y) :
    (Lagrange.basisDivisor x y).leadingCoeff = (x - y)⁻¹ := by
  show (C (x - y)⁻¹ * (X - C y)).leadingCoeff = (x - y)⁻¹
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]
lemma basis_coeff (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (i : ℕ) (hi : i ∈ s) :
    (Lagrange.basis s v i).coeff (s.card - 1) = lw s v i := by
  have hdeg := Lagrange.natDegree_basis hv hi
  rw [← hdeg]
  show (∏ j ∈ s.erase i, Lagrange.basisDivisor (v i) (v j)).leadingCoeff = _
  rw [leadingCoeff_prod]
  unfold lw
  apply Finset.prod_congr rfl
  intro k hk
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  have hks : k ∈ s := Finset.mem_of_mem_erase hk
  apply leadingCoeff_basisDivisor
  intro h
  exact hki (hv hks hi h.symm)
theorem lw_sum_pow (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (j : ℕ)
    (hj : j + 2 ≤ s.card) : ∑ i ∈ s, lw s v i * v i ^ j = 0 := by
  have hdeg : ((X : ℝ[X]) ^ j).degree < s.card := by
    rw [degree_X_pow]; exact_mod_cast (by omega : j < s.card)
  have h := Lagrange.eq_interpolate hv hdeg
  rw [Lagrange.interpolate_apply] at h
  have hc := congrArg (fun p => p.coeff (s.card - 1)) h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, eval_pow, eval_X] at hc
  rw [if_neg (by omega)] at hc
  rw [hc]
  apply Finset.sum_congr rfl
  intro i hi
  rw [basis_coeff s v hv i hi, mul_comm]
lemma lw_ne_zero (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (i : ℕ) (hi : i ∈ s) :
    lw s v i ≠ 0 := by
  unfold lw
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  have hki : k ≠ i := Finset.ne_of_mem_erase hk
  have hks : k ∈ s := Finset.mem_of_mem_erase hk
  apply inv_ne_zero
  intro h
  exact hki (hv hks hi (by linarith))
lemma lw_split (s : Finset ℕ) (v : ℕ → ℝ) (a b : ℕ) (hb : b ∈ s) (hab : b ≠ a) :
    lw s v a = (v a - v b)⁻¹ * ∏ k ∈ (s.erase a).erase b, (v a - v k)⁻¹ := by
  unfold lw
  rw [← Finset.mul_prod_erase (s.erase a) (fun k => (v a - v k)⁻¹) (Finset.mem_erase.2 ⟨hab, hb⟩)]
lemma lw_adj (s : Finset ℕ) (v : ℕ → ℝ) (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hvab : v a ≠ v b)
    (hpos : ∀ k ∈ s, k ≠ a → k ≠ b → 0 < (v a - v k) * (v b - v k)) :
    lw s v a * lw s v b < 0 := by
  rw [lw_split s v a b hb (Ne.symm hab), lw_split s v b a ha hab, Finset.erase_right_comm]
  have hP : 0 < ∏ k ∈ (s.erase b).erase a, ((v a - v k)⁻¹ * (v b - v k)⁻¹) := by
    apply Finset.prod_pos
    intro k hk
    simp only [Finset.mem_erase] at hk
    rw [← mul_inv]
    exact inv_pos.2 (hpos k hk.2.2 hk.1 hk.2.1)
  rw [Finset.prod_mul_distrib] at hP
  have hd : (v a - v b)⁻¹ * (v b - v a)⁻¹ < 0 := by
    have : v a - v b ≠ 0 := sub_ne_zero.2 hvab
    have h2 : (v b - v a) = -(v a - v b) := by ring
    rw [h2, inv_neg, mul_neg, ← sq]
    exact neg_neg_of_pos (by positivity)
  set P := ∏ k ∈ (s.erase b).erase a, (v a - v k)⁻¹
  set Q := ∏ k ∈ (s.erase b).erase a, (v b - v k)⁻¹
  rw [show (v a - v b)⁻¹ * P * ((v b - v a)⁻¹ * Q) = ((v a - v b)⁻¹ * (v b - v a)⁻¹) * (P * Q) by ring]
  exact mul_neg_of_neg_of_pos hd hP
lemma lw_ratio (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (i0 i : ℕ) (h0 : i0 ∈ s)
    (hi : i ∈ s) (hne : i ≠ i0) (hv0 : v i0 = 0) :
    |lw s v i| = |lw s v i0| * ∏ k ∈ (s.erase i0).erase i, |v k| / |v i - v k| := by
  rw [lw_split s v i i0 h0 (Ne.symm hne), lw_split s v i0 i hi hne,
    Finset.erase_right_comm (s := s) (a := i) (b := i0)]
  simp only [abs_mul, abs_inv, Finset.abs_prod, hv0, zero_sub, abs_neg, sub_zero]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  simp only [Finset.mem_erase] at hk
  have hk0 : v k ≠ 0 := by
    intro h; exact hk.2.1 (hv hk.2.2 h0 (by rw [h, hv0]))
  have : |v k| ≠ 0 := abs_ne_zero.2 hk0
  field_simp
def finLaw (s : Finset ℕ) (v : ℕ → ℝ) (p : ℕ → ℝ) : Measure ℝ :=
  ∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (v i)
lemma finLaw_apply (s : Finset ℕ) (v : ℕ → ℝ) (p : ℕ → ℝ) (A : Set ℝ) (hA : MeasurableSet A) :
    finLaw s v p A = ∑ i ∈ s, ENNReal.ofReal (p i) * A.indicator 1 (v i) := by
  unfold finLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
lemma finLaw_univ (s : Finset ℕ) (v : ℕ → ℝ) (p : ℕ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hs : ∑ i ∈ s, p i = 1) : finLaw s v p Set.univ = 1 := by
  rw [finLaw_apply s v p _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hp, hs, ENNReal.ofReal_one]
lemma finLaw_set (s : Finset ℕ) (v : ℕ → ℝ) (p : ℕ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hs : ∑ i ∈ s, p i = 1) (A : Set ℝ) (hA : MeasurableSet A) (hvA : ∀ i ∈ s, v i ∈ A) :
    finLaw s v p A = 1 := by
  rw [finLaw_apply s v p _ hA, ← finLaw_univ s v p hp hs, finLaw_apply s v p _ MeasurableSet.univ]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Set.indicator_of_mem (hvA i hi), Set.indicator_of_mem (Set.mem_univ _)]
lemma integral_finLaw (s : Finset ℕ) (v : ℕ → ℝ) (p : ℕ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (f : ℝ → ℝ) : ∫ x, f x ∂(finLaw s v p) = ∑ i ∈ s, p i * f (v i) := by
  unfold finLaw
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp i hi), smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
def Zs (s : Finset ℕ) (v : ℕ → ℝ) : ℝ := ∑ i ∈ s, max (lw s v i) 0
def pp (s : Finset ℕ) (v : ℕ → ℝ) (σ : ℝ) (i : ℕ) : ℝ := max (σ * lw s v i) 0 / Zs s v
lemma sum_lw_zero (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (hc : 2 ≤ s.card) :
    ∑ i ∈ s, lw s v i = 0 := by
  have := lw_sum_pow s v hv 0 (by omega)
  simpa using this
lemma Zs_neg (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (hc : 2 ≤ s.card) :
    ∑ i ∈ s, max (-lw s v i) 0 = Zs s v := by
  have h0 := sum_lw_zero s v hv hc
  have : ∀ i ∈ s, max (-lw s v i) 0 = max (lw s v i) 0 - lw s v i := by
    intro i _
    rcases le_total 0 (lw s v i) with h | h
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, h0, sub_zero]; rfl
lemma abs_le_Zs (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (hc : 2 ≤ s.card) (i : ℕ)
    (hi : i ∈ s) : |lw s v i| ≤ Zs s v := by
  have h1 : max (lw s v i) 0 ≤ Zs s v :=
    Finset.single_le_sum (f := fun i => max (lw s v i) 0) (fun j _ => le_max_right _ _) hi
  have h2 : max (-lw s v i) 0 ≤ Zs s v := by
    rw [← Zs_neg s v hv hc]
    exact Finset.single_le_sum (f := fun i => max (-lw s v i) 0) (fun j _ => le_max_right _ _) hi
  rcases le_total 0 (lw s v i) with h | h
  · rw [abs_of_nonneg h]; exact le_trans (le_max_left _ _) h1
  · rw [abs_of_nonpos h]; exact le_trans (le_max_left _ _) h2
lemma Zs_pos (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (hc : 2 ≤ s.card) :
    0 < Zs s v := by
  obtain ⟨i, hi⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  exact lt_of_lt_of_le (abs_pos.2 (lw_ne_zero s v hv i hi)) (abs_le_Zs s v hv hc i hi)
lemma Zs_le (s : Finset ℕ) (v : ℕ → ℝ) : Zs s v ≤ ∑ i ∈ s, |lw s v i| := by
  apply Finset.sum_le_sum
  intro i _
  exact max_le (le_abs_self _) (abs_nonneg _)
lemma pp_nonneg (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (hc : 2 ≤ s.card) (σ : ℝ)
    (i : ℕ) : 0 ≤ pp s v σ i :=
  div_nonneg (le_max_right _ _) (Zs_pos s v hv hc).le
lemma pp_sum (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (hc : 2 ≤ s.card) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) : ∑ i ∈ s, pp s v σ i = 1 := by
  unfold pp
  rw [← Finset.sum_div]
  have hZ := Zs_pos s v hv hc
  rcases hσ with h | h
  · subst h; simp only [one_mul]; exact div_self hZ.ne'
  · subst h; simp only [neg_one_mul]; rw [Zs_neg s v hv hc]; exact div_self hZ.ne'
lemma pp_le (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (hc : 2 ≤ s.card) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (i : ℕ) : pp s v σ i ≤ |lw s v i| / Zs s v := by
  unfold pp
  apply div_le_div_of_nonneg_right _ (Zs_pos s v hv hc).le
  apply max_le _ (abs_nonneg _)
  rcases hσ with h | h <;> subst h
  · simpa using le_abs_self _
  · simpa using neg_le_abs _
lemma pp_diff (s : Finset ℕ) (v : ℕ → ℝ) (σ : ℝ) (i : ℕ) :
    pp s v σ i - pp s v (-σ) i = σ * lw s v i / Zs s v := by
  unfold pp
  rw [← sub_div]
  congr 1
  rcases le_total 0 (σ * lw s v i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
lemma pp_adj (s : Finset ℕ) (v : ℕ → ℝ) (hv : Set.InjOn v s) (hc : 2 ≤ s.card) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (a b : ℕ) (hab : lw s v a * lw s v b < 0) :
    min |lw s v a| |lw s v b| / Zs s v ≤ pp s v σ a + pp s v σ b := by
  have hZ := Zs_pos s v hv hc
  unfold pp
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hZ.le
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> subst h <;> norm_num
  have : (σ * lw s v a) * (σ * lw s v b) < 0 := by
    calc (σ * lw s v a) * (σ * lw s v b) = (σ * σ) * (lw s v a * lw s v b) := by ring
      _ < 0 := by rw [hσ2, one_mul]; exact hab
  have habs : ∀ x, |σ * x| = |x| := by
    intro x; rw [abs_mul]; rcases hσ with h | h <;> subst h <;> simp
  rcases lt_or_ge 0 (σ * lw s v a) with ha | ha
  · have hb : σ * lw s v b < 0 := by
      by_contra h; push Not at h; nlinarith
    rw [max_eq_left ha.le, max_eq_right hb.le, add_zero, ← habs (lw s v a), abs_of_pos ha]
    exact min_le_left _ _
  · have hb : 0 < σ * lw s v b := by
      by_contra h; push Not at h
      rcases lt_or_eq_of_le ha with ha' | ha'
      · nlinarith
      · rw [ha', zero_mul] at this; exact lt_irrefl _ this
    rw [max_eq_right ha, max_eq_left hb.le, zero_add, ← habs (lw s v b), abs_of_pos hb]
    exact min_le_right _ _
end CMMAux
end
end CMMpartA
section CMMpartP
open Finset
noncomputable section
namespace CMMAux
lemma Icc_eq_Ico (K : ℕ) : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
  ext x; simp [Finset.mem_Icc, Finset.mem_Ico]
lemma prod_Icc_id (K : ℕ) : ∏ i ∈ Finset.Icc 1 K, i = K.factorial := by
  rw [Icc_eq_Ico, Finset.prod_Ico_id_eq_factorial]
lemma prod_Icc_add (j K : ℕ) : j.factorial * ∏ i ∈ Finset.Icc 1 K, (j + i) = (j + K).factorial := by
  rw [← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range, Icc_eq_Ico]
  congr 1
  rw [Finset.range_eq_Ico]
  have := Finset.prod_Ico_add' (fun x => j + x) 0 K 1
  rw [show (0:ℕ) + 1 = 1 by rfl] at this
  rw [← this]
  apply Finset.prod_congr rfl
  intro x _; ring
lemma prod_left (j : ℕ) (hj : 1 ≤ j) : ∏ i ∈ Finset.Ico 1 j, (j - i) = (j - 1).factorial := by
  have := Finset.prod_Ico_reflect (fun x => x) 1 (m := j) (n := j) (by omega)
  rw [this]
  have h1 : j + 1 - j = 1 := by omega
  have h2 : j + 1 - 1 = j - 1 + 1 := by omega
  rw [h1, h2, Finset.prod_Ico_id_eq_factorial]
lemma prod_right (j K : ℕ) (hjK : j ≤ K) :
    ∏ i ∈ Finset.Ico (j + 1) (K + 1), (i - j) = (K - j).factorial := by
  have := Finset.prod_Ico_add' (fun x => x - j) 1 (K - j + 1) j
  simp only [Nat.add_sub_cancel] at this
  have h1 : 1 + j = j + 1 := by omega
  have h2 : K - j + 1 + j = K + 1 := by omega
  rw [h1, h2] at this
  rw [← this, Finset.prod_Ico_id_eq_factorial]
lemma prod_absdiff (K j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    ∏ i ∈ (Finset.Icc 1 K).erase j, |(j : ℝ) - i| =
      ((j - 1).factorial : ℝ) * ((K - j).factorial : ℝ) := by
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun i => i < j)]
  have hA : ((Finset.Icc 1 K).erase j).filter (fun i => i < j) = Finset.Ico 1 j := by
    ext x; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hB : ((Finset.Icc 1 K).erase j).filter (fun i => ¬ i < j) = Finset.Ico (j + 1) (K + 1) := by
    ext x; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hA, hB]
  congr 1
  · rw [← prod_left j hj1, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_Ico] at hi
    rw [Nat.cast_sub (by omega), abs_of_nonneg (by
      have : (i : ℝ) ≤ j := by exact_mod_cast hi.2.le
      linarith)]
  · rw [← prod_right j K hjK, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_Ico] at hi
    rw [Nat.cast_sub (by omega), abs_of_nonpos (by
      have : (j : ℝ) ≤ i := by exact_mod_cast (by omega : j ≤ i)
      linarith)]
    ring
lemma fact_sq_le (K j : ℕ) (hjK : j ≤ K) :
    K.factorial * K.factorial ≤ (K - j).factorial * (K + j).factorial := by
  have h1 := Nat.factorial_mul_descFactorial hjK
  have h2 := Nat.factorial_mul_ascFactorial K j
  have h3 : K.descFactorial j ≤ (K + 1).ascFactorial j :=
    le_trans (Nat.descFactorial_le_pow K j)
      (le_trans (Nat.pow_le_pow_left (Nat.le_succ K) j) (Nat.pow_succ_le_ascFactorial (K + 1) j))
  calc K.factorial * K.factorial = (K - j).factorial * K.descFactorial j * K.factorial := by
        rw [h1]
    _ ≤ (K - j).factorial * (K + 1).ascFactorial j * K.factorial := by gcongr
    _ = (K - j).factorial * (K + j).factorial := by rw [← h2]; ring
theorem Pbound (K j : ℕ) (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    ∏ i ∈ (Finset.Icc 1 K).erase j, ((i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2|) ≤ 2 := by
  set A := (Finset.Icc 1 K).erase j
  have hjmem : j ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨hj1, hjK⟩
  have hfac : ∀ i ∈ A, (i : ℝ) ^ 2 / |(j : ℝ) ^ 2 - (i : ℝ) ^ 2| =
      (i : ℝ) * (i : ℝ) / (|(j : ℝ) - i| * ((j : ℝ) + i)) := by
    intro i _
    rw [show (j : ℝ) ^ 2 - (i : ℝ) ^ 2 = ((j : ℝ) - i) * ((j : ℝ) + i) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + i), sq]
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, prod_absdiff K j hj1 hjK]
  set a := ∏ i ∈ A, (i : ℝ)
  set b := ∏ i ∈ A, ((j : ℝ) + i)
  have ha : a * j = K.factorial := by
    have := Finset.mul_prod_erase (Finset.Icc 1 K) (fun i => (i : ℝ)) hjmem
    have h2 : ∏ x ∈ Finset.Icc 1 K, (x : ℝ) = K.factorial := by
      rw [← Nat.cast_prod, prod_Icc_id]
    rw [h2] at this
    rw [mul_comm]; exact this
  have hb : (j.factorial : ℝ) * ((j + j) * b) = (j + K).factorial := by
    have := Finset.mul_prod_erase (Finset.Icc 1 K) (fun i => ((j : ℝ) + i)) hjmem
    have h2 := prod_Icc_add j K
    rw [this]
    have h3 : ((j + K).factorial : ℝ) = (j.factorial : ℝ) * ∏ i ∈ Finset.Icc 1 K, ((j : ℝ) + i) := by
      rw [← h2]; push_cast; rfl
    rw [h3]
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have hbpos : 0 < b := Finset.prod_pos (fun i _ => by positivity)
  have hcpos : (0 : ℝ) < ((j - 1).factorial : ℝ) * ((K - j).factorial : ℝ) := by positivity
  have h4 : (K.factorial : ℝ) * K.factorial ≤ (K - j).factorial * (K + j).factorial := by
    exact_mod_cast fact_sq_le K j hjK
  have hjf : (j : ℝ) * ((j - 1).factorial : ℝ) = j.factorial := by
    have := Nat.mul_factorial_pred (n := j) (by omega)
    exact_mod_cast this
  rw [div_le_iff₀ (by positivity)]
  have key : (a * a) * ((j : ℝ) * j * (j.factorial : ℝ)) ≤
      2 * ((((j - 1).factorial : ℝ) * ((K - j).factorial : ℝ)) * b) * ((j : ℝ) * j * (j.factorial : ℝ)) := by
    have e1 : (a * a) * ((j : ℝ) * j * (j.factorial : ℝ)) = (K.factorial : ℝ) * K.factorial * j.factorial := by
      rw [← ha]; ring
    have e2 : 2 * ((((j - 1).factorial : ℝ) * ((K - j).factorial : ℝ)) * b) * ((j : ℝ) * j * (j.factorial : ℝ))
        = ((j : ℝ) * ((j - 1).factorial : ℝ)) * ((K - j).factorial : ℝ) * ((j.factorial : ℝ) * ((j + j) * b)) := by
      ring
    rw [e1, e2, hjf, hb, add_comm j K]
    have hjf0 : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    nlinarith
  exact le_of_mul_le_mul_right key (by positivity)
end CMMAux
end
end CMMpartP
section CMMpartB
open Finset
noncomputable section
namespace CMMAux
def pt (η : ℝ) (r : ℕ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ r then η ^ i else (((i - r : ℕ) : ℝ)) ^ 2
def SS (r K : ℕ) : Finset ℕ := Finset.range (r + K + 1)
lemma pt_zero (η : ℝ) (r : ℕ) : pt η r 0 = 0 := by simp [pt]
lemma pt_small (η : ℝ) (r i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ r) : pt η r i = η ^ i := by
  unfold pt; rw [if_neg (by omega), if_pos h2]
lemma pt_large (η : ℝ) (r i : ℕ) (h : r < i) : pt η r i = (((i - r : ℕ) : ℝ)) ^ 2 := by
  unfold pt; rw [if_neg (by omega), if_neg (by omega)]
lemma one_le_large (r i : ℕ) (h : r < i) : (1 : ℝ) ≤ (((i - r : ℕ) : ℝ)) ^ 2 := by
  have : (1 : ℝ) ≤ ((i - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - r)
  nlinarith
lemma SS_card (r K : ℕ) : (SS r K).card = r + K + 1 := by simp [SS]
lemma mem_SS (r K i : ℕ) : i ∈ SS r K ↔ i ≤ r + K := by
  simp only [SS, Finset.mem_range]; omega
lemma pt_inj (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (r K : ℕ) : Set.InjOn (pt η r) (SS r K) := by
  intro i _ j _ h
  have hsm : ∀ k, 1 ≤ k → k ≤ r → 0 < pt η r k ∧ pt η r k < 1 := by
    intro k h1 h2
    rw [pt_small η r k h1 h2]
    exact ⟨pow_pos hη0 _, pow_lt_one₀ hη0.le hη1 (by omega)⟩
  have hlg : ∀ k, r < k → 1 ≤ pt η r k := by
    intro k hk; rw [pt_large η r k hk]; exact one_le_large r k hk
  rcases Nat.eq_zero_or_pos i with hi | hi <;> rcases Nat.eq_zero_or_pos j with hj | hj
  · omega
  · exfalso; subst hi; rw [pt_zero] at h
    by_cases hjr : j ≤ r
    · linarith [(hsm j hj hjr).1]
    · linarith [hlg j (by omega)]
  · exfalso; subst hj; rw [pt_zero] at h
    by_cases hir : i ≤ r
    · linarith [(hsm i hi hir).1]
    · linarith [hlg i (by omega)]
  · by_cases hir : i ≤ r <;> by_cases hjr : j ≤ r
    · rw [pt_small η r i hi hir, pt_small η r j hj hjr] at h
      exact pow_right_injective₀ hη0 (ne_of_lt hη1) h
    · exfalso; linarith [(hsm i hi hir).2, hlg j (by omega)]
    · exfalso; linarith [(hsm j hj hjr).2, hlg i (by omega)]
    · rw [pt_large η r i (by omega), pt_large η r j (by omega)] at h
      rw [pow_left_inj₀ (by positivity) (by positivity) two_ne_zero] at h
      have := Nat.cast_injective h
      omega
lemma one_sub_sum_le_prod (A : Finset ℕ) (a : ℕ → ℝ) (h : ∀ k ∈ A, 0 ≤ a k ∧ a k ≤ 1) :
    1 - ∑ k ∈ A, a k ≤ ∏ k ∈ A, (1 - a k) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x A hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hA := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    have hx' := h x (Finset.mem_insert_self _ _)
    have hP : 0 ≤ ∏ k ∈ A, (1 - a k) :=
      Finset.prod_nonneg (fun k hk => by linarith [(h k (Finset.mem_insert_of_mem hk)).2])
    have hS : 0 ≤ ∑ k ∈ A, a k :=
      Finset.sum_nonneg (fun k hk => (h k (Finset.mem_insert_of_mem hk)).1)
    nlinarith
lemma sum_inv_sq_shift (r K : ℕ) :
    ∑ i ∈ Finset.Ioc r (r + K), (1 : ℝ) / (((i - r : ℕ) : ℝ)) ^ 2 ≤ 2 := by
  have himg : Finset.Ioc r (r + K) = (Finset.Ioo 0 (K + 1)).image (fun j => r + j) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ioo]; constructor
    · intro hx; exact ⟨x - r, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [himg, Finset.sum_image (by intro a _ b _ h; simp only at h; omega)]
  have := sum_Ioo_inv_sq_le (α := ℝ) 0 (K + 1)
  simp only [Nat.cast_zero, zero_add, div_one] at this
  calc _ = ∑ i ∈ Finset.Ioo 0 (K + 1), ((i : ℝ) ^ 2)⁻¹ := by
          apply Finset.sum_congr rfl; intro j _; rw [Nat.add_sub_cancel_left, one_div]
    _ ≤ 2 := this
def rho (η : ℝ) (r K i : ℕ) : ℝ :=
  ∏ k ∈ ((SS r K).erase 0).erase i, |pt η r k| / |pt η r i - pt η r k|
def ex (r m : ℕ) : ℕ := ∑ k ∈ Finset.Ioc m r, (k - m)
lemma two_ex (r m : ℕ) (hm : m ≤ r) : 2 * ex r m = (r - m) * (r - m + 1) := by
  unfold ex
  have himg : Finset.Ioc m r = (Finset.range (r - m)).image (fun t => m + 1 + t) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]; constructor
    · intro hx; exact ⟨x - m - 1, by omega, by omega⟩
    · rintro ⟨t, ht, rfl⟩; omega
  rw [himg, Finset.sum_image (by intro a _ b _ h; simp only at h; omega)]
  have h1 : ∑ t ∈ Finset.range (r - m), (m + 1 + t - m) = ∑ t ∈ Finset.range (r - m), t + (r - m) := by
    rw [Finset.sum_congr rfl (fun t _ => (by omega : m + 1 + t - m = t + 1)), Finset.sum_add_distrib]
    simp
  rw [h1]
  have h2 := Finset.sum_range_id_mul_two (r - m)
  rcases Nat.eq_zero_or_pos (r - m) with h | h
  · rw [h]; simp
  · have : (r - m) * (r - m - 1) + 2 * (r - m) = (r - m) * (r - m + 1) := by
      rcases Nat.exists_eq_add_of_lt h with ⟨u, hu⟩
      rw [hu]; simp; ring
    omega
lemma two_sum_Icc (r : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 r, k = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring
lemma factor_small (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (r m k : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) (hkm : k ≠ m) :
    |pt η r k| / |pt η r m - pt η r k| =
      (if m < k then η ^ (k - m) else 1) / (1 - η ^ (if m < k then k - m else m - k)) := by
  rw [pt_small η r k hk1 hkr, pt_small η r m hm1 hmr, abs_of_pos (pow_pos hη0 _)]
  rcases lt_or_gt_of_ne hkm with h | h
  · 
    rw [if_neg (by omega), if_neg (by omega)]
    have e : η ^ m = η ^ k * η ^ (m - k) := by rw [← pow_add]; congr 1; omega
    have hlt : η ^ (m - k) < 1 := pow_lt_one₀ hη0.le hη1 (by omega)
    rw [e, abs_sub_comm, show η ^ k - η ^ k * η ^ (m - k) = η ^ k * (1 - η ^ (m - k)) by ring,
      abs_of_pos (by have := pow_pos hη0 k; nlinarith)]
    have : η ^ k ≠ 0 := (pow_pos hη0 _).ne'
    field_simp
  · rw [if_pos h, if_pos h]
    have e : η ^ k = η ^ m * η ^ (k - m) := by rw [← pow_add]; congr 1; omega
    have hlt : η ^ (k - m) < 1 := pow_lt_one₀ hη0.le hη1 (by omega)
    rw [e, show η ^ m - η ^ m * η ^ (k - m) = η ^ m * (1 - η ^ (k - m)) by ring,
      abs_of_pos (by have := pow_pos hη0 m; nlinarith)]
    have : η ^ m ≠ 0 := (pow_pos hη0 _).ne'
    have : 1 - η ^ (k - m) ≠ 0 := by linarith
    field_simp
lemma factor_large (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 8) (r m k : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r)
    (hk : r < k) :
    |pt η r k| / |pt η r m - pt η r k| = 1 / (1 - η ^ m / (((k - r : ℕ) : ℝ)) ^ 2) := by
  rw [pt_small η r m hm1 hmr, pt_large η r k hk]
  have h1 := one_le_large r k hk
  have hηm : η ^ m ≤ η := pow_le_of_le_one hη0.le (by linarith) (by omega)
  set J := (((k - r : ℕ) : ℝ)) ^ 2
  rw [abs_of_pos (by linarith), abs_sub_comm, abs_of_pos (by linarith)]
  have : J ≠ 0 := by linarith
  have : J - η ^ m ≠ 0 := by linarith
  field_simp
lemma rho_small (η : ℝ) (hη0 : 0 < η) (r K : ℕ) (hr : 2 ≤ r) (hη : η ≤ 1 / (2 * r + 4))
    (m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ r) :
    η ^ (ex r m) ≤ rho η r K m ∧ rho η r K m ≤ 2 * η ^ (ex r m) := by
  have hrpos : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hη8 : η ≤ 1 / 8 := le_trans hη (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hη1 : η < 1 := by linarith
  set T := ((SS r K).erase 0).erase m with hT
  have memT : ∀ k, k ∈ T ↔ k ≠ m ∧ k ≠ 0 ∧ k ≤ r + K := by
    intro k; rw [hT, Finset.mem_erase, Finset.mem_erase, mem_SS]
  set G : ℕ → ℝ := fun k => if k ≤ r ∧ m < k then η ^ (k - m) else 1 with hG
  set a : ℕ → ℝ := fun k => if k ≤ r then η ^ (if m < k then k - m else m - k)
    else η ^ m / (((k - r : ℕ) : ℝ)) ^ 2 with ha
  have hfac : ∀ k ∈ T, |pt η r k| / |pt η r m - pt η r k| = G k / (1 - a k) := by
    intro k hk
    rw [memT] at hk
    by_cases hkr : k ≤ r
    · rw [factor_small η hη0 hη1 r m k hm1 hmr (by omega) hkr hk.1]
      simp only [hG, ha, hkr, true_and, if_true]
    · rw [factor_large η hη0 hη8 r m k hm1 hmr (by omega)]
      simp only [hG, ha, hkr, false_and, if_false]
  have hηm : η ^ m ≤ η := pow_le_of_le_one hη0.le hη1.le (by omega)
  have ha_bd : ∀ k ∈ T, 0 ≤ a k ∧ a k ≤ η := by
    intro k hk
    rw [memT] at hk
    by_cases hkr : k ≤ r
    · simp only [ha, hkr, if_true]
      refine ⟨by positivity, pow_le_of_le_one hη0.le hη1.le ?_⟩
      split_ifs <;> omega
    · simp only [ha, hkr, if_false]
      have h1 := one_le_large r k (by omega)
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  have hGprod : ∏ k ∈ T, G k = η ^ (ex r m) := by
    rw [hG, ← Finset.prod_filter]
    have : T.filter (fun k => k ≤ r ∧ m < k) = Finset.Ioc m r := by
      ext k; rw [Finset.mem_filter, memT, Finset.mem_Ioc]; omega
    rw [this, Finset.prod_pow_eq_pow_sum]; rfl
  have hsum : ∑ k ∈ T, a k ≤ (r + 2) * η := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun k => k ≤ r)]
    have h1 : ∑ k ∈ T.filter (fun k => k ≤ r), a k ≤ r * η := by
      have hsub : T.filter (fun k => k ≤ r) ⊆ Finset.Icc 1 r := by
        intro k hk; rw [Finset.mem_filter, memT] at hk; rw [Finset.mem_Icc]; omega
      calc ∑ k ∈ T.filter (fun k => k ≤ r), a k ≤ ∑ k ∈ T.filter (fun k => k ≤ r), η :=
            Finset.sum_le_sum (fun k hk => (ha_bd k (Finset.mem_filter.1 hk).1).2)
        _ = (T.filter (fun k => k ≤ r)).card * η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ r * η := by
            gcongr
            have := Finset.card_le_card hsub
            simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
            exact_mod_cast this
    have h2 : ∑ k ∈ T.filter (fun k => ¬ k ≤ r), a k ≤ 2 * η := by
      have : T.filter (fun k => ¬ k ≤ r) = Finset.Ioc r (r + K) := by
        ext k; rw [Finset.mem_filter, memT, Finset.mem_Ioc]; omega
      rw [this]
      calc ∑ k ∈ Finset.Ioc r (r + K), a k
          ≤ ∑ k ∈ Finset.Ioc r (r + K), η * (1 / (((k - r : ℕ) : ℝ)) ^ 2) := by
            apply Finset.sum_le_sum
            intro k hk
            rw [Finset.mem_Ioc] at hk
            simp only [ha, show ¬ k ≤ r by omega, if_false]
            have h1 := one_le_large r k (by omega)
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right hηm (by linarith)
        _ = η * ∑ k ∈ Finset.Ioc r (r + K), (1 / (((k - r : ℕ) : ℝ)) ^ 2) := by
            rw [Finset.mul_sum]
        _ ≤ η * 2 := by gcongr; exact sum_inv_sq_shift r K
        _ = 2 * η := by ring
    linarith
  have hP1 : ∏ k ∈ T, (1 - a k) ≤ 1 :=
    Finset.prod_le_one (fun k hk => by linarith [(ha_bd k hk).2]) (fun k hk => by linarith [(ha_bd k hk).1])
  have hP2 : 1 / 2 ≤ ∏ k ∈ T, (1 - a k) := by
    have := one_sub_sum_le_prod T a (fun k hk => ⟨(ha_bd k hk).1, by linarith [(ha_bd k hk).2]⟩)
    have h3 : (r + 2) * η ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hη
      nlinarith
    linarith
  have hrho : rho η r K m = η ^ (ex r m) / ∏ k ∈ T, (1 - a k) := by
    unfold rho
    rw [← hT, Finset.prod_congr rfl hfac, Finset.prod_div_distrib, hGprod]
  have hE : 0 < η ^ (ex r m) := pow_pos hη0 _
  rw [hrho]
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith
lemma rho_large (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 8) (r K i : ℕ) (hri : r < i) (hiK : i ≤ r + K) :
    rho η r K i ≤ 2 ^ (r + 1) * η ^ (∑ k ∈ Finset.Icc 1 r, k) / ((((i - r : ℕ) : ℝ)) ^ 2) ^ r := by
  set T := ((SS r K).erase 0).erase i with hT
  have memT : ∀ k, k ∈ T ↔ k ≠ i ∧ k ≠ 0 ∧ k ≤ r + K := by
    intro k; rw [hT, Finset.mem_erase, Finset.mem_erase, mem_SS]
  set J := (((i - r : ℕ) : ℝ)) ^ 2 with hJ
  have hJ1 : 1 ≤ J := one_le_large r i hri
  unfold rho
  rw [← hT, ← Finset.prod_filter_mul_prod_filter_not T (fun k => k ≤ r)]
  have hA : T.filter (fun k => k ≤ r) = Finset.Icc 1 r := by
    ext k; rw [Finset.mem_filter, memT, Finset.mem_Icc]; omega
  have hB : T.filter (fun k => ¬ k ≤ r) =
      ((Finset.Icc 1 K).erase (i - r)).image (fun j => r + j) := by
    ext k; rw [Finset.mem_filter, memT, Finset.mem_image]
    constructor
    · intro hk; refine ⟨k - r, ?_, by omega⟩
      rw [Finset.mem_erase, Finset.mem_Icc]; omega
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_erase, Finset.mem_Icc] at hj; omega
  rw [hA, hB, Finset.prod_image (by intro a _ b _ h; simp only at h; omega)]
  have h1 : ∏ k ∈ Finset.Icc 1 r, |pt η r k| / |pt η r i - pt η r k| ≤
      ∏ k ∈ Finset.Icc 1 r, (2 * η ^ k / J) := by
    apply Finset.prod_le_prod (fun k _ => by positivity)
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [pt_small η r k hk.1 hk.2, pt_large η r i hri, ← hJ]
    have hk8 : η ^ k ≤ 1 / 8 := le_trans (pow_le_of_le_one hη0.le (by linarith) (by omega)) hη
    rw [abs_of_pos (pow_pos hη0 _), abs_of_pos (by linarith),
      div_le_div_iff₀ (by linarith) (by linarith)]
    have := pow_pos hη0 k
    nlinarith
  have h2 : ∏ x ∈ (Finset.Icc 1 K).erase (i - r), |pt η r (r + x)| / |pt η r i - pt η r (r + x)| ≤ 2 := by
    have := Pbound K (i - r) (by omega) (by omega)
    refine le_trans (le_of_eq ?_) this
    apply Finset.prod_congr rfl
    intro x hx
    rw [Finset.mem_erase, Finset.mem_Icc] at hx
    rw [pt_large η r (r + x) (by omega), pt_large η r i hri, Nat.add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
  have h3 : ∏ k ∈ Finset.Icc 1 r, (2 * η ^ k / J) = 2 ^ r * η ^ (∑ k ∈ Finset.Icc 1 r, k) / J ^ r := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum, Nat.card_Icc, Nat.add_sub_cancel]
  have hpos1 : 0 ≤ ∏ k ∈ Finset.Icc 1 r, |pt η r k| / |pt η r i - pt η r k| :=
    Finset.prod_nonneg (fun k _ => by positivity)
  calc _ ≤ (2 ^ r * η ^ (∑ k ∈ Finset.Icc 1 r, k) / J ^ r) * 2 := by
        rw [← h3]; exact mul_le_mul h1 h2 (Finset.prod_nonneg (fun k _ => by positivity))
          (by positivity)
    _ = _ := by ring
lemma rho_nonneg (η : ℝ) (r K i : ℕ) : 0 ≤ rho η r K i :=
  Finset.prod_nonneg (fun k _ => by positivity)
end CMMAux
end
end CMMpartB
section CMMpartC
open Finset
noncomputable section
namespace CMMAux
lemma SS_split (r K : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ SS r K, f i = f 0 + ∑ i ∈ Finset.Icc 1 r, f i + ∑ i ∈ Finset.Ioc r (r + K), f i := by
  have h : SS r K = insert 0 (Finset.Icc 1 r ∪ Finset.Ioc r (r + K)) := by
    ext i; rw [mem_SS, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h, Finset.sum_insert (by simp), Finset.sum_union (by
    rw [Finset.disjoint_left]; intro a ha hb; rw [Finset.mem_Icc] at ha; rw [Finset.mem_Ioc] at hb; omega),
    add_assoc]
structure Hyp (η : ℝ) (r K : ℕ) : Prop where
  pos : 0 < η
  small : η ≤ 1 / (2 * r + 4)
  r2 : 2 ≤ r
  K1 : 1 ≤ K
lemma Hyp.le8 {η : ℝ} {r K : ℕ} (h : Hyp η r K) : η ≤ 1 / 8 := by
  have hr : (2 : ℝ) ≤ r := by exact_mod_cast h.r2
  exact le_trans h.small (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
lemma Hyp.lt1 {η : ℝ} {r K : ℕ} (h : Hyp η r K) : η < 1 := by linarith [h.le8]
lemma Hyp.inj {η : ℝ} {r K : ℕ} (h : Hyp η r K) : Set.InjOn (pt η r) (SS r K) :=
  pt_inj η h.pos h.lt1 r K
lemma Hyp.card {η : ℝ} {r K : ℕ} (h : Hyp η r K) : 2 ≤ (SS r K).card := by
  rw [SS_card]; have := h.r2; omega
def Er (r : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 r, k
lemma Hyp.tail {η : ℝ} {r K : ℕ} (h : Hyp η r K) : 2 ^ (r + 2) * η ^ (Er r) ≤ 1 := by
  have hEr : r ≤ Er r := by
    have := two_sum_Icc r; have hr := h.r2; unfold Er; nlinarith
  have h1 : η ^ (Er r) ≤ η ^ r := pow_le_pow_of_le_one h.pos.le h.lt1.le hEr
  have h2 : η ^ r ≤ (1 / 8) ^ r := pow_le_pow_left₀ h.pos.le h.le8 r
  have h3 : (2 : ℝ) ^ (r + 2) * (1 / 8) ^ r ≤ 1 := by
    rw [pow_add, show (1 / 8 : ℝ) = (1 / 2) ^ 3 by norm_num, ← pow_mul]
    have : (2 : ℝ) ^ r * 2 ^ 2 * (1 / 2) ^ (3 * r) = 4 * (1 / 2) ^ (2 * r) := by
      rw [show 3 * r = r + 2 * r by ring, pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]
      rw [show (2 : ℝ) ^ r * 4 * ((1 / 2) ^ r * (1 / 2) ^ (2 * r)) =
        4 * ((2 : ℝ) * (1 / 2)) ^ r * (1 / 2) ^ (2 * r) by rw [mul_pow]; ring]
      norm_num
    rw [this]
    have hr := h.r2
    have : (1 / 2 : ℝ) ^ (2 * r) ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  calc 2 ^ (r + 2) * η ^ (Er r) ≤ 2 ^ (r + 2) * (1 / 8) ^ r := by gcongr; exact le_trans h1 h2
    _ ≤ 1 := h3
lemma lw_eq {η : ℝ} {r K : ℕ} (h : Hyp η r K) (i : ℕ) (hi : i ∈ SS r K) (hi0 : i ≠ 0) :
    |lw (SS r K) (pt η r) i| = |lw (SS r K) (pt η r) 0| * rho η r K i := by
  unfold rho
  exact lw_ratio _ _ h.inj 0 i (by rw [mem_SS]; omega) hi hi0 (pt_zero η r)
lemma large_term {η : ℝ} {r K : ℕ} (h : Hyp η r K) (i : ℕ) (hri : r < i) (hiK : i ≤ r + K)
    (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ (r : ℝ) - 1) :
    rho η r K i * (pt η r i) ^ q ≤ 2 ^ (r + 1) * η ^ (Er r) * (1 / (((i - r : ℕ) : ℝ)) ^ 2) := by
  have hrho := rho_large η h.pos h.le8 r K i hri hiK
  rw [pt_large η r i hri]
  set J := (((i - r : ℕ) : ℝ)) ^ 2
  have hJ := one_le_large r i hri
  have hr1 : 1 ≤ r := by have := h.r2; omega
  have hJq : J ^ q ≤ J ^ (r - 1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hJ
    rw [Nat.cast_sub hr1]; simpa using hq
  have hJr : J ^ r = J ^ (r - 1) * J := by rw [← pow_succ]; congr 1; omega
  have hpos : 0 < J ^ (r - 1) := by positivity
  have hη := h.pos
  calc rho η r K i * J ^ q ≤ (2 ^ (r + 1) * η ^ (Er r) / J ^ r) * J ^ (r - 1) :=
        mul_le_mul hrho hJq (Real.rpow_nonneg (by positivity) _)
          (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hη.le _)) (by positivity))
    _ = 2 ^ (r + 1) * η ^ (Er r) * (1 / J) := by
        rw [hJr]; field_simp
lemma large_sum {η : ℝ} {r K : ℕ} (h : Hyp η r K) (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ (r : ℝ) - 1) :
    ∑ i ∈ Finset.Ioc r (r + K), rho η r K i * (pt η r i) ^ q ≤ 2 ^ (r + 2) * η ^ (Er r) := by
  calc ∑ i ∈ Finset.Ioc r (r + K), rho η r K i * (pt η r i) ^ q
      ≤ ∑ i ∈ Finset.Ioc r (r + K), 2 ^ (r + 1) * η ^ (Er r) * (1 / (((i - r : ℕ) : ℝ)) ^ 2) := by
        apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_Ioc] at hi
        exact large_term h i hi.1 hi.2 q hq0 hq
    _ = 2 ^ (r + 1) * η ^ (Er r) * ∑ i ∈ Finset.Ioc r (r + K), (1 / (((i - r : ℕ) : ℝ)) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ 2 ^ (r + 1) * η ^ (Er r) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_shift r K) (mul_nonneg (by positivity) (pow_nonneg h.pos.le _))
    _ = 2 ^ (r + 2) * η ^ (Er r) := by ring
lemma D_pos {η : ℝ} {r K : ℕ} (h : Hyp η r K) : 0 < |lw (SS r K) (pt η r) 0| :=
  abs_pos.2 (lw_ne_zero _ _ h.inj 0 (by rw [mem_SS]; omega))
lemma D_le_Z {η : ℝ} {r K : ℕ} (h : Hyp η r K) :
    |lw (SS r K) (pt η r) 0| ≤ Zs (SS r K) (pt η r) :=
  abs_le_Zs _ _ h.inj h.card 0 (by rw [mem_SS]; omega)
lemma Z_le {η : ℝ} {r K : ℕ} (h : Hyp η r K) :
    Zs (SS r K) (pt η r) ≤ |lw (SS r K) (pt η r) 0| * (2 * r + 2) := by
  set D := |lw (SS r K) (pt η r) 0|
  have hD := D_pos h
  refine le_trans (Zs_le _ _) ?_
  rw [SS_split]
  change D + _ + _ ≤ _
  have h1 : ∑ i ∈ Finset.Icc 1 r, |lw (SS r K) (pt η r) i| ≤ D * (2 * r) := by
    calc ∑ i ∈ Finset.Icc 1 r, |lw (SS r K) (pt η r) i| ≤ ∑ i ∈ Finset.Icc 1 r, D * 2 := by
          apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_Icc] at hi
          rw [lw_eq h i (by rw [mem_SS]; omega) (by omega)]
          have := (rho_small η h.pos r K h.r2 h.small i hi.1 hi.2).2
          have h2 : η ^ (ex r i) ≤ 1 := pow_le_one₀ h.pos.le h.lt1.le
          nlinarith
      _ = D * (2 * r) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  have h2 : ∑ i ∈ Finset.Ioc r (r + K), |lw (SS r K) (pt η r) i| ≤ D := by
    have hr2 : (2:ℝ) ≤ r := by exact_mod_cast h.r2
    have hls := large_sum h 0 le_rfl (by linarith)
    simp only [Real.rpow_zero, mul_one] at hls
    calc ∑ i ∈ Finset.Ioc r (r + K), |lw (SS r K) (pt η r) i|
        = D * ∑ i ∈ Finset.Ioc r (r + K), rho η r K i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_Ioc] at hi
          exact lw_eq h i (by rw [mem_SS]; omega) (by omega)
      _ ≤ D * 1 := by gcongr; exact le_trans hls h.tail
      _ = D := mul_one D
  linarith
lemma adj {η : ℝ} {r K : ℕ} (h : Hyp η r K) :
    lw (SS r K) (pt η r) r * lw (SS r K) (pt η r) (r - 1) < 0 := by
  have hr := h.r2
  have hη1 := h.lt1
  have hη0 := h.pos
  have hvr : pt η r r = η ^ r := pt_small η r r (by omega) le_rfl
  have hvr1 : pt η r (r - 1) = η ^ (r - 1) := pt_small η r (r - 1) (by omega) (by omega)
  have hlt : η ^ r < η ^ (r - 1) := pow_lt_pow_right_of_lt_one₀ hη0 hη1 (by omega)
  apply lw_adj _ _ r (r - 1) (by rw [mem_SS]; omega) (by rw [mem_SS]; omega) (by omega)
    (by rw [hvr, hvr1]; exact hlt.ne)
  intro k hk hkr hkr1
  rw [mem_SS] at hk
  rw [hvr, hvr1]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; rw [pt_zero]; have := pow_pos hη0 r; have := pow_pos hη0 (r - 1); nlinarith
  · by_cases hkr' : k ≤ r
    · rw [pt_small η r k h0 hkr']
      have : η ^ (r - 1) < η ^ k := pow_lt_pow_right_of_lt_one₀ hη0 hη1 (by omega)
      nlinarith
    · rw [pt_large η r k (by omega)]
      have := one_le_large r k (by omega)
      have : η ^ (r - 1) < 1 := pow_lt_one₀ hη0.le hη1 (by omega)
      nlinarith
end CMMAux
end
end CMMpartC
section CMMpartD
open Finset MeasureTheory
open WangRenyiEntropy.Noninteger
noncomputable section
namespace CMMAux
def mkLaw (M : ℝ) (s : Finset ℕ) (v : ℕ → ℝ) (p : ℕ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hs : ∑ i ∈ s, p i = 1) (hv : ∀ i ∈ s, v i ∈ Set.Icc 0 M) : BoundedLaw M where
  law := ⟨finLaw s v p, ⟨finLaw_univ s v p hp hs⟩⟩
  supported := finLaw_set s v p hp hs _ measurableSet_Icc hv
lemma moment_mkLaw (M : ℝ) (s : Finset ℕ) (v : ℕ → ℝ) (p : ℕ → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hs : ∑ i ∈ s, p i = 1) (hv : ∀ i ∈ s, v i ∈ Set.Icc 0 M) (q : ℝ) :
    moment (mkLaw M s v p hp hs hv) q = ∑ i ∈ s, p i * (v i) ^ q :=
  integral_finLaw s v p hp (fun x => Real.rpow x q)
lemma pt_mem {η : ℝ} {r K : ℕ} (h : Hyp η r K) (i : ℕ) (hi : i ∈ SS r K) :
    pt η r i ∈ Set.Icc (0 : ℝ) ((K : ℝ) ^ 2) := by
  rw [mem_SS] at hi
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast h.K1
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; rw [pt_zero]; exact ⟨le_rfl, by positivity⟩
  · by_cases hir : i ≤ r
    · rw [pt_small η r i h0 hir]
      have := pow_le_one₀ (n := i) h.pos.le h.lt1.le
      exact ⟨pow_nonneg h.pos.le _, by nlinarith⟩
    · rw [pt_large η r i (by omega)]
      have : ((i - r : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : i - r ≤ K)
      exact ⟨by positivity, by
        have h0' : (0 : ℝ) ≤ ((i - r : ℕ) : ℝ) := by positivity
        nlinarith⟩
lemma pt_nonneg {η : ℝ} {r K : ℕ} (h : Hyp η r K) (i : ℕ) (hi : i ∈ SS r K) : 0 ≤ pt η r i :=
  (pt_mem h i hi).1
abbrev Mom (η : ℝ) (r K : ℕ) (σ q : ℝ) : ℝ := ∑ i ∈ SS r K, pp (SS r K) (pt η r) σ i * (pt η r i) ^ q
lemma pp_le_rho {η : ℝ} {r K : ℕ} (h : Hyp η r K) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (i : ℕ)
    (hi : i ∈ SS r K) (hi0 : i ≠ 0) :
    pp (SS r K) (pt η r) σ i ≤ |lw (SS r K) (pt η r) 0| / Zs (SS r K) (pt η r) * rho η r K i := by
  refine le_trans (pp_le _ _ h.inj h.card σ hσ i) (le_of_eq ?_)
  rw [lw_eq h i hi hi0]; ring
lemma mom_upper {η : ℝ} {r K : ℕ} (h : Hyp η r K) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (q : ℝ)
    (hq0 : 0 < q) (hq : q ≤ (r : ℝ) - 1) : Mom η r K σ q ≤ 2 := by
  unfold Mom
  rw [SS_split]
  have hZ := Zs_pos _ _ h.inj h.card
  have hDZ : |lw (SS r K) (pt η r) 0| / Zs (SS r K) (pt η r) ≤ 1 :=
    (div_le_one hZ).2 (D_le_Z h)
  have hDZ0 : 0 ≤ |lw (SS r K) (pt η r) 0| / Zs (SS r K) (pt η r) := by positivity
  have t0 : pp (SS r K) (pt η r) σ 0 * pt η r 0 ^ q = 0 := by
    rw [pt_zero, Real.zero_rpow hq0.ne', mul_zero]
  have t1 : ∑ i ∈ Finset.Icc 1 r, pp (SS r K) (pt η r) σ i * pt η r i ^ q ≤ 1 := by
    calc ∑ i ∈ Finset.Icc 1 r, pp (SS r K) (pt η r) σ i * pt η r i ^ q
        ≤ ∑ i ∈ Finset.Icc 1 r, pp (SS r K) (pt η r) σ i := by
          apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_Icc] at hi
          have hp := pp_nonneg _ _ h.inj h.card σ i
          rw [pt_small η r i hi.1 hi.2]
          have : (η ^ i) ^ q ≤ 1 :=
            Real.rpow_le_one (pow_nonneg h.pos.le _) (pow_le_one₀ h.pos.le h.lt1.le) hq0.le
          nlinarith
      _ ≤ ∑ i ∈ SS r K, pp (SS r K) (pt η r) σ i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi; rw [Finset.mem_Icc] at hi; rw [mem_SS]; omega
          · intro i _ _; exact pp_nonneg _ _ h.inj h.card σ i
      _ = 1 := pp_sum _ _ h.inj h.card σ hσ
  have t2 : ∑ i ∈ Finset.Ioc r (r + K), pp (SS r K) (pt η r) σ i * pt η r i ^ q ≤ 1 := by
    calc ∑ i ∈ Finset.Ioc r (r + K), pp (SS r K) (pt η r) σ i * pt η r i ^ q
        ≤ ∑ i ∈ Finset.Ioc r (r + K), rho η r K i * pt η r i ^ q := by
          apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_Ioc] at hi
          have hi' : i ∈ SS r K := by rw [mem_SS]; omega
          have h1 := pp_le_rho h σ hσ i hi' (by omega)
          have h2 : 0 ≤ pt η r i ^ q := Real.rpow_nonneg (pt_nonneg h i hi') _
          have h3 := rho_nonneg η r K i
          have h4 : pp (SS r K) (pt η r) σ i ≤ rho η r K i := by nlinarith
          exact mul_le_mul_of_nonneg_right h4 h2
      _ ≤ 2 ^ (r + 2) * η ^ (Er r) := large_sum h q hq0.le hq
      _ ≤ 1 := h.tail
  linarith
lemma ex_self (r : ℕ) : ex r r = 0 := by simp [ex]
lemma ex_pred (r : ℕ) (hr : 1 ≤ r) : ex r (r - 1) = 1 := by
  have := two_ex r (r - 1) (by omega)
  have h2 : r - (r - 1) = 1 := by omega
  rw [h2] at this; omega
lemma mom_lower {η : ℝ} {r K : ℕ} (h : Hyp η r K) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (q : ℝ)
    (hq0 : 0 ≤ q) : η / (2 * r + 2) * (η ^ r) ^ q ≤ Mom η r K σ q := by
  unfold Mom
  have hr := h.r2
  have hη0 := h.pos
  set s := SS r K
  set D := |lw s (pt η r) 0|
  set Z := Zs s (pt η r)
  have hD := D_pos h
  have hZ := Zs_pos _ _ h.inj h.card
  have hrS : r ∈ s := by rw [mem_SS]; omega
  have hr1S : r - 1 ∈ s := by rw [mem_SS]; omega
  have hnn : ∀ i ∈ s, 0 ≤ pp s (pt η r) σ i * pt η r i ^ q := fun i hi =>
    mul_nonneg (pp_nonneg _ _ h.inj h.card σ i) (Real.rpow_nonneg (pt_nonneg h i hi) _)
  have hsum := Finset.add_le_sum hnn hrS hr1S (by omega)
  have hvr : pt η r r = η ^ r := pt_small η r r (by omega) le_rfl
  have hvr1 : pt η r (r - 1) = η ^ (r - 1) := pt_small η r (r - 1) (by omega) (by omega)
  have hmono : (η ^ r) ^ q ≤ (η ^ (r - 1)) ^ q :=
    Real.rpow_le_rpow (pow_nonneg hη0.le _) (pow_le_pow_of_le_one hη0.le h.lt1.le (by omega)) hq0
  have hadj := pp_adj s (pt η r) h.inj h.card σ hσ r (r - 1) (adj h)
  have hmin : D * η ≤ min |lw s (pt η r) r| |lw s (pt η r) (r - 1)| := by
    apply le_min
    · rw [lw_eq h r hrS (by omega)]
      have := (rho_small η hη0 r K h.r2 h.small r (by omega) le_rfl).1
      rw [ex_self, pow_zero] at this
      nlinarith [h.lt1]
    · rw [lw_eq h (r - 1) hr1S (by omega)]
      have := (rho_small η hη0 r K h.r2 h.small (r - 1) (by omega) (by omega)).1
      rw [ex_pred r (by omega), pow_one] at this
      nlinarith
  have hZle := Z_le h
  have hpp : η / (2 * r + 2) ≤ pp s (pt η r) σ r + pp s (pt η r) σ (r - 1) := by
    refine le_trans ?_ hadj
    rw [div_le_div_iff₀ (by positivity) hZ]
    calc η * Z ≤ η * (D * (2 * r + 2)) := by gcongr
      _ = D * η * (2 * r + 2) := by ring
      _ ≤ _ := by gcongr
  rw [hvr, hvr1] at hsum
  have hq1 : 0 ≤ (η ^ r) ^ q := Real.rpow_nonneg (pow_nonneg hη0.le _) _
  have hp1 := pp_nonneg s (pt η r) h.inj h.card σ r
  have hp2 := pp_nonneg s (pt η r) h.inj h.card σ (r - 1)
  calc η / (2 * r + 2) * (η ^ r) ^ q
      ≤ (pp s (pt η r) σ r + pp s (pt η r) σ (r - 1)) * (η ^ r) ^ q :=
        mul_le_mul_of_nonneg_right hpp hq1
    _ ≤ pp s (pt η r) σ r * (η ^ r) ^ q + pp s (pt η r) σ (r - 1) * (η ^ (r - 1)) ^ q := by
        nlinarith
    _ ≤ _ := hsum
end CMMAux
end
end CMMpartD
section CMMpartE
open Finset MeasureTheory
open WangRenyiEntropy.Noninteger
noncomputable section
namespace CMMAux
lemma fgap (α : ℝ) (n0 s : ℕ) (δ : ℝ) (h1 : δ ≤ α - n0) (h2 : δ ≤ (n0 : ℝ) + 1 - α) (hδ : 0 ≤ δ)
    (hs : s ≠ n0) :
    (n0 : ℝ) * (n0 + 1) / 2 - n0 * α + δ ≤ (s : ℝ) * (s + 1) / 2 - s * α := by
  have key : (s : ℝ) * (s + 1) / 2 - s * α - ((n0 : ℝ) * (n0 + 1) / 2 - n0 * α) =
      ((s : ℝ) - n0) * (((s : ℝ) + n0 + 1) / 2 - α) := by ring
  rcases lt_or_gt_of_ne hs with h | h
  · have hs1 : (s : ℝ) + 1 ≤ n0 := by exact_mod_cast h
    have e : 1 * (α - n0) ≤ ((n0 : ℝ) - s) * (α - ((s : ℝ) + n0 + 1) / 2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  · have hs1 : (n0 : ℝ) + 1 ≤ s := by exact_mod_cast h
    have e : 1 * ((n0 : ℝ) + 1 - α) ≤ ((s : ℝ) - n0) * (((s : ℝ) + n0 + 1) / 2 - α) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
lemma ex_real (r m : ℕ) (hm : m ≤ r) :
    (ex r m : ℝ) = ((r - m : ℕ) : ℝ) * (((r - m : ℕ) : ℝ) + 1) / 2 := by
  have := two_ex r m hm
  have h : (2 : ℝ) * (ex r m : ℝ) = ((r - m : ℕ) : ℝ) * (((r - m : ℕ) : ℝ) + 1) := by
    exact_mod_cast this
  linarith
lemma Er_real (r : ℕ) : (Er r : ℝ) = (r : ℝ) * ((r : ℝ) + 1) / 2 := by
  have := two_sum_Icc r
  have h : (2 : ℝ) * (Er r : ℝ) = (r : ℝ) * ((r : ℝ) + 1) := by unfold Er; exact_mod_cast this
  linarith
lemma pow_alpha (η : ℝ) (hη : 0 < η) (e m : ℕ) (α : ℝ) :
    η ^ e * (η ^ m) ^ α = η ^ ((e : ℝ) + m * α) := by
  rw [Real.rpow_add hη, Real.rpow_natCast, ← Real.rpow_natCast η m, ← Real.rpow_mul hη.le]
theorem alpha_ratio {η : ℝ} {r K : ℕ} (h : Hyp η r K) (α R δ : ℝ) (n0 : ℕ)
    (hα0 : (n0 : ℝ) < α) (hα1 : α < n0 + 1) (hr : r = 2 * n0 + 4)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ α - n0) (hδ2 : δ ≤ (n0 : ℝ) + 1 - α) (hR : 1 < R)
    (hηδ : R * (2 * r + 2 ^ (r + 2)) * η ^ δ ≤ 1)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hσm : 0 < σ * lw (SS r K) (pt η r) (r - n0)) :
    R * Mom η r K (-σ) α ≤ Mom η r K σ α := by
  set s := SS r K
  set v := pt η r
  set D := |lw s v 0|
  set Z := Zs s v
  set ms := r - n0 with hms
  have hη0 := h.pos
  have hη1 := h.lt1
  have hD := D_pos h
  have hZ := Zs_pos _ _ h.inj h.card
  have hDZ : 0 < D / Z := div_pos hD hZ
  have hmsS : ms ∈ s := by rw [mem_SS]; omega
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with h | h <;> subst h <;> norm_num
  have hαpos : 0 < α := by have : (0:ℝ) ≤ n0 := by positivity
                           linarith
  set X := (ex r ms : ℝ) + ms * α with hX
  have gap_small : ∀ m, 1 ≤ m → m ≤ r → m ≠ ms → X + δ ≤ (ex r m : ℝ) + m * α := by
    intro m hm1 hmr hne
    have hg := fgap α n0 (r - m) δ hδ1 hδ2 hδ0.le (by omega)
    rw [hX, ex_real r ms (by omega), ex_real r m hmr]
    have e1 : (r - ms : ℕ) = n0 := by omega
    rw [e1]
    have e2 : (ms : ℝ) = r - n0 := by rw [hms, Nat.cast_sub (by omega)]
    have e3 : (m : ℝ) = r - ((r - m : ℕ) : ℝ) := by rw [Nat.cast_sub hmr]; ring
    rw [e2, e3]
    nlinarith
  have gap_large : X + δ ≤ (Er r : ℝ) := by
    have hg := fgap α n0 r δ hδ1 hδ2 hδ0.le (by omega)
    rw [hX, ex_real r ms (by omega), Er_real r]
    have e1 : (r - ms : ℕ) = n0 := by omega
    rw [e1]
    have e2 : (ms : ℝ) = r - n0 := by rw [hms, Nat.cast_sub (by omega)]
    rw [e2]
    nlinarith
  have rp_le : ∀ y : ℝ, X + δ ≤ y → η ^ y ≤ η ^ X * η ^ δ := by
    intro y hy
    rw [← Real.rpow_add hη0]
    exact Real.rpow_le_rpow_of_exponent_ge hη0 hη1.le hy
  have hM1 : D / Z * η ^ X ≤ Mom η r K σ α := by
    unfold Mom
    have hnn : ∀ i ∈ s, 0 ≤ pp s v σ i * (v i) ^ α := fun i hi =>
      mul_nonneg (pp_nonneg _ _ h.inj h.card σ i) (Real.rpow_nonneg (pt_nonneg h i hi) _)
    refine le_trans ?_ (Finset.single_le_sum hnn hmsS)
    have hpp : pp s v σ ms = |lw s v ms| / Z := by
      unfold pp; rw [max_eq_left hσm.le]
      congr 1
      rcases hσ with h1 | h1 <;> subst h1
      · rw [one_mul] at hσm ⊢; exact (abs_of_pos hσm).symm
      · have : lw s v ms < 0 := by linarith
        rw [abs_of_neg this]; ring
    rw [hpp, lw_eq h ms hmsS (by omega), show v ms = η ^ ms from pt_small η r ms (by omega) (by omega)]
    have hrho := (rho_small η hη0 r K h.r2 h.small ms (by omega) (by omega)).1
    have hpa := pow_alpha η hη0 (ex r ms) ms α
    have h3 : 0 ≤ (η ^ ms) ^ α := Real.rpow_nonneg (pow_nonneg hη0.le _) _
    calc D / Z * η ^ X = D / Z * (η ^ (ex r ms) * (η ^ ms) ^ α) := by rw [hpa]
      _ ≤ D / Z * (rho η r K ms * (η ^ ms) ^ α) := by gcongr
      _ = D * rho η r K ms / Z * (η ^ ms) ^ α := by ring
  have hM0 : Mom η r K (-σ) α ≤ D / Z * (η ^ X * η ^ δ) * (2 * r + 2 ^ (r + 2)) := by
    unfold Mom
    rw [SS_split]
    have t0 : pp s v (-σ) 0 * v 0 ^ α = 0 := by
      rw [show v 0 = 0 from pt_zero η r, Real.zero_rpow hαpos.ne', mul_zero]
    have t1 : ∑ i ∈ Finset.Icc 1 r, pp s v (-σ) i * v i ^ α ≤ r * (D / Z * (2 * (η ^ X * η ^ δ))) := by
      calc ∑ i ∈ Finset.Icc 1 r, pp s v (-σ) i * v i ^ α ≤ ∑ i ∈ Finset.Icc 1 r, D / Z * (2 * (η ^ X * η ^ δ)) := by
            apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_Icc] at hi
            by_cases him : i = ms
            · subst him
              have : pp s v (-σ) (r - n0) = 0 := by
                unfold pp; rw [max_eq_right (by linarith), zero_div]
              rw [this, zero_mul]; positivity
            · have hiS : i ∈ s := by rw [mem_SS]; omega
              have h1 := pp_le_rho h (-σ) hσ' i hiS (by omega)
              rw [show v i = η ^ i from pt_small η r i hi.1 hi.2]
              have hrho := (rho_small η hη0 r K h.r2 h.small i hi.1 hi.2).2
              have h3 : 0 ≤ (η ^ i) ^ α := Real.rpow_nonneg (pow_nonneg hη0.le _) _
              have hpa := pow_alpha η hη0 (ex r i) i α
              have hg := rp_le _ (gap_small i hi.1 hi.2 him)
              calc pp s v (-σ) i * (η ^ i) ^ α ≤ (D / Z * rho η r K i) * (η ^ i) ^ α :=
                    mul_le_mul_of_nonneg_right h1 h3
                _ ≤ (D / Z * (2 * η ^ (ex r i))) * (η ^ i) ^ α := by gcongr
                _ = D / Z * (2 * (η ^ (ex r i) * (η ^ i) ^ α)) := by ring
                _ ≤ D / Z * (2 * (η ^ X * η ^ δ)) := by rw [hpa]; gcongr
        _ = r * (D / Z * (2 * (η ^ X * η ^ δ))) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
    have t2 : ∑ i ∈ Finset.Ioc r (r + K), pp s v (-σ) i * v i ^ α ≤ D / Z * (2 ^ (r + 2) * (η ^ X * η ^ δ)) := by
      calc ∑ i ∈ Finset.Ioc r (r + K), pp s v (-σ) i * v i ^ α
          ≤ ∑ i ∈ Finset.Ioc r (r + K), D / Z * (rho η r K i * v i ^ α) := by
            apply Finset.sum_le_sum; intro i hi; rw [Finset.mem_Ioc] at hi
            have hiS : i ∈ s := by rw [mem_SS]; omega
            have h1 := pp_le_rho h (-σ) hσ' i hiS (by omega)
            have h2 : 0 ≤ v i ^ α := Real.rpow_nonneg (pt_nonneg h i hiS) _
            calc pp s v (-σ) i * v i ^ α ≤ (D / Z * rho η r K i) * v i ^ α :=
                  mul_le_mul_of_nonneg_right h1 h2
              _ = _ := by ring
        _ = D / Z * ∑ i ∈ Finset.Ioc r (r + K), rho η r K i * v i ^ α := by rw [Finset.mul_sum]
        _ ≤ D / Z * (2 ^ (r + 2) * η ^ (Er r)) := by
            gcongr
            apply large_sum h α hαpos.le
            have : (n0 : ℝ) + 1 ≤ (r : ℝ) - 1 := by rw [hr]; push_cast; linarith
            linarith
        _ ≤ D / Z * (2 ^ (r + 2) * (η ^ X * η ^ δ)) := by
            gcongr
            rw [← Real.rpow_natCast]
            exact rp_le _ gap_large
    rw [t0]
    nlinarith
  have hXpos : 0 < η ^ X := Real.rpow_pos_of_pos hη0 _
  have hδpos : 0 < η ^ δ := Real.rpow_pos_of_pos hη0 _
  calc R * Mom η r K (-σ) α ≤ R * (D / Z * (η ^ X * η ^ δ) * (2 * r + 2 ^ (r + 2))) := by
        gcongr
    _ = D / Z * η ^ X * (R * (2 * r + 2 ^ (r + 2)) * η ^ δ) := by ring
    _ ≤ D / Z * η ^ X * 1 := by gcongr
    _ = D / Z * η ^ X := mul_one _
    _ ≤ Mom η r K σ α := hM1
end CMMAux
end
end CMMpartE
section CMMpartF
open Finset MeasureTheory
open WangRenyiEntropy.Noninteger
open CMMAux
noncomputable section
theorem solution (α R : ℝ) (hα : NonintegerOrder α) (hR : 1 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, 2 ≤ K →
      ∃ ν₀ ν₁ : BoundedLaw ((K : ℝ) ^ 2),
        MomentMatching K ν₀ ν₁ ∧
        c ≤ moment ν₀ 1 ∧ moment ν₀ 1 ≤ 2 ∧
        (∀ ν ∈ ({ν₀, ν₁} : Set (BoundedLaw ((K : ℝ) ^ 2))),
          ∀ q ∈ ({(2 : ℝ), α, 2 * α} : Set ℝ),
            c ≤ moment ν q ∧ moment ν q ≤ 2) ∧
        moment ν₁ α ≥ R * moment ν₀ α := by
  obtain ⟨hαpos, hαint⟩ := hα
  set n0 := ⌊α⌋₊ with hn0
  have hα0 : (n0 : ℝ) < α := lt_of_le_of_ne (Nat.floor_le hαpos.le) (fun h => hαint n0 h.symm)
  have hα1 : α < n0 + 1 := Nat.lt_floor_add_one α
  set r := 2 * n0 + 4 with hr
  have hrR : (r : ℝ) = 2 * n0 + 4 := by rw [hr]; push_cast; ring
  set δ := min (α - n0) ((n0 : ℝ) + 1 - α) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  set B : ℝ := 2 * r + 2 ^ (r + 2) with hB
  have hBpos : 0 < B := by positivity
  have hRB : 0 < R * B := by positivity
  set η := min (1 / (2 * (r : ℝ) + 4)) ((R * B) ^ (-1 / δ)) with hη
  have hηpos : 0 < η := lt_min (by positivity) (Real.rpow_pos_of_pos hRB _)
  have hηsmall : η ≤ 1 / (2 * (r : ℝ) + 4) := min_le_left _ _
  have hηδ : R * B * η ^ δ ≤ 1 := by
    have h1 : η ^ δ ≤ ((R * B) ^ (-1 / δ)) ^ δ :=
      Real.rpow_le_rpow hηpos.le (min_le_right _ _) hδ0.le
    rw [← Real.rpow_mul hRB.le, show -1 / δ * δ = -1 by field_simp, Real.rpow_neg_one] at h1
    calc R * B * η ^ δ ≤ R * B * (R * B)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hRB.ne'
  set Q : ℝ := 2 * max α 1 with hQ
  set c : ℝ := η ^ ((1 : ℝ) + r * Q) / (2 * r + 2) with hc
  refine ⟨c, by positivity, ?_⟩
  intro K hK
  have h : Hyp η r K := ⟨hηpos, hηsmall, by omega, by omega⟩
  set s := SS r K
  set v := pt η r
  have hlw : lw s v (r - n0) ≠ 0 := lw_ne_zero _ _ h.inj _ (by rw [mem_SS]; omega)
  set σ : ℝ := if 0 < lw s v (r - n0) then 1 else -1 with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσdef]; split_ifs <;> simp
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσm : 0 < σ * lw s v (r - n0) := by
    rw [hσdef]; split_ifs with h1
    · linarith
    · have : lw s v (r - n0) < 0 := lt_of_le_of_ne (not_lt.1 h1) hlw
      linarith
  let ν : ℝ → BoundedLaw ((K : ℝ) ^ 2) := fun τ =>
    if hτ : τ = 1 ∨ τ = -1 then
      mkLaw _ s v (pp s v τ) (fun i _ => pp_nonneg _ _ h.inj h.card τ i)
        (pp_sum _ _ h.inj h.card τ hτ) (fun i hi => pt_mem h i hi)
    else mkLaw _ s v (pp s v 1) (fun i _ => pp_nonneg _ _ h.inj h.card 1 i)
        (pp_sum _ _ h.inj h.card 1 (Or.inl rfl)) (fun i hi => pt_mem h i hi)
  have hmom : ∀ τ, (τ = 1 ∨ τ = -1) → ∀ q, moment (ν τ) q = Mom η r K τ q := by
    intro τ hτ q
    simp only [ν, dif_pos hτ]
    rw [moment_mkLaw]
  have hup : ∀ τ, (τ = 1 ∨ τ = -1) → ∀ q, 0 < q → q ≤ Q → c ≤ moment (ν τ) q ∧ moment (ν τ) q ≤ 2 := by
    intro τ hτ q hq0 hqQ
    rw [hmom τ hτ q]
    constructor
    · refine le_trans ?_ (mom_lower h τ hτ q hq0.le)
      · rw [hc, ← Real.rpow_natCast η r, ← Real.rpow_mul hηpos.le, Real.rpow_add hηpos, Real.rpow_one,
          mul_div_right_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_ge hηpos h.lt1.le
        apply mul_le_mul_of_nonneg_left hqQ (by positivity)
    · apply mom_upper h τ hτ q hq0
      have : Q ≤ 2 * n0 + 2 := by
        have h0 : (0:ℝ) ≤ n0 := by positivity
        have : max α 1 ≤ n0 + 1 := max_le hα1.le (by linarith)
        rw [hQ]; linarith
      rw [hrR]; linarith
  have hQ1 : 1 ≤ Q := by rw [hQ]; have := le_max_right α 1; linarith
  have hQ2 : 2 ≤ Q := by rw [hQ]; have := le_max_right α 1; linarith
  have hQa : α ≤ Q := by rw [hQ]; have := le_max_left α 1; linarith
  have hQ2a : 2 * α ≤ Q := by rw [hQ]; have := le_max_left α 1; linarith
  refine ⟨ν (-σ), ν σ, ?_, (hup (-σ) hσ' 1 one_pos hQ1).1, (hup (-σ) hσ' 1 one_pos hQ1).2, ?_, ?_⟩
  · 
    intro j hj1 hjK
    rw [hmom (-σ) hσ' j, hmom σ hσ j]
    unfold Mom
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have : ∀ i ∈ s, pp s v (-σ) i * v i ^ (j : ℝ) - pp s v σ i * v i ^ (j : ℝ) =
        (-σ / Zs s v) * (lw s v i * v i ^ j) := by
      intro i _
      have hd := pp_diff s v (-σ) i
      rw [neg_neg] at hd
      rw [Real.rpow_natCast, ← sub_mul, hd]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, lw_sum_pow _ _ h.inj j (by rw [SS_card]; omega),
      mul_zero]
  · intro μ hμ q hq
    rcases hμ with rfl | hμ
    · rcases hq with hq | hq | hq
      · rw [hq]; exact hup (-σ) hσ' 2 two_pos hQ2
      · rw [hq]; exact hup (-σ) hσ' α hαpos hQa
      · rw [Set.mem_singleton_iff] at hq; rw [hq]; exact hup (-σ) hσ' (2 * α) (by positivity) hQ2a
    · rw [Set.mem_singleton_iff] at hμ; subst hμ
      rcases hq with hq | hq | hq
      · rw [hq]; exact hup σ hσ 2 two_pos hQ2
      · rw [hq]; exact hup σ hσ α hαpos hQa
      · rw [Set.mem_singleton_iff] at hq; rw [hq]; exact hup σ hσ (2 * α) (by positivity) hQ2a
  · rw [ge_iff_le, hmom σ hσ α, hmom (-σ) hσ' α]
    exact alpha_ratio h α R δ n0 hα0 hα1 hr hδ0 (min_le_left _ _) (min_le_right _ _) hR hηδ σ hσ hσm
end
end CMMpartF
