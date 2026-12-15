-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P65.permCode_logicalX
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:32:23.536368+00:00
-- url     : https://prove2.me/submissions/416cb54c-b57e-4bb3-ad1d-011be5c01521

import Definitions.hex_df.hex_9b.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P65

open MeasureTheory Filter

open QAlgorithms.Papers.Independent.Frontier18.P14 (displacementEntry)

open QAlgorithms.Papers.Independent.Dependency50.P40 (outputFirstChoi)

open scoped ComplexConjugate Matrix Topology

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

lemma pc_exc_le {d M : ℕ} (hd : 2 ≤ d) (x : Fin M → Fin d) :
    totalQuditExcitation x ≤ (d - 1) * M := by
  unfold totalQuditExcitation
  calc ∑ i, (x i).val ≤ ∑ _i : Fin M, (d - 1) :=
        Finset.sum_le_sum (fun i _ => by have := (x i).isLt; omega)
    _ = (d - 1) * M := by simp [mul_comm]

lemma pc_count_pos {d M : ℕ} (x : Fin M → Fin d) :
    0 < extendedCount d M (totalQuditExcitation x) := by
  unfold extendedCount
  apply Finset.card_pos.mpr
  exact ⟨x, by simp⟩

lemma pc_sqrt_pow (d M : ℕ) : Real.sqrt ((d : ℝ) ^ M) = Real.sqrt d ^ M := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  rw [← mul_pow, Real.mul_self_sqrt (by positivity)]

lemma pc_factor_sum (d : ℕ) (mu : ℕ) {M : ℕ} (x : Fin M → Fin d) :
    ∏ i, quditFourierFactor d mu (x i).val = quditFourierFactor d mu (totalQuditExcitation x) := by
  unfold quditFourierFactor totalQuditExcitation
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]

lemma pc_perm_eq {d M : ℕ} (hd : 2 ≤ d) (mu : Fin d) (x : Fin M → Fin d) :
    permCode d M mu x = quditFourierFactor d mu.val (totalQuditExcitation x) /
      ((Real.sqrt d : ℝ) : ℂ) ^ M := by
  unfold permCode
  have hle := pc_exc_le hd x
  rw [Finset.sum_eq_single (⟨totalQuditExcitation x, by omega⟩ : Fin ((d - 1) * M + 1))]
  · unfold extendedCoefficients extendedVector
    simp only [if_true]
    have hc : (0:ℝ) < Real.sqrt (extendedCount d M (totalQuditExcitation x)) :=
      Real.sqrt_pos.mpr (by exact_mod_cast pc_count_pos x)
    have hd0 : (0:ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    rw [pc_sqrt_pow]
    push_cast
    have hc' : ((Real.sqrt (extendedCount d M (totalQuditExcitation x)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hc.ne'
    have hd' : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    field_simp
  · intro m _ hm
    unfold extendedVector
    rw [if_neg, mul_zero]
    intro h
    apply hm
    ext
    exact h.symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pc_main1 {d M : ℕ} (hd : 2 ≤ d) (mu : Fin d) : permCode d M mu = fourierProduct d M mu := by
  funext x
  rw [pc_perm_eq hd]
  unfold fourierProduct
  rw [Finset.prod_div_distrib, pc_factor_sum]
  simp


lemma pc_qf_next {d : ℕ} (hd0 : 0 < d) (mu j : ℕ) :
    quditFourierFactor d mu ((j + 1) % d) = quditFourierFactor d mu 1 * quditFourierFactor d mu j := by
  unfold quditFourierFactor
  rw [← Complex.exp_add]
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hdiv : ((j + 1 : ℕ) : ℂ) = (((j + 1) % d : ℕ) : ℂ) + (d : ℂ) * (((j + 1) / d : ℕ) : ℂ) := by
    have := Nat.mod_add_div (j + 1) d
    exact_mod_cast this.symm
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(mu : ℤ) * (((j + 1) / d : ℕ) : ℤ), ?_⟩
  have h2 : ((((j + 1) % d : ℕ) : ℂ)) = (j : ℂ) + 1 - (d : ℂ) * (((j + 1) / d : ℕ) : ℂ) := by
    have h3 : ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 := by push_cast; ring
    rw [← h3, hdiv]; ring
  simp only [Complex.ofReal_natCast, Complex.ofReal_one, Int.cast_neg, Int.cast_mul,
    Int.cast_natCast, Nat.cast_one]
  rw [h2]
  field_simp
  ring

lemma pc_shift {d M : ℕ} (hd0 : 0 < d) (hM : 0 < M) (mu : Fin d) :
    (collectiveShift d M hd0).mulVec (fourierProduct d M mu) =
      quditFourierFactor d mu.val 1 • fourierProduct d M mu := by
  funext x
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hupd : ∀ k : Fin M, fourierProduct d M mu (Function.update x k (nextLabel hd0 (x k))) =
      quditFourierFactor d mu.val 1 * fourierProduct d M mu x := by
    intro k
    unfold fourierProduct
    rw [Fintype.prod_eq_mul_prod_compl k, Fintype.prod_eq_mul_prod_compl k (fun i => _ / _)]
    rw [Function.update_self]
    have hc : ∏ i ∈ ({k}ᶜ : Finset (Fin M)),
        quditFourierFactor d mu.val (Function.update x k (nextLabel hd0 (x k)) i).val / ((Real.sqrt d : ℝ) : ℂ) =
        ∏ i ∈ ({k}ᶜ : Finset (Fin M)), quditFourierFactor d mu.val (x i).val / ((Real.sqrt d : ℝ) : ℂ) := by
      apply Finset.prod_congr rfl
      intro i hi
      have : i ≠ k := by simpa using hi
      rw [Function.update_of_ne this]
    rw [hc]
    show quditFourierFactor d mu.val (((x k).val + 1) % d) / _ * _ = _
    rw [pc_qf_next hd0]
    ring
  simp only [Matrix.mulVec, dotProduct, collectiveShift, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq', Finset.mem_univ, if_true, hupd]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

def pcV (d M : ℕ) : Matrix (Fin M → Fin d) (Fin ((d - 1) * M + 1)) ℂ :=
  fun x m => extendedVector d M m.val x

lemma pc_V_mulVec {d M : ℕ} (mu : Fin d) :
    (Matrix.mulVec (pcV d M)
      (extendedCoefficients d M mu)) = permCode d M mu := by
  funext x
  simp only [Matrix.mulVec, dotProduct, permCode, pcV]
  exact Finset.sum_congr rfl (fun m _ => mul_comm _ _)

lemma pc_VH_mulVec {d M : ℕ} (hd : 2 ≤ d) (mu : Fin d) :
    (Matrix.mulVec (Matrix.conjTranspose (pcV d M))
      (permCode d M mu)) = extendedCoefficients d M mu := by
  funext m
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, pcV]
  have h1 : ∀ x : Fin M → Fin d, star (extendedVector d M m.val x) * permCode d M mu x =
      if totalQuditExcitation x = m.val then
        ((1 / Real.sqrt (extendedCount d M m.val) : ℝ) : ℂ) *
          (quditFourierFactor d mu.val m.val / ((Real.sqrt d : ℝ) : ℂ) ^ M) else 0 := by
    intro x
    unfold extendedVector
    split_ifs with h
    · rw [pc_perm_eq hd, h]
      congr 1
      exact Complex.conj_ofReal _
    · simp
  rw [Finset.sum_congr rfl (fun x _ => h1 x), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold extendedCoefficients
  rw [pc_sqrt_pow]
  have hcard : (Finset.univ.filter (fun x : Fin M → Fin d => totalQuditExcitation x = m.val)).card =
      extendedCount d M m.val := rfl
  rw [hcard]
  have hd0 : (0:ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hd' : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hN : ((extendedCount d M m.val : ℕ) : ℂ) =
      ((Real.sqrt (extendedCount d M m.val) : ℝ) : ℂ) * ((Real.sqrt (extendedCount d M m.val) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  by_cases h0 : Real.sqrt (extendedCount d M m.val) = 0
  · rw [hN, h0]; simp
  · have h0' : ((Real.sqrt (extendedCount d M m.val) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
    rw [hN]
    push_cast
    field_simp

lemma pc_comp {d M : ℕ} (hd : 2 ≤ d) (hd0 : 0 < d) (hM : 0 < M) (mu : Fin d) :
    (compressedShift d M hd0).mulVec (extendedCoefficients d M mu) =
      quditFourierFactor d mu.val 1 • extendedCoefficients d M mu := by
  have hcs : compressedShift d M hd0 = (pcV d M)ᴴ * collectiveShift d M hd0 * pcV d M := rfl
  rw [hcs]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pc_V_mulVec, pc_main1 hd, pc_shift hd0 hM,
    Matrix.mulVec_smul, ← pc_main1 hd, pc_VH_mulVec hd]

theorem solution (d M S : ℕ) (hd : 2 ≤ d) (hM : 0 < M) :
    (∀ mu : Fin d, (_root_.QAlgorithms.Papers.Independent.Intakenext100.P65.collectiveShift d M (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd)).mulVec (_root_.QAlgorithms.Papers.Independent.Intakenext100.P65.permCode d M mu) =
      _root_.QAlgorithms.Papers.Independent.Intakenext100.P65.quditFourierFactor d mu.val 1 • _root_.QAlgorithms.Papers.Independent.Intakenext100.P65.permCode d M mu) ∧
    (∀ mu : Fin d, (_root_.QAlgorithms.Papers.Independent.Intakenext100.P65.compressedShift d M (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd)).mulVec (_root_.QAlgorithms.Papers.Independent.Intakenext100.P65.extendedCoefficients d M mu) =
      _root_.QAlgorithms.Papers.Independent.Intakenext100.P65.quditFourierFactor d mu.val 1 • _root_.QAlgorithms.Papers.Independent.Intakenext100.P65.extendedCoefficients d M mu) ∧
    (∀ mu : Fin d,
      _root_.QAlgorithms.Papers.Independent.Intakenext100.P65.embedOne ((d - 1) * M) S ((_root_.QAlgorithms.Papers.Independent.Intakenext100.P65.compressedShift d M (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd)).mulVec (_root_.QAlgorithms.Papers.Independent.Intakenext100.P65.extendedCoefficients d M mu)) =
        _root_.QAlgorithms.Papers.Independent.Intakenext100.P65.quditFourierFactor d mu.val 1 • _root_.QAlgorithms.Papers.Independent.Intakenext100.P65.embedOne ((d - 1) * M) S (_root_.QAlgorithms.Papers.Independent.Intakenext100.P65.extendedCoefficients d M mu) ∧
      _root_.QAlgorithms.Papers.Independent.Intakenext100.P65.embedTwo ((d - 1) * M) S ((_root_.QAlgorithms.Papers.Independent.Intakenext100.P65.compressedShift d M (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd)).mulVec (_root_.QAlgorithms.Papers.Independent.Intakenext100.P65.extendedCoefficients d M mu)) =
        _root_.QAlgorithms.Papers.Independent.Intakenext100.P65.quditFourierFactor d mu.val 1 • _root_.QAlgorithms.Papers.Independent.Intakenext100.P65.embedTwo ((d - 1) * M) S (_root_.QAlgorithms.Papers.Independent.Intakenext100.P65.extendedCoefficients d M mu)) := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hd
  refine ⟨fun mu => ?_, fun mu => pc_comp hd hd0 hM mu, fun mu => ⟨?_, ?_⟩⟩
  · rw [pc_main1 hd]; exact pc_shift hd0 hM mu
  · rw [pc_comp hd hd0 hM mu]
    funext n
    simp only [embedOne, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero]
  · rw [pc_comp hd hd0 hM mu]
    funext n
    simp only [embedTwo, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero]
