-- Prove2me | solution 1 for DuanEP.Pure.qnd_outcome_law
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:22:09.049231+00:00
-- url     : https://prove2.me/submissions/fccc0911-93f1-4234-9c9e-f11522f22c5d

import Mathlib
import Definitions.hex_60.hex_00.Def_DuanEP_Pure_jointCoeff
import Definitions.hex_a8.hex_82.Def_DuanEP_Pure_postState
import Definitions.hex_a8.hex_16.Def_DuanEP_Pure_outcomeState

namespace DuanEP.Pure

lemma card_adt (m j : ℕ) : (Finset.Nat.antidiagonalTuple m j).card = (j + m - 1).choose j := by
  classical
  have h := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin m))) j
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [Nat.add_comm j m, ← h]
  symm
  apply Finset.card_bij (fun (f : Fin m →₀ ℕ) _ => (⇑f : Fin m → ℕ))
  · intro f hf
    rw [Finset.mem_finsuppAntidiag] at hf
    rw [Finset.Nat.mem_antidiagonalTuple]
    simpa [Finsupp.sum_fintype] using hf.1
  · intro f _ g _ h
    exact DFunLike.coe_injective h
  · intro b hb
    rw [Finset.Nat.mem_antidiagonalTuple] at hb
    refine ⟨Finsupp.equivFunOnFinite.symm b, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    simpa [Finsupp.sum_fintype] using hb

lemma fCount_pos (m j : ℕ) (hm : 1 ≤ m) : 0 < fCount m j := by
  unfold fCount; exact Nat.choose_pos (by omega)

lemma tanh_sq_lt (r : ℝ) : Real.tanh r ^ 2 < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_lt_one (by positivity)]
  nlinarith [Real.cosh_sq r]

/-- value of the jointCoeff on the diagonal -/
lemma jointCoeff_diag (m : ℕ) (r : ℝ) (a : Fin m → ℕ) :
    jointCoeff m r (a, a) =
      (((Real.sqrt (1 - Real.tanh r ^ 2)) ^ m * Real.tanh r ^ (∑ i, a i) : ℝ) : ℂ) := by
  simp only [jointCoeff, pairCoeff, if_true]
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

lemma jointCoeff_offdiag (m : ℕ) (r : ℝ) (a b : Fin m → ℕ) (hab : a ≠ b) :
    jointCoeff m r (a, b) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [pairCoeff, hi]

lemma nnnorm_sq_ennreal (z : ℂ) : (‖z‖₊ : ENNReal) ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; rfl

lemma bornProb_eq (m : ℕ) (r : ℝ) (j : ℕ) :
    bornProb (jointCoeff m r) j =
      ENNReal.ofReal ((1 - Real.tanh r ^ 2) ^ m * Real.tanh r ^ (2 * j) * fCount m j) := by
  classical
  unfold bornProb
  set S := (Finset.Nat.antidiagonalTuple m j).image (fun a => (a, a)) with hS
  have hz : ∀ p ∉ S, (‖numberProj j (jointCoeff m r) p‖₊ : ENNReal) ^ 2 = 0 := by
    rintro ⟨a, b⟩ hp
    have : numberProj j (jointCoeff m r) (a, b) = 0 := by
      unfold numberProj
      by_cases hab : a = b
      · subst hab
        by_cases h : totalNumber a = j
        · exact absurd (Finset.mem_image.2 ⟨a, Finset.Nat.mem_antidiagonalTuple.2 h, rfl⟩) hp
        · simp [h]
      · simp [jointCoeff_offdiag m r a b hab]
    simp [this]
  rw [tsum_eq_sum hz, hS, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]
  have : ∀ a ∈ Finset.Nat.antidiagonalTuple m j,
      (‖numberProj j (jointCoeff m r) (a, a)‖₊ : ENNReal) ^ 2 =
        ENNReal.ofReal ((1 - Real.tanh r ^ 2) ^ m * Real.tanh r ^ (2 * j)) := by
    intro a ha
    have ha' : totalNumber a = j := Finset.Nat.mem_antidiagonalTuple.1 ha
    have : numberProj j (jointCoeff m r) (a, a) =
        (((Real.sqrt (1 - Real.tanh r ^ 2)) ^ m * Real.tanh r ^ j : ℝ) : ℂ) := by
      unfold numberProj
      rw [if_pos ha', jointCoeff_diag]
      rw [← ha']; rfl
    have hx : 0 ≤ 1 - Real.tanh r ^ 2 := by linarith [tanh_sq_lt r]
    have h1 : (Real.sqrt (1 - Real.tanh r ^ 2) ^ m) ^ 2 = (1 - Real.tanh r ^ 2) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]
    rw [this, nnnorm_sq_ennreal, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, h1,
      ← pow_mul, mul_comm j 2]
  have hc : 0 ≤ (1 - Real.tanh r ^ 2) ^ m * Real.tanh r ^ (2 * j) :=
    mul_nonneg (pow_nonneg (by linarith [tanh_sq_lt r]) _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_adt, nsmul_eq_mul, mul_comm,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc]
  rfl

/-- post state -/
lemma postState_eq (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (j : ℕ)
    (hb : bornProb (jointCoeff m r) j ≠ 0) :
    postState (jointCoeff m r) j =
      fun p => (if r < 0 then (-1 : ℂ) ^ j else 1) * outcomeState m j p := by
  classical
  have hx : 0 < 1 - Real.tanh r ^ 2 := by linarith [tanh_sq_lt r]
  have hbr := bornProb_eq m r j
  rw [hbr] at hb
  have hpos : 0 < (1 - Real.tanh r ^ 2) ^ m * Real.tanh r ^ (2 * j) * fCount m j := by
    by_contra h
    exact hb (by rw [ENNReal.ofReal_eq_zero]; linarith)
  have hl : Real.tanh r ^ (2 * j) = (Real.tanh r ^ j) ^ 2 := by rw [pow_mul']
  have hf := fCount_pos m j hm
  have hfR : (0:ℝ) < fCount m j := by exact_mod_cast hf
  have hT : Real.tanh r ^ j ≠ 0 := by
    intro h; rw [hl, h] at hpos; simp at hpos
  funext ⟨a, b⟩
  unfold postState
  rw [hbr, ENNReal.toReal_ofReal hpos.le]
  have hsq : Real.sqrt ((1 - Real.tanh r ^ 2) ^ m * Real.tanh r ^ (2 * j) * fCount m j) =
      Real.sqrt (1 - Real.tanh r ^ 2) ^ m * |Real.tanh r ^ j| * Real.sqrt (fCount m j) := by
    have hA : 0 ≤ (1 - Real.tanh r ^ 2) ^ m := pow_nonneg hx.le _
    have hB : 0 ≤ Real.tanh r ^ (2 * j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    rw [Real.sqrt_mul (mul_nonneg hA hB), Real.sqrt_mul hA, hl, Real.sqrt_sq_eq_abs]
    congr 2
    rw [Real.sqrt_eq_iff_mul_self_eq hA (by positivity), ← mul_pow, Real.mul_self_sqrt hx.le]
  rw [hsq]
  by_cases hab : a = b
  · subst hab
    by_cases h : totalNumber a = j
    · have hnp : numberProj j (jointCoeff m r) (a, a) =
          (((Real.sqrt (1 - Real.tanh r ^ 2)) ^ m * Real.tanh r ^ j : ℝ) : ℂ) := by
        unfold numberProj
        rw [if_pos h, jointCoeff_diag]
        rw [← h]; rfl
      rw [hnp]
      simp only [outcomeState, true_and, if_true, h]
      have hS : 0 < Real.sqrt (1 - Real.tanh r ^ 2) ^ m := by positivity
      have hs : 0 < Real.sqrt (fCount m j) := Real.sqrt_pos.2 hfR
      have hsign : ((Real.tanh r ^ j : ℝ) : ℂ) / ((|Real.tanh r ^ j| : ℝ) : ℂ) =
          (if r < 0 then (-1 : ℂ) ^ j else 1) := by
        split_ifs with hr
        · have ht : Real.tanh r < 0 := by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.2 hr) (Real.cosh_pos r)
          have h2 : |Real.tanh r ^ j| = (-Real.tanh r) ^ j := by
            rw [abs_pow, abs_of_neg ht]
          have h3 : |Real.tanh r ^ j| = (-1) ^ j * Real.tanh r ^ j := by
            rw [h2, neg_pow]
          have h4 : ((|Real.tanh r ^ j| : ℝ) : ℂ) = (-1) ^ j * ((Real.tanh r ^ j : ℝ) : ℂ) := by
            rw [h3]; push_cast; rfl
          have hu : ((Real.tanh r ^ j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT
          rw [h4]
          generalize ((Real.tanh r ^ j : ℝ) : ℂ) = u at hu ⊢
          rcases neg_one_pow_eq_or ℂ j with h | h <;> rw [h] <;> field_simp
        · have : 0 ≤ Real.tanh r := by
            rw [Real.tanh_eq_sinh_div_cosh]
            exact div_nonneg (Real.sinh_nonneg_iff.2 (not_lt.1 hr)) (Real.cosh_pos r).le
          rw [abs_of_nonneg (pow_nonneg this j)]
          exact div_self (by exact_mod_cast hT)
      have hT' : ((Real.tanh r ^ j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT
      have hA' : ((|Real.tanh r ^ j| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.2 hT).ne'
      have hS' : ((Real.sqrt (1 - Real.tanh r ^ 2) ^ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
      have hs' : ((Real.sqrt (fCount m j) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      rw [← hsign]
      simp only [Complex.ofReal_mul, Complex.ofReal_inv]
      field_simp
    · have hnp : numberProj j (jointCoeff m r) (a, a) = 0 := by simp [numberProj, h]
      simp [hnp, outcomeState, h]
  · have hnp : numberProj j (jointCoeff m r) (a, b) = 0 := by
      simp [numberProj, jointCoeff_offdiag m r a b hab]
    simp [hnp, outcomeState, hab]

end DuanEP.Pure

open DuanEP.Pure

theorem solution (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (j : ℕ) :
    bornProb (jointCoeff m r) j =
        ENNReal.ofReal ((1 - Real.tanh r ^ 2) ^ m * Real.tanh r ^ (2 * j) * fCount m j) ∧
      (bornProb (jointCoeff m r) j ≠ 0 →
        postState (jointCoeff m r) j =
          fun p => (if r < 0 then (-1 : ℂ) ^ j else 1) * outcomeState m j p) :=
  ⟨bornProb_eq m r j, postState_eq m hm r j⟩
