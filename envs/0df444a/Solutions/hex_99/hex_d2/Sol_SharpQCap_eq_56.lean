-- Prove2me | solution 1 for SharpQCap.eq_56
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:15:49.27964+00:00
-- url     : https://prove2.me/submissions/c43102fc-5620-44ac-a6d4-f7695ef14fb7

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples

open SharpQCap WildeQIT
open Matrix

private lemma L0e (n : ℕ) (η : ℝ) (e : Fin 2) (b : Fin (n + 2)) :
    omegaDegraderKraus (n + 2) η 0 e b =
      if e = 0 ∧ b = 0 then 1 else if e = 1 ∧ b = 1 then ((Real.sqrt (η / (1 - η)) : ℝ) : ℂ) else 0 := by
  have h1 : (b.val = 0) ↔ b = 0 := by rw [Fin.ext_iff]; rfl
  have h2 : (b.val = 1) ↔ b = 1 := by
    rw [Fin.ext_iff, Fin.val_one]
  simp only [omegaDegraderKraus, Fin.val_zero, if_true, Matrix.of_apply, h1, h2]

private lemma L1e (n : ℕ) (η : ℝ) (e : Fin 2) (b : Fin (n + 2)) :
    omegaDegraderKraus (n + 2) η 1 e b =
      if e = 0 ∧ b = 1 then ((Real.sqrt (1 - η / (1 - η)) : ℝ) : ℂ) else 0 := by
  have h2 : (b.val = 1) ↔ b = 1 := by
    rw [Fin.ext_iff, Fin.val_one]
  simp only [omegaDegraderKraus, Fin.val_one, Matrix.of_apply, h2, if_true,
    show (1 : ℕ) ≠ 0 by norm_num, if_false]

private lemma Lse (n : ℕ) (η : ℝ) (k : Fin n) (e : Fin 2) (b : Fin (n + 2)) :
    omegaDegraderKraus (n + 2) η k.succ.succ e b = if e = 0 ∧ b = k.succ.succ then 1 else 0 := by
  have hk0 : (k.succ.succ : Fin (n + 2)).val ≠ 0 := by simp
  have hk1 : (k.succ.succ : Fin (n + 2)).val ≠ 1 := by simp
  simp only [omegaDegraderKraus, hk0, hk1, if_false, Matrix.of_apply]

private lemma clause1 (n : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    (∑ k, (omegaDegraderKraus (n + 2) η k)ᴴ * omegaDegraderKraus (n + 2) η k = 1) := by
  have hη1 : 0 < 1 - η := by linarith
  have hγ0 : 0 ≤ η / (1 - η) := div_nonneg h0 hη1.le
  have hγ1 : η / (1 - η) ≤ 1 := by rw [div_le_one hη1]; linarith
  have hs1 : (starRingEnd ℂ) ((Real.sqrt (η / (1 - η)) : ℝ) : ℂ) * ((Real.sqrt (η / (1 - η)) : ℝ) : ℂ)
      = ((η / (1 - η) : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hγ0]
  have hs2 : (starRingEnd ℂ) ((Real.sqrt (1 - η / (1 - η)) : ℝ) : ℂ) *
      ((Real.sqrt (1 - η / (1 - η)) : ℝ) : ℂ) = ((1 - η / (1 - η) : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  ext b b'
  rw [Matrix.sum_apply]
  simp only [Fin.sum_univ_succ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.succ_zero_eq_one]
  simp only [L0e, L1e, Lse, Fin.sum_univ_two]
  have hcases : ∀ b : Fin (n + 2), b = 0 ∨ b = 1 ∨ ∃ k : Fin n, b = k.succ.succ := by
    intro b
    refine Fin.cases (Or.inl rfl) (fun b => Fin.cases (Or.inr (Or.inl Fin.succ_zero_eq_one))
      (fun k => Or.inr (Or.inr ⟨k, rfl⟩)) b) b
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have hs0 : ∀ k : Fin n, (k.succ.succ : Fin (n + 2)) ≠ 0 := fun k => Fin.succ_ne_zero _
  have hs1' : ∀ k : Fin n, (k.succ.succ : Fin (n + 2)) ≠ 1 := by
    intro k h
    rw [← Fin.succ_zero_eq_one, Fin.succ_inj] at h
    exact Fin.succ_ne_zero _ h
  have he : (1 : Fin 2) ≠ 0 := by decide
  rcases hcases b with rfl | rfl | ⟨k, rfl⟩ <;> rcases hcases b' with rfl | rfl | ⟨k', rfl⟩
  all_goals simp [h01, h01.symm, hs0, hs1', (hs0 _).symm, (hs1' _).symm, he, hs1, hs2, Fin.succ_inj,
    Matrix.one_apply]
  all_goals (rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hγ0,
    Real.mul_self_sqrt (by linarith)]; push_cast; ring)

private noncomputable def cf (d : ℕ) (η : ℝ) (i : Fin d) : ℂ :=
  if i.val = 1 then ((Real.sqrt (1 - η) : ℝ) : ℂ) else 1

private lemma star_cf (d : ℕ) (η : ℝ) (i : Fin d) : star (cf d η i) = cf d η i := by
  unfold cf
  split_ifs
  · exact Complex.conj_ofReal _
  · simp

private lemma omega_apply_entry (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ((omega d η h0 h1).apply X) i j = cf d η i * cf d η j * X i j +
      (if i.val = 0 ∧ j.val = 0 then (η : ℂ) * X ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) := by
  have hK0 : omegaKraus d η 0 = Matrix.diagonal (cf d η) := by
    ext a b
    simp only [omegaKraus, Matrix.cons_val_zero, Matrix.of_apply, Matrix.diagonal_apply, cf]
  have hK1 : omegaKraus d η 1 =
      Matrix.single (⟨0, by omega⟩ : Fin d) (⟨1, by omega⟩ : Fin d) ((Real.sqrt η : ℝ) : ℂ) := by
    ext a b
    simp only [omegaKraus, Matrix.cons_val_one, Matrix.of_apply, Matrix.single_apply, Fin.ext_iff]
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 1 <;> simp [ha, hb, eq_comm]
  have happ : (omega d η h0 h1).apply X = omegaKraus d η 0 * X * (omegaKraus d η 0)ᴴ +
      omegaKraus d η 1 * X * (omegaKraus d η 1)ᴴ := by
    show ∑ k : Fin 2, omegaKraus d η k * X * (omegaKraus d η k)ᴴ = _
    rw [Fin.sum_univ_two]
  rw [happ, Matrix.add_apply, hK0, hK1]
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.conjTranspose_single, Matrix.single_mul_mul_single, Matrix.single_apply]
  rw [Pi.star_apply, star_cf]
  congr 1
  · ring
  · simp only [Fin.ext_iff, Fin.val_mk]
    by_cases hij : i.val = 0 ∧ j.val = 0
    · rw [if_pos ⟨hij.1.symm, hij.2.symm⟩, if_pos hij]
      have hs : ((Real.sqrt η : ℝ) : ℂ) * star ((Real.sqrt η : ℝ) : ℂ) = (η : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
      calc _ = (((Real.sqrt η : ℝ) : ℂ) * star ((Real.sqrt η : ℝ) : ℂ)) *
            X ⟨1, by omega⟩ ⟨1, by omega⟩ := by ring
        _ = _ := by rw [hs]
    · rw [if_neg (fun h => hij ⟨h.1.symm, h.2.symm⟩), if_neg hij]


private lemma K0e (n : ℕ) (η : ℝ) (a b : Fin (n + 2)) :
    omegaKraus (n + 2) η 0 a b =
      if a = b then (if a = 1 then ((Real.sqrt (1 - η) : ℝ) : ℂ) else 1) else 0 := by
  have h2 : (a.val = 1) ↔ a = 1 := by rw [Fin.ext_iff, Fin.val_one]
  simp only [omegaKraus, Matrix.cons_val_zero, Matrix.of_apply, h2]

private lemma K1e (n : ℕ) (η : ℝ) (a b : Fin (n + 2)) :
    omegaKraus (n + 2) η 1 a b = if a = 0 ∧ b = 1 then ((Real.sqrt η : ℝ) : ℂ) else 0 := by
  have h1 : (a.val = 0) ↔ a = 0 := by rw [Fin.ext_iff]; rfl
  have h2 : (b.val = 1) ↔ b = 1 := by rw [Fin.ext_iff, Fin.val_one]
  simp only [omegaKraus, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
    Matrix.of_apply, h1, h2]

private lemma Ye (n : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (X : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (b b' : Fin (n + 2)) :
    (omega (n + 2) η h0 h1).apply X b b' =
      (if b = 1 then ((Real.sqrt (1 - η) : ℝ) : ℂ) else 1) *
        (if b' = 1 then ((Real.sqrt (1 - η) : ℝ) : ℂ) else 1) * X b b' +
      (if b = 0 ∧ b' = 0 then (η : ℂ) * X 1 1 else 0) := by
  rw [omega_apply_entry (n + 2) (by omega) η h0 h1]
  have e1 : ∀ c : Fin (n + 2), (c.val = 1) ↔ c = 1 := fun c => by rw [Fin.ext_iff, Fin.val_one]
  have e0 : ∀ c : Fin (n + 2), (c.val = 0) ↔ c = 0 := fun c => by rw [Fin.ext_iff]; rfl
  simp only [cf, e1, e0]
  rfl

private lemma clause2 (n : ℕ) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2)
    (X : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) :
    compl (omega (n + 2) η h0 (by linarith)) X =
      ∑ k, omegaDegraderKraus (n + 2) η k * (omega (n + 2) η h0 (by linarith)).apply X *
        (omegaDegraderKraus (n + 2) η k)ᴴ := by
  have hη1 : 0 < 1 - η := by linarith
  have hγ0 : 0 ≤ η / (1 - η) := div_nonneg h0 hη1.le
  have hγ1 : η / (1 - η) ≤ 1 := by rw [div_le_one hη1]; linarith
  have hcases : ∀ b : Fin (n + 2), b = 0 ∨ b = 1 ∨ ∃ k : Fin n, b = k.succ.succ := by
    intro b
    refine Fin.cases (Or.inl rfl) (fun b => Fin.cases (Or.inr (Or.inl Fin.succ_zero_eq_one))
      (fun k => Or.inr (Or.inr ⟨k, rfl⟩)) b) b
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have hs0 : ∀ k : Fin n, (k.succ.succ : Fin (n + 2)) ≠ 0 := fun k => Fin.succ_ne_zero _
  have hs1' : ∀ k : Fin n, (k.succ.succ : Fin (n + 2)) ≠ 1 := by
    intro k h
    rw [← Fin.succ_zero_eq_one, Fin.succ_inj] at h
    exact Fin.succ_ne_zero _ h
  have he : (1 : Fin 2) ≠ 0 := by decide
  have hη1c : (1 : ℂ) - (η : ℂ) ≠ 0 := by
    intro h
    have : ((1 - η : ℝ) : ℂ) = 0 := by push_cast; exact h
    have := Complex.ofReal_eq_zero.mp this
    linarith
  have hss : ((Real.sqrt (1 - η) : ℝ) : ℂ) * ((Real.sqrt (1 - η) : ℝ) : ℂ) = 1 - (η : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have htt : ((Real.sqrt (1 - η / (1 - η)) : ℝ) : ℂ) * ((Real.sqrt (1 - η / (1 - η)) : ℝ) : ℂ) =
      1 - (η : ℂ) / (1 - (η : ℂ)) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have hgg : ((Real.sqrt (η / (1 - η)) : ℝ) : ℂ) * ((Real.sqrt (η / (1 - η)) : ℝ) : ℂ) =
      (η : ℂ) / (1 - (η : ℂ)) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ0]; push_cast; ring
  have hee : ((Real.sqrt η : ℝ) : ℂ) * ((Real.sqrt η : ℝ) : ℂ) = (η : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  have hγη' : η / (1 - η) * (1 - η) = η := by field_simp
  have hγη : (η : ℂ) / (1 - (η : ℂ)) * (1 - (η : ℂ)) = (η : ℂ) := by field_simp
  have hgs : ((Real.sqrt (η / (1 - η)) : ℝ) : ℂ) * ((Real.sqrt (1 - η) : ℝ) : ℂ) =
      ((Real.sqrt η : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul hγ0, hγη']
  set Y := (omega (n + 2) η h0 (by linarith)).apply X with hY
  have key : ∀ i j : Fin 2, (omegaKraus (n + 2) η i * X * (omegaKraus (n + 2) η j)ᴴ).trace =
      (∑ k, omegaDegraderKraus (n + 2) η k * Y * (omegaDegraderKraus (n + 2) η k)ᴴ) i j := by
    intro i j
    rw [Matrix.sum_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.trace, Matrix.diag, Fin.sum_univ_succ, Fin.succ_zero_eq_one, K0e, K1e, L0e, L1e,
        Lse, hY, Ye] <;>
      simp [h01, h01.symm, hs0, hs1', (hs0 _).symm, (hs1' _).symm, he, Fin.succ_inj]
    · linear_combination (X 1 1) * (1 - ((Real.sqrt (1 - η / (1 - η)) : ℝ) : ℂ) *
          ((Real.sqrt (1 - η / (1 - η)) : ℝ) : ℂ)) * hss - (X 1 1) * (1 - (η : ℂ)) * htt +
        (X 1 1) * hγη
    · linear_combination (-(X 0 1)) * hgs
    · linear_combination (-(X 1 0)) * hgs
    · linear_combination (X 1 1) * hee - (X 1 1) * (((Real.sqrt (1 - η) : ℝ) : ℂ) *
          ((Real.sqrt (1 - η) : ℝ) : ℂ)) * hgg - (X 1 1) * ((η : ℂ) / (1 - (η : ℂ))) * hss -
        (X 1 1) * hγη
  ext i j
  exact key i j

theorem solution (d : ℕ) (hd : 3 ≤ d) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    (∑ k, (omegaDegraderKraus d η k)ᴴ * omegaDegraderKraus d η k = 1) ∧
    (∀ X : Matrix (Fin d) (Fin d) ℂ, compl (omega d η h0 (by linarith)) X =
      ∑ k, omegaDegraderKraus d η k * (omega d η h0 (by linarith)).apply X *
        (omegaDegraderKraus d η k)ᴴ) ∧
    IsDegradable (omega d η h0 (by linarith)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  refine ⟨clause1 n η h0 h1, fun X => clause2 n η h0 h1 X, ?_⟩
  refine ⟨⟨Fin (n + 2), omegaDegraderKraus (n + 2) η, clause1 n η h0 h1⟩, fun X => ?_⟩
  rw [clause2 n η h0 h1 X]
  rfl
