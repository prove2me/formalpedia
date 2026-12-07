-- Prove2me | solution 1 for WalledBrauer.SuperSchurWeyl.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:14:25.053091+00:00
-- url     : https://prove2.me/submissions/7277d493-b781-4488-a7a2-8199b379bdf4

import Mathlib
import Definitions.hex_7f.hex_95.Def_WalledBrauer_SuperSchurWeyl_Weights

open WalledBrauer.SuperSchurWeyl

private lemma wb71_omega_apply (m n : ℕ) (κ : Fin 2 → Bool) (y x : Idx m n 2) :
    Omega m n κ 0 1 y x = ∑ c : Fin (m + n), ∑ d : Fin (m + n),
      sgn (par m d) * (unitOn m n (κ 0) c d (y 0) (x 0) *
        (sgn ((par m d + par m c) * par m (x 0)) * unitOn m n (κ 1) d c (y 1) (x 1))) := by
  unfold Omega
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1
  rw [Finset.sum_eq_single (![x 0, y 1] : Idx m n 2)]
  · simp [slotOp, Fin.forall_fin_two, sgn, Finset.filter_eq']
  · intro z _ hz
    simp only [slotOp]
    by_cases hz0 : z 0 = x 0
    · have hz1 : z 1 ≠ y 1 := by
        intro h; apply hz; funext k; fin_cases k <;> simp [hz0, h]
      rw [if_neg]; · simp
      intro h; exact hz1 (h 1 (by decide)).symm
    · rw [if_neg (show ¬ (∀ d, d ≠ (1 : Fin 2) → z d = x d) from
        fun h => hz0 (h 0 (by decide)))]
      simp
  · simp

private lemma wb71_par (m n : ℕ) (c : Fin (m + n)) : par m c = 0 ∨ par m c = 1 := by
  unfold par; split_ifs <;> simp

private lemma wb71_vv (m n : ℕ) (i j : Fin (m + n)) :
    (Omega m n ![true, true] 0 1).mulVec (Pi.single (![i, j] : Idx m n 2) 1) =
        sgn (par m i * par m j) • Pi.single (![j, i] : Idx m n 2) (1 : ℂ) := by
  ext y
  rw [Matrix.mulVec_single_one]; show Omega m n _ 0 1 y _ = _; rw [wb71_omega_apply]
  simp [unitOn, ite_and, Pi.single_apply, funext_iff, Fin.forall_fin_two]
  by_cases h0 : y 0 = j <;> by_cases h1 : y 1 = i <;> simp [h0, h1, eq_comm (a := i)]
  subst h1
  rcases wb71_par m n (y 1) with ha | ha <;> rcases wb71_par m n j with hb | hb <;>
    simp [ha, hb, sgn]

private lemma wb71_ww (m n : ℕ) (i j : Fin (m + n)) :
    (Omega m n ![false, false] 0 1).mulVec (Pi.single (![i, j] : Idx m n 2) 1) =
        sgn (par m i * par m j) • Pi.single (![j, i] : Idx m n 2) (1 : ℂ) := by
  ext y
  rw [Matrix.mulVec_single_one]; show Omega m n _ 0 1 y _ = _; rw [wb71_omega_apply]
  simp [unitOn, ite_and, Pi.single_apply, funext_iff, Fin.forall_fin_two]
  by_cases h0 : y 0 = j <;> by_cases h1 : y 1 = i <;> simp [h0, h1, eq_comm (a := i)]
  subst h1
  rcases wb71_par m n (y 1) with ha | ha <;> rcases wb71_par m n j with hb | hb <;>
    simp [ha, hb, sgn]

private lemma wb71_vw (m n : ℕ) (i j : Fin (m + n)) :
    (Omega m n ![true, false] 0 1).mulVec (Pi.single (![i, j] : Idx m n 2) 1) =
        -((if i = j then sgn (par m i) else 0) • ∑ k : Fin (m + n), Pi.single (![k, k] : Idx m n 2) (1 : ℂ)) := by
  ext y
  rw [Matrix.mulVec_single_one]; show Omega m n _ 0 1 y _ = _; rw [wb71_omega_apply]
  simp [unitOn, ite_and]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, funext_iff,
      Fin.forall_fin_two, true_and]
    by_cases h : y 0 = y 1
    · simp only [h, sgn]
      rcases wb71_par m n i with ha | ha <;> rcases wb71_par m n (y 1) with hb | hb <;>
        simp [ha, hb]
    · simp [h, sgn]
      exact fun h' => h h'.symm
  · simp [hij]

private lemma wb71_wv (m n : ℕ) (i j : Fin (m + n)) :
    (Omega m n ![false, true] 0 1).mulVec (Pi.single (![i, j] : Idx m n 2) 1) =
        -((if i = j then (1 : ℂ) else 0) • ∑ k : Fin (m + n), sgn (par m k) • Pi.single (![k, k] : Idx m n 2) (1 : ℂ)) := by
  ext y
  rw [Matrix.mulVec_single_one]; show Omega m n _ 0 1 y _ = _; rw [wb71_omega_apply]
  simp [unitOn, ite_and]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, funext_iff,
      Fin.forall_fin_two, true_and]
    by_cases h : y 0 = y 1
    · simp only [h, sgn]
      rcases wb71_par m n i with ha | ha <;> rcases wb71_par m n (y 1) with hb | hb <;>
        simp [ha, hb]
    · simp only [h, sgn]
      simp only [if_false, mul_zero, zero_mul]
      rw [eq_comm, neg_eq_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg (fun hx : y 0 = ![x, x] 0 ∧ y 1 = ![x, x] 1 => h (hx.1.trans hx.2.symm)), smul_zero]
  · simp [hij]

theorem solution (m n : ℕ) (i j : Fin (m + n)) :
    (Omega m n ![true, true] 0 1).mulVec (Pi.single (![i, j] : Idx m n 2) 1) =
        sgn (par m i * par m j) • Pi.single (![j, i] : Idx m n 2) (1 : ℂ) ∧
    (Omega m n ![false, false] 0 1).mulVec (Pi.single (![i, j] : Idx m n 2) 1) =
        sgn (par m i * par m j) • Pi.single (![j, i] : Idx m n 2) (1 : ℂ) ∧
    (Omega m n ![true, false] 0 1).mulVec (Pi.single (![i, j] : Idx m n 2) 1) =
        -((if i = j then sgn (par m i) else 0) • ∑ k : Fin (m + n), Pi.single (![k, k] : Idx m n 2) (1 : ℂ)) ∧
    (Omega m n ![false, true] 0 1).mulVec (Pi.single (![i, j] : Idx m n 2) 1) =
        -((if i = j then (1 : ℂ) else 0) • ∑ k : Fin (m + n), sgn (par m k) • Pi.single (![k, k] : Idx m n 2) (1 : ℂ)) :=
  ⟨wb71_vv m n i j, wb71_ww m n i j, wb71_vw m n i j, wb71_wv m n i j⟩
