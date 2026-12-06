-- Prove2me | solution 1 for PTCommutant.OperatorBasis.lemma_26
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:02:50.423661+00:00
-- url     : https://prove2.me/submissions/e1e88f2d-4513-4273-8497-03ce9a89d134

import Mathlib
import Definitions.hex_46.hex_8c.Def_PTCommutant_OperatorBasis_Model

open QAlgorithms.Schur PTCommutant.OperatorBasis

namespace PT26Aux

lemma T_mul {d n : ℕ} (σ ρ : Equiv.Perm (Fin n)) :
    tensorPermutation d n σ * tensorPermutation d n ρ = tensorPermutation d n (σ * ρ) := by
  ext y x
  simp only [tensorPermutation, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rfl

lemma T_mul_apply {d n : ℕ} (ρ : Equiv.Perm (Fin n)) (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (y x : Fin n → Fin d) : (tensorPermutation d n ρ * M) y x = M (y ∘ ρ) x := by
  simp only [Matrix.mul_apply, tensorPermutation, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (y ∘ ρ)]
  · rw [if_pos]; ext i; simp
  · intro z _ hz
    rw [if_neg]
    rintro rfl
    apply hz; ext i; simp
  · simp

lemma mul_T_apply {d n : ℕ} (ρ : Equiv.Perm (Fin n)) (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (y x : Fin n → Fin d) : (M * tensorPermutation d n ρ) y x = M y (x ∘ ρ.symm) := by
  simp only [Matrix.mul_apply, tensorPermutation, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

lemma conj_pt {d k : ℕ} (ρ ρ' : Equiv.Perm (Fin (k + 1))) (hρ : ρ (Fin.last k) = Fin.last k)
    (hρ' : ρ' (Fin.last k) = Fin.last k) (X : Op d (k + 1)) :
    tensorPermutation d (k + 1) ρ * ptLast X * tensorPermutation d (k + 1) ρ' =
      ptLast (tensorPermutation d (k + 1) ρ * X * tensorPermutation d (k + 1) ρ') := by
  have h1 : ρ.symm (Fin.last k) = Fin.last k := by rw [Equiv.symm_apply_eq]; exact hρ.symm
  have h2 : ρ'.symm (Fin.last k) = Fin.last k := by rw [Equiv.symm_apply_eq]; exact hρ'.symm
  ext y x
  rw [mul_T_apply, T_mul_apply]
  simp only [ptLast, Matrix.of_apply]
  rw [mul_T_apply, T_mul_apply, Function.update_comp_equiv, Function.update_comp_equiv, h1,
    Equiv.symm_symm, hρ']
  simp [Function.comp_apply, hρ, h2]

lemma lift_cast {k j : ℕ} (p : Equiv.Perm (Fin k)) (i : Fin k) :
    liftPerm k j p (Fin.castLE (by omega) i) = Fin.castLE (by omega) (p i) :=
  Equiv.Perm.extendDomain_apply_image p (Fin.castLEquiv _) i

lemma lift_ge {k j : ℕ} (p : Equiv.Perm (Fin k)) (i : Fin (k + j)) (h : k ≤ i.val) :
    liftPerm k j p i = i :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp; omega)

end PT26Aux

open PT26Aux in
theorem solution {m d : ℕ} (π : Fin (m + 1) → Equiv.Perm (Fin (m + 1)))
    (hπ : ∀ k, π k (Fin.last m) = k) (a b : Fin (m + 1)) (τ : Equiv.Perm (Fin (m + 2)))
    (ha : τ a.castSucc = Fin.last (m + 1)) (hb : τ (Fin.last (m + 1)) = b.castSucc) :
    ∃ σ : Equiv.Perm (Fin m),
      liftPerm m 2 σ =
          (liftPerm (m + 1) 1 (π b))⁻¹ * τ * liftPerm (m + 1) 1 (π a) * swapLast m ∧
        ptLast (tensorPermutation d (m + 2) τ) =
          tensorPermutation d (m + 2) (liftPerm (m + 1) 1 (π b)) *
            tensorPermutation d (m + 2) (liftPerm m 2 σ) *
            ptLast (tensorPermutation d (m + 2) (swapLast m)) *
            tensorPermutation d (m + 2) ((liftPerm (m + 1) 1 (π a))⁻¹) := by
  set ρ : Equiv.Perm (Fin (m + 2)) :=
    (liftPerm (m + 1) 1 (π b))⁻¹ * τ * liftPerm (m + 1) 1 (π a) * swapLast m with hρdef
  have hLlast : ∀ p : Equiv.Perm (Fin (m + 1)), liftPerm (m + 1) 1 p (Fin.last (m + 1)) =
      Fin.last (m + 1) := fun p => lift_ge p _ (by simp)
  have hLm : ∀ p : Equiv.Perm (Fin (m + 1)), liftPerm (m + 1) 1 p ⟨m, by omega⟩ =
      (p (Fin.last m)).castSucc := by
    intro p
    have := lift_cast (j := 1) p (Fin.last m)
    exact this
  have hfixL : ρ (Fin.last (m + 1)) = Fin.last (m + 1) := by
    simp only [hρdef, Equiv.Perm.mul_apply, swapLast, Equiv.swap_apply_right, hLm, hπ, ha]
    rw [Equiv.Perm.inv_eq_iff_eq, hLlast]
  have hfixm : ρ ⟨m, by omega⟩ = ⟨m, by omega⟩ := by
    simp only [hρdef, Equiv.Perm.mul_apply, swapLast, Equiv.swap_apply_left, hLlast, hb]
    rw [Equiv.Perm.inv_eq_iff_eq, hLm, hπ]
  have hfix : ∀ i : Fin (m + 2), m ≤ i.val → ρ i = i := by
    intro i hi
    rcases (show i.val = m ∨ i.val = m + 1 by omega) with h | h
    · have : i = ⟨m, by omega⟩ := Fin.ext h
      rw [this]; exact hfixm
    · have : i = Fin.last (m + 1) := Fin.ext h
      rw [this]; exact hfixL
  have hp : ∀ i : Fin (m + 2), (i : ℕ) < m ↔ (ρ i : ℕ) < m := by
    intro i
    constructor
    · intro hi
      by_contra h
      have h' := hfix (ρ i) (by omega)
      have := ρ.injective h'
      rw [this] at h; omega
    · intro hi
      by_contra h
      rw [hfix i (by omega)] at hi; omega
  have hσ : liftPerm m 2 ((Fin.castLEquiv (show m ≤ m + 2 by omega)).symm.permCongr
      (ρ.subtypePerm fun i => (hp i).symm)) = ρ := by
    ext i
    by_cases hi : (i : ℕ) < m
    · rw [show (liftPerm m 2) = Equiv.Perm.extendDomainHom _ from rfl,
        Equiv.Perm.extendDomainHom_apply,
        Equiv.Perm.extendDomain_apply_subtype (b := i) _ (Fin.castLEquiv _) hi]
      simp [Equiv.permCongr_apply, Fin.castLEquiv]
    · rw [lift_ge _ _ (by omega), hfix i (by omega)]
  refine ⟨_, hσ, ?_⟩
  rw [hσ, T_mul]
  have hc := conj_pt (d := d) (k := m + 1) (liftPerm (m + 1) 1 (π b) * ρ)
    ((liftPerm (m + 1) 1 (π a))⁻¹) (by simp [Equiv.Perm.mul_apply, hfixL, hLlast])
    (by rw [Equiv.Perm.inv_eq_iff_eq, hLlast]) (tensorPermutation d (m + 2) (swapLast m))
  rw [hc, T_mul, T_mul]
  congr 2
  simp only [hρdef]
  unfold swapLast
  group
  simp
