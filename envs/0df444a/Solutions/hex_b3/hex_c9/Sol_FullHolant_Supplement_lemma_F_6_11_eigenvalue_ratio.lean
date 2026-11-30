-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_11_eigenvalue_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:23:45.160562+00:00
-- url     : https://prove2.me/submissions/1cb2a650-62b6-43ec-8d21-c754b8cfa4b2

import Mathlib

set_option autoImplicit false

theorem solution
    (l₁ l₂ : ℂ) (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) :
    (∀ m : ℕ, (∃ c : ℂ, (Matrix.diagonal ![l₁, l₂]) ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      (l₁ / l₂) ^ m = 1) ∧
    (∀ m : ℕ, 0 < m →
      (((∃ c : ℂ, (Matrix.diagonal ![l₁, l₂]) ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        ∀ k : ℕ, 0 < k → k < m →
          ¬ ∃ c : ℂ, (Matrix.diagonal ![l₁, l₂]) ^ k = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      IsPrimitiveRoot (l₁ / l₂) m)) ∧
    (∀ m : ℕ, 0 < m → ¬ ∃ c : ℂ, (!![l₁, 1; 0, l₁]) ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hdiag : ∀ m : ℕ, (∃ c : ℂ, (Matrix.diagonal ![l₁, l₂]) ^ m = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ↔
      (l₁ / l₂) ^ m = 1 := by
    intro m
    rw [Matrix.diagonal_pow]
    constructor
    · rintro ⟨c, hc⟩
      have e0 := congrFun (congrFun hc 0) 0
      have e1 := congrFun (congrFun hc 1) 1
      simp [Matrix.diagonal] at e0 e1
      rw [div_pow, e0, e1, div_self]
      intro hc0; rw [hc0] at e1; exact pow_ne_zero m h₂ e1
    · intro h
      refine ⟨l₂ ^ m, ?_⟩
      have : l₁ ^ m = l₂ ^ m := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero m h₂)] at h; exact h
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, this]
  refine ⟨hdiag, ?_, ?_⟩
  · intro m hm
    constructor
    · rintro ⟨h1, h2⟩
      rw [hdiag] at h1
      exact IsPrimitiveRoot.mk_of_lt _ hm h1 (fun l hl hlm hpow => h2 l hl hlm ((hdiag l).2 hpow))
    · intro hp
      refine ⟨(hdiag m).2 hp.pow_eq_one, fun k hk hkm h => ?_⟩
      have := hp.dvd_of_pow_eq_one k ((hdiag k).1 h)
      exact absurd (Nat.le_of_dvd hk this) (by omega)
  · intro m hm
    rintro ⟨c, hc⟩
    have hpow : ∀ n : ℕ, (!![l₁, 1; 0, l₁]) ^ (n + 1) =
        !![l₁ ^ (n + 1), ((n : ℂ) + 1) * l₁ ^ n; 0, l₁ ^ (n + 1)] := by
      intro n
      induction n with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ n ih =>
        rw [pow_succ, ih]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [hpow] at hc
    have e := congrFun (congrFun hc 0) 1
    simp at e
    rcases e with e | e
    · have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact this e
    · exact h₁ e.1
