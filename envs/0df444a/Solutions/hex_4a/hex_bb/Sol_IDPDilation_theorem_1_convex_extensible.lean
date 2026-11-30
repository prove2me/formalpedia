-- Prove2me | solution 1 for IDPDilation.theorem_1_convex_extensible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:22:29.014069+00:00
-- url     : https://prove2.me/submissions/1eabf443-9f2a-4eb8-a09e-9bfa725e4f67

import Theorems.hex_b7.hex_10.Thm_IDPDilation_lemma_17
import Theorems.hex_64.hex_b0.Thm_IDPDilation_lemma_8
import Theorems.hex_f0.hex_4c.Thm_GraverBound_graver_decomp_sup

open Matrix

namespace IDPDilation.T1XAux
open FourBlockIP.FPT

theorem elim_symm_zero {m : ℕ} (v : Fin m → ℤ) (a : Fin (m + 0)) :
    Sum.elim v (0 : Fin 0 → ℤ) (finSumFinEquiv.symm a) = v a := by
  rcases h : finSumFinEquiv.symm a with j | j
  · have : a = finSumFinEquiv (Sum.inl j) := by rw [← h]; simp
    simp only [Sum.elim_inl]
    rw [this]; simp only [finSumFinEquiv_apply_left]
    rfl
  · exact j.elim0

theorem theorem_1_convex_extensible (m Δ : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ {n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ),
        ConvexExtensibleOnExt (valueFn A f r M) Set.univ := by
  classical
  obtain ⟨hNpos, -, hIDP⟩ := IDPDilation.lemma_8 m Δ
  set N := (2 * (4 * m + 1) * max Δ 1 + 1) ^ m *
        (Finset.Icc 1 ((2 * (4 * m + 1) * max Δ 1 + 1) ^ m)).lcm id with hNdef
  let cls : MatrixClass := {S : SizedMatrix | S.1 = m ∧ ∀ i j, |S.2.2 i j| ≤ (Δ : ℤ)}
  have hcls : ClosedUnderInvertingColumns cls := by
    intro m' n' A' hA' j
    obtain ⟨hm', hb⟩ := hA'
    refine ⟨hm', fun a c => ?_⟩
    simp only [invertColumn]
    split_ifs
    · rw [abs_neg]; exact hb a c
    · exact hb a c
  set G : ℕ := (2 * m * max Δ 1 + 1) ^ m with hGdef
  set ℓ : ℕ := (2 * m * ((2 * G + 1) ^ m * G) + 1) ^ m
  have hℓ : (2 * m * ((2 * G + 1) ^ m * G) + 1) ^ m ≤ 2 ^ ℓ := (Nat.lt_two_pow_self).le
  refine ⟨2 ^ ℓ * N, Nat.mul_pos (by positivity) hNpos, ?_⟩
  intro n A hA f r
  have hG : ∀ y : Fin n ⊕ Fin m → ℤ,
      Matrix.fromCols ((A : Matrix (Fin (m + 0)) (Fin n) ℤ).submatrix finSumFinEquiv id)
          (Matrix.fromRows (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin 0) (Fin m) ℤ)) *ᵥ y = 0 →
      ∃ gs : List (Fin n ⊕ Fin m → ℤ),
        (∀ g ∈ gs, Matrix.fromCols ((A : Matrix (Fin (m + 0)) (Fin n) ℤ).submatrix finSumFinEquiv id)
            (Matrix.fromRows (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin 0) (Fin m) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y := by
    intro y hy
    have hbd : ∀ i j, |Matrix.fromCols ((A : Matrix (Fin (m + 0)) (Fin n) ℤ).submatrix finSumFinEquiv id)
        (Matrix.fromRows (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin 0) (Fin m) ℤ)) i j| ≤
        ((max Δ 1 : ℕ) : ℤ) := by
      intro i j
      rcases j with j | j
      · simp only [Matrix.fromCols_apply_inl, Matrix.submatrix_apply, id]
        exact (hA _ _).trans (by exact_mod_cast le_max_left Δ 1)
      · rcases i with i | i
        · simp only [Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.one_apply]
          split_ifs <;> simp <;> exact_mod_cast le_max_right Δ 1
        · exact i.elim0
    obtain ⟨gs, hgs, hsum⟩ := GraverBound.graver_decomp_sup _ (max Δ 1) hbd y hy
    refine ⟨gs, fun g hg => ⟨(hgs g hg).1, (hgs g hg).2.1, fun j => ?_⟩, hsum⟩
    have := (hgs g hg).2.2 j
    simpa [Fintype.card_sum, Fintype.card_fin, hGdef] using this
  have hmem : (⟨m + 0, n, (A : Matrix (Fin (m + 0)) (Fin n) ℤ)⟩ : SizedMatrix) ∈ cls :=
    ⟨rfl, fun i j => hA i j⟩
  have h := IDPDilation.lemma_17 cls N hNpos hIDP hcls (d := m) (m' := 0) A hmem G hG ℓ hℓ r f
  convert h using 1
  funext z
  congr 1
  funext a
  exact (elim_symm_zero z a).symm

end IDPDilation.T1XAux

open FourBlockIP.FPT in
theorem solution (m Δ : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ {n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ),
        ConvexExtensibleOnExt (valueFn A f r M) Set.univ :=
  IDPDilation.T1XAux.theorem_1_convex_extensible m Δ
