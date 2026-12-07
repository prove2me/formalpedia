-- Prove2me | solution 1 for FlexibleNRM.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:11:39.288494+00:00
-- url     : https://prove2.me/submissions/dc044e9e-f9df-4425-828f-7faf57f2784f

import Mathlib
import Definitions.hex_b8.hex_0d.Def_FlexibleNRM_Feasible
import Definitions.hex_cf.hex_5a.Def_FlexibleNRM_vfa

open FlexibleNRM

/-- `Ψ̂_t` is bounded on slack vectors `0 ≤ w ≤ c`. -/
theorem flexNRM_vfaResource_le {n m r : ℕ} (N : Network n m r) (γ : Fin n → Fin r → ℕ → ℝ)
    (t : ℕ) (w : Fin m → ℕ) (hw : ∀ i, w i ≤ N.c i) :
    vfaResource N γ t (fun i => (w i : ℤ)) ≤ ∑ j, ∑ p ∈ N.R j, |γ j p t| := by
  unfold vfaResource
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => ?_
  have h0 : 0 ≤ psi N p (fun i => (w i : ℤ)) := by
    unfold psi
    refine Finset.le_inf' _ _ fun i _ => ?_
    push_cast
    positivity
  have h1 : psi N p (fun i => (w i : ℤ)) ≤ 1 := by
    unfold psi
    obtain ⟨i, hi⟩ := N.A_nonempty p
    refine (Finset.inf'_le _ hi).trans ?_
    push_cast
    have hc : (0 : ℝ) < N.c i := by exact_mod_cast N.c_pos i
    rw [div_le_one hc]
    exact_mod_cast hw i
  calc γ j p t * psi N p (fun i => (w i : ℤ))
      ≤ |γ j p t| * psi N p (fun i => (w i : ℤ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ |γ j p t| := mul_le_of_le_one_right (abs_nonneg _) h1

theorem solution {n m r : ℕ} (N : Network n m r) (γ : Fin n → Fin r → ℕ → ℝ) (t : ℕ)
    (x : Fin n → ℕ) (y : Fin n → Fin r → ℕ) (hy : y ∈ routeAssignments N x)
    (j : Fin n) (p : Fin r) (hp : p ∈ N.R j) (w : Fin m → ℤ)
    (hw : ∀ i, w i = (N.c i : ℤ) - ∑ k, ∑ q ∈ N.R k, (N.a i q : ℤ) * (y k q : ℤ))
    (hw1 : ∀ i ∈ N.A p, 1 ≤ w i) :
    Feasible N (x + Pi.single j 1) ∧
      vfaResource N γ t (w - ∑ i ∈ N.A p, Pi.single i 1) ≤
        vfa N γ t (x + Pi.single j 1) := by
  obtain ⟨hrow, hcap⟩ := hy
  set y' : Fin n → Fin r → ℕ := fun k q => y k q + if k = j ∧ q = p then 1 else 0 with hy'
  have hrow' : ∀ k, ∑ q ∈ N.R k, y' k q = (x + Pi.single j 1 : Fin n → ℕ) k := by
    intro k
    simp only [hy', Finset.sum_add_distrib, hrow, Pi.add_apply]
    by_cases hk : k = j
    · subst hk; simp [hp]
    · simp [hk]
  have huse : ∀ i, ∑ k, ∑ q ∈ N.R k, N.a i q * y' k q =
      ∑ k, ∑ q ∈ N.R k, N.a i q * y k q + N.a i p := by
    intro i
    simp only [hy', mul_add, Finset.sum_add_distrib]
    congr 1
    simp [mul_ite, ite_and, hp]
  have hle : ∀ i, ∑ k, ∑ q ∈ N.R k, N.a i q * y k q + N.a i p ≤ N.c i := by
    intro i
    by_cases hi : i ∈ N.A p
    · have h1 := hw1 i hi
      rw [hw i] at h1
      have : N.a i p = 1 := by simp [Network.a, hi]
      rw [this]
      have : ((∑ k, ∑ q ∈ N.R k, N.a i q * y k q : ℕ) : ℤ) =
          ∑ k, ∑ q ∈ N.R k, (N.a i q : ℤ) * (y k q : ℤ) := by push_cast; rfl
      omega
    · have : N.a i p = 0 := by simp [Network.a, hi]
      rw [this, add_zero]
      exact hcap i
  set w' : Fin m → ℕ := fun i => N.c i - (∑ k, ∑ q ∈ N.R k, N.a i q * y k q + N.a i p)
    with hw'
  have heq : ∀ i, ∑ k, ∑ q ∈ N.R k, N.a i q * y' k q + w' i = N.c i := by
    intro i
    rw [huse i, hw']
    have := hle i
    simp only
    omega
  have hcast : (fun i => (w' i : ℤ)) = w - ∑ i ∈ N.A p, Pi.single i 1 := by
    funext i
    have hs : (∑ l ∈ N.A p, (Pi.single l 1 : Fin m → ℤ)) i = (N.a i p : ℤ) := by
      rw [Finset.sum_apply]
      simp only [Pi.single_apply]
      rw [Finset.sum_ite_eq]
      simp [Network.a]
    rw [Pi.sub_apply, hs, hw i, hw']
    have := hle i
    simp only
    push_cast [Nat.cast_sub this]
    ring
  refine ⟨⟨y', fun k => hrow' k, fun i => (huse i).symm ▸ hle i⟩, ?_⟩
  unfold vfa
  refine le_csSup ⟨∑ j, ∑ p ∈ N.R j, |γ j p t|, ?_⟩ ⟨y', w', hrow', heq, by rw [hcast]⟩
  rintro v ⟨y₀, w₀, -, hc, rfl⟩
  exact flexNRM_vfaResource_le N γ t w₀ fun i => by have := hc i; omega
