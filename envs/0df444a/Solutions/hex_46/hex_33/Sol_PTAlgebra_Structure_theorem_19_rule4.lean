-- Prove2me | solution 1 for PTAlgebra.Structure.theorem_19_rule4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:05:09.53495+00:00
-- url     : https://prove2.me/submissions/ac7b9409-7ddd-4703-85e7-b7203804b2a3

import Mathlib
import Definitions.hex_0e.hex_d9.Def_PTAlgebra_Structure_Defs

open PTCommutant.OperatorBasis QAlgorithms.Schur

namespace PTRule4Aux

theorem entry {d m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) (x y : Site d (m + 2)) :
    ptLast (tensorPermutation d (m + 2) σ) x y =
      if (x (σ (Fin.last (m + 1))) = x (Fin.last (m + 1)) ∧
          y (σ⁻¹ (Fin.last (m + 1))) = y (Fin.last (m + 1)) ∧
          ∀ j, j ≠ σ⁻¹ (Fin.last (m + 1)) → j ≠ Fin.last (m + 1) → x (σ j) = y j)
      then 1 else 0 := by
  set n := Fin.last (m + 1)
  simp only [ptLast, tensorPermutation, Matrix.of_apply]
  congr 1
  apply propext
  have ha : σ⁻¹ n ≠ n := by
    intro h; apply hσ; nth_rewrite 1 [← h]; simp
  constructor
  · intro h
    have h' : ∀ j, Function.update x n (y n) (σ j) = Function.update y n (x n) j := by
      intro j
      have := congrFun h (σ j)
      simpa using this
    refine ⟨?_, ?_, ?_⟩
    · have := h' n
      simpa [Function.update_of_ne hσ] using this
    · have := h' (σ⁻¹ n)
      have e : σ (σ⁻¹ n) = n := by simp
      rw [e, Function.update_self, Function.update_of_ne ha] at this
      exact this.symm
    · intro j hj1 hj2
      have := h' j
      have hσj : σ j ≠ n := by
        intro e; apply hj1; rw [← e]; simp
      simpa [Function.update_of_ne hσj, Function.update_of_ne hj2] using this
  · rintro ⟨h1, h2, h3⟩
    funext i
    simp only [Function.comp_apply]
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [Equiv.symm_apply_apply]
    show Function.update x n (y n) (σ j) = Function.update y n (x n) j
    by_cases hj2 : j = n
    · subst hj2
      simp [Function.update_of_ne hσ, h1]
    by_cases hj1 : j = σ⁻¹ n
    · subst hj1
      have e : σ (σ⁻¹ n) = n := by simp
      rw [e, Function.update_self, Function.update_of_ne ha, h2]
    have hσj : σ j ≠ n := by
      intro e; apply hj1; rw [← e]; simp
    simp [Function.update_of_ne hσj, Function.update_of_ne hj2, h3 j hj1 hj2]

theorem tau_facts {k : ℕ} (σ ρ : Equiv.Perm (Fin k)) (n : Fin k)
    (hσ : σ n ≠ n) (hρ : ρ n ≠ n) :
    let τ := Equiv.swap (σ (ρ n)) n * σ * ρ * Equiv.swap (ρ⁻¹ n) n
    τ n = σ n ∧ τ⁻¹ n = ρ⁻¹ n ∧
      ∀ j, j ≠ ρ⁻¹ n → j ≠ n →
        τ j = if ρ j = σ⁻¹ n then σ (ρ n) else σ (ρ j) := by
  intro τ
  have ha : σ⁻¹ n ≠ n := by
    intro h; apply hσ; nth_rewrite 1 [← h]; simp
  have ha' : ρ⁻¹ n ≠ n := by
    intro h; apply hρ; nth_rewrite 1 [← h]; simp
  have hσρ : σ (ρ n) ≠ σ n := fun h => hρ (σ.injective h)
  refine ⟨?_, ?_, ?_⟩
  · simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    have e : ρ (ρ⁻¹ n) = n := by simp
    rw [e, Equiv.swap_apply_of_ne_of_ne hσρ.symm hσ]
  · rw [Equiv.Perm.inv_eq_iff_eq]
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · intro j hj1 hj2
    simp only [τ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    have hρj : ρ j ≠ ρ n := fun h => hj2 (ρ.injective h)
    split_ifs with h
    · have : σ (ρ j) = n := by rw [h]; simp
      rw [this, Equiv.swap_apply_right]
    · have h1 : σ (ρ j) ≠ σ (ρ n) := fun e => hρj (σ.injective e)
      have h2 : σ (ρ j) ≠ n := by
        intro e; apply h; rw [← e]; simp
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

def cond {d k : ℕ} (π : Equiv.Perm (Fin k)) (n : Fin k) (u v : Fin k → Fin d) : Prop :=
  u (π n) = u n ∧ v (π⁻¹ n) = v n ∧ ∀ j, j ≠ π⁻¹ n → j ≠ n → u (π j) = v j

instance {d k : ℕ} (π : Equiv.Perm (Fin k)) (n : Fin k) (u v : Fin k → Fin d) :
    Decidable (cond π n u v) := by
  unfold cond; infer_instance

theorem core {d k : ℕ} (σ ρ : Equiv.Perm (Fin k)) (n : Fin k)
    (hσ : σ n ≠ n) (hρ : ρ n ≠ n) (x y : Fin k → Fin d) :
    (∑ z : Fin k → Fin d, (if cond σ n x z then (1 : ℂ) else 0) *
        (if cond ρ n z y then (1 : ℂ) else 0)) =
      (if σ⁻¹ n = ρ n then (d : ℂ) else 1) *
        (if cond (Equiv.swap (σ (ρ n)) n * σ * ρ * Equiv.swap (ρ⁻¹ n) n) n x y
          then (1 : ℂ) else 0) := by
  classical
  obtain ⟨T1, T2, T3⟩ := tau_facts σ ρ n hσ hρ
  set τ := Equiv.swap (σ (ρ n)) n * σ * ρ * Equiv.swap (ρ⁻¹ n) n
  have ha : σ⁻¹ n ≠ n := by
    intro h; apply hσ; nth_rewrite 1 [← h]; simp
  set a := σ⁻¹ n with ha_def
  have hσa : σ a = n := by simp [a]
  let g : Fin d → Fin k → Fin d := fun c j => if j = a ∨ j = n then c else x (σ j)
  have hsupp : ∀ z, cond σ n x z ∧ cond ρ n z y → z = g (z n) := by
    rintro z ⟨⟨_, h2, h3⟩, _⟩
    funext j
    simp only [g]
    split_ifs with h
    · rcases h with h | h
      · rw [h]; exact h2
      · rw [h]
    · push Not at h
      exact (h3 j h.1 h.2).symm
  have hinj : Function.Injective g := by
    intro c1 c2 h
    have := congrFun h n
    simpa [g] using this
  simp_rw [ite_zero_mul_ite_zero, mul_one]
  have hsum : (∑ z : Fin k → Fin d, if cond σ n x z ∧ cond ρ n z y then (1 : ℂ) else 0) =
      ∑ c : Fin d, if cond σ n x (g c) ∧ cond ρ n (g c) y then (1 : ℂ) else 0 := by
    rw [← Finset.sum_image (f := fun z => if cond σ n x z ∧ cond ρ n z y then (1 : ℂ) else 0)
      (fun c1 _ c2 _ h => hinj h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    rw [if_neg]
    intro h
    exact hz (Finset.mem_image.2 ⟨z n, Finset.mem_univ _, (hsupp z h).symm⟩)
  rw [hsum]
  have hgρ : ∀ c j, j ≠ ρ⁻¹ n → g c (ρ j) = if ρ j = a then c else x (σ (ρ j)) := by
    intro c j hj
    have : ρ j ≠ n := by
      intro e; apply hj; rw [← e]; simp
    simp only [g, this, or_false]
  have key : ∀ c, (cond σ n x (g c) ∧ cond ρ n (g c) y) ↔
      (cond τ n x y ∧ (a ≠ ρ n → c = x (σ (ρ n)))) := by
    intro c
    have gn : g c n = c := by simp [g]
    have ga : g c a = c := by simp [g]
    have gb : g c (ρ n) = if a = ρ n then c else x (σ (ρ n)) := by
      by_cases h : a = ρ n
      · rw [if_pos h, ← h, ga]
      · rw [if_neg h]
        simp only [g, Ne.symm h, hρ, or_self, if_false]
    have hjn : ∀ j, j ≠ n → ρ j ≠ ρ n := fun j hj e => hj (ρ.injective e)
    unfold cond
    rw [T1, T2]
    constructor
    · rintro ⟨⟨h1, -, -⟩, ⟨h4, h5, h6⟩⟩
      have hc : a ≠ ρ n → c = x (σ (ρ n)) := by
        intro hne
        rw [gb, gn, if_neg hne] at h4
        exact h4.symm
      refine ⟨⟨h1, h5, fun j hj1 hj2 => ?_⟩, hc⟩
      rw [T3 j hj1 hj2, ← h6 j hj1 hj2, hgρ c j hj1]
      split_ifs with h
      · have hne : a ≠ ρ n := fun e => hjn j hj2 (h.trans e)
        exact (hc hne).symm
      · rfl
    · rintro ⟨⟨h1, h5, h6⟩, hc⟩
      refine ⟨⟨h1, by rw [ga, gn], fun j hj1 hj2 => by simp only [g]; rw [if_neg (fun h => h.elim hj1 hj2)]⟩,
        ⟨?_, h5, fun j hj1 hj2 => ?_⟩⟩
      · rw [gb, gn]
        split_ifs with h
        · rfl
        · exact (hc h).symm
      · rw [hgρ c j hj1, ← h6 j hj1 hj2, T3 j hj1 hj2]
        split_ifs with h
        · have hne : a ≠ ρ n := fun e => hjn j hj2 (h.trans e)
          exact hc hne
        · rfl
  simp_rw [key]
  by_cases H : a = ρ n
  · simp [H]
  · simp [H, ite_and]

end PTRule4Aux

theorem solution {d m : ℕ} (hd : 1 ≤ d)
    (σ ρ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1))
    (hρ : ρ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    ptLast (tensorPermutation d (m + 2) σ) *
      ptLast (tensorPermutation d (m + 2) ρ) =
    (if σ⁻¹ (Fin.last (m + 1)) = ρ (Fin.last (m + 1))
      then (d : ℂ) else 1) •
      ptLast (tensorPermutation d (m + 2)
        (Equiv.swap (σ (ρ (Fin.last (m + 1)))) (Fin.last (m + 1)) *
          σ * ρ * Equiv.swap (ρ⁻¹ (Fin.last (m + 1))) (Fin.last (m + 1)))) := by
  obtain ⟨T1, -, -⟩ := PTRule4Aux.tau_facts σ ρ (Fin.last (m + 1)) hσ hρ
  have hτ := T1 ▸ hσ
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, PTRule4Aux.entry _ hτ, smul_eq_mul]
  simp_rw [PTRule4Aux.entry _ hσ, PTRule4Aux.entry _ hρ]
  exact PTRule4Aux.core σ ρ (Fin.last (m + 1)) hσ hρ x y
