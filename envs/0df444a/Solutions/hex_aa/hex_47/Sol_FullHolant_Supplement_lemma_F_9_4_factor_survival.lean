-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_4_factor_survival
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:35:53.430112+00:00
-- url     : https://prove2.me/submissions/95c29fa5-7e3b-4bce-8b7c-a5cd5c353bc8

import Mathlib

set_option autoImplicit false

open Finset

theorem solution {n : ℕ} (σ τ : Fin n → Fin n) (hσ : ∀ u, σ (σ u) = u) (hσ' : ∀ u, σ u ≠ u)
    (B : Fin n → Bool → Bool → ℂ) (hB0 : ∀ u α, B u α α = 0) (hB1 : ∀ u α, B u α (!α) ≠ 0)
    (i j : Fin n) (hij : i ≠ j)
    (hτ : ∀ u, τ (τ u) = u) (hτi : τ i = i) (hτj : τ j = j)
    (hτ' : ∀ u, u ≠ i → u ≠ j → τ u ≠ u)
    (lam : ℂ) (hlam : lam ≠ 0)
    (hcon : ∀ x : Fin n → Bool,
      ∑ α : Bool, ∏ u ∈ univ.filter (fun u => u < σ u),
          B u (Function.update (Function.update x i α) j (!α) u)
            (Function.update (Function.update x i α) j (!α) (σ u)) =
        lam * ∏ u ∈ univ.filter (fun u => u < τ u), (if x u ≠ x (τ u) then (1 : ℂ) else 0)) :
    ∀ u, u < σ u → u ≠ i → u ≠ j → σ u ≠ i → σ u ≠ j → B u false true = B u true false := by
  classical
  intro u0 hu0 hu0i hu0j hVi hVj
  set S := univ.filter (fun u => u < σ u) with hS
  set T := univ.filter (fun u => u < τ u) with hT
  set y : (Fin n → Bool) → Bool → (Fin n → Bool) := fun x α =>
    Function.update (Function.update x i α) j (!α) with hy
  set G : (Fin n → Bool) → ℂ := fun x => ∏ u ∈ T, (if x u ≠ x (τ u) then (1 : ℂ) else 0) with hG
  set D : (Fin n → Bool) → ℂ := fun x => ∑ α : Bool, ∏ u ∈ S, B u (y x α u) (y x α (σ u)) with hD
  have hDG : ∀ x, D x = lam * G x := hcon
  have hmem : u0 ∈ S := by simp [hS, hu0]
  -- other factors avoid u0, (σ u0)
  have avoid : ∀ u ∈ S.erase u0, u ≠ u0 ∧ u ≠ (σ u0) ∧ σ u ≠ u0 ∧ σ u ≠ (σ u0) := by
    intro u hu
    have hu' := Finset.mem_erase.mp hu
    have hlt : u < σ u := (Finset.mem_filter.mp hu'.2).2
    refine ⟨hu'.1, ?_, ?_, ?_⟩
    · intro h; rw [h, hσ] at hlt; exact absurd (lt_trans hlt hu0) (lt_irrefl _)
    · intro h; rw [← h, hσ] at hu0; exact absurd (lt_trans hu0 hlt) (lt_irrefl _)
    · intro h; apply hu'.1; rw [← hσ u, h, hσ]
  -- y does not touch u0, (σ u0)
  have hyu0 : ∀ x α, y x α u0 = x u0 := by
    intro x α; simp [hy, Function.update_of_ne hu0j, Function.update_of_ne hu0i]
  have hyV : ∀ x α, y x α (σ u0) = x (σ u0) := by
    intro x α; simp [hy, Function.update_of_ne hVj, Function.update_of_ne hVi]
  -- factorization D x = B u0 (x u0) (x (σ u0)) * R x
  set R : (Fin n → Bool) → ℂ := fun x => ∑ α : Bool, ∏ u ∈ S.erase u0, B u (y x α u) (y x α (σ u))
    with hR
  have hfac : ∀ x, D x = B u0 (x u0) (x (σ u0)) * R x := by
    intro x
    simp only [hD, hR, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [← Finset.mul_prod_erase _ _ hmem, hyu0, hyV]
  -- the swap at (u0, (σ u0))
  set sw : (Fin n → Bool) → (Fin n → Bool) := fun x =>
    Function.update (Function.update x u0 (x (σ u0))) (σ u0) (x u0) with hsw
  have huV : u0 ≠ (σ u0) := (hσ' u0).symm
  have hsw_u0 : ∀ x, sw x u0 = x (σ u0) := by
    intro x; simp [hsw, Function.update_of_ne huV]
  have hswV : ∀ x, sw x (σ u0) = x u0 := by intro x; simp [hsw]
  have hsw_o : ∀ x w, w ≠ u0 → w ≠ (σ u0) → sw x w = x w := by
    intro x w h1 h2; simp [hsw, Function.update_of_ne h1, Function.update_of_ne h2]
  have hRsw : ∀ x, R (sw x) = R x := by
    intro x
    simp only [hR]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.prod_congr rfl
    intro u hu
    obtain ⟨a1, a2, a3, a4⟩ := avoid u hu
    have e : ∀ w, w ≠ u0 → w ≠ (σ u0) → y (sw x) α w = y x α w := by
      intro w h1 h2
      by_cases hwj : w = j
      · subst hwj; simp [hy]
      by_cases hwi : w = i
      · subst hwi; simp [hy, Function.update_of_ne hwj]
      simp only [hy, Function.update_of_ne hwj, Function.update_of_ne hwi]
      exact hsw_o x w h1 h2
    rw [e u a1 a2, e (σ u) a3 a4]
  -- a string with nonzero contraction
  set xg : Fin n → Bool := fun v => decide (v < τ v) with hxg
  have hGxg : G xg = 1 := by
    simp only [hG]
    apply Finset.prod_eq_one
    intro u hu
    have hlt : u < τ u := (Finset.mem_filter.mp hu).2
    have : xg u ≠ xg (τ u) := by
      simp only [hxg, hτ]; simp [hlt, not_lt.mpr hlt.le]
    simp [this]
  have hDx : D xg ≠ 0 := by rw [hDG, hGxg, mul_one]; exact hlam
  set x := xg
  have hRne : R x ≠ 0 := by
    intro h; apply hDx; rw [hfac, h, mul_zero]
  have hBne : B u0 (x u0) (x (σ u0)) ≠ 0 := by
    intro h; apply hDx; rw [hfac, h, zero_mul]
  have hxa : x (σ u0) = !x u0 := by
    have : x u0 ≠ x (σ u0) := by
      intro h; apply hBne; rw [h]; exact hB0 _ _
    revert this; cases x u0 <;> cases x (σ u0) <;> simp
  have hDsw : D (sw x) ≠ 0 := by
    rw [hfac, hRsw, hsw_u0, hswV, hxa]
    exact mul_ne_zero (by simpa using hB1 u0 (!x u0)) hRne
  have hGx : G x ≠ 0 := by
    intro h; apply hDx; rw [hDG, h, mul_zero]
  have hGsw : G (sw x) ≠ 0 := by
    intro h; apply hDsw; rw [hDG, h, mul_zero]
  -- support of G
  have Gsupp : ∀ z, G z ≠ 0 → ∀ u, u ≠ i → u ≠ j → z u ≠ z (τ u) := by
    intro z hz u hui huj
    have hall := Finset.prod_ne_zero_iff.mp hz
    have key : ∀ w, w < τ w → z w ≠ z (τ w) := by
      intro w hw h
      have := hall w (by simp [hT, hw])
      simp [h] at this
    rcases lt_trichotomy u (τ u) with h | h | h
    · exact key u h
    · exact absurd h.symm (hτ' u hui huj)
    · have := key (τ u) (by rw [hτ]; exact h)
      rw [hτ] at this; exact fun e => this e.symm
  -- τ pairs u0 with (σ u0)
  have hτU : τ u0 = (σ u0) := by
    by_contra hne
    set w := τ u0
    have hw0 : w ≠ u0 := hτ' u0 hu0i hu0j
    have g1 := Gsupp x hGx u0 hu0i hu0j
    have g2 := Gsupp (sw x) hGsw u0 hu0i hu0j
    rw [hsw_u0, hsw_o x w hw0 hne, hxa] at g2
    revert g1 g2; cases x u0 <;> cases x w <;> simp
  -- G is invariant under the swap
  have hGeq : G (sw x) = G x := by
    simp only [hG]
    apply Finset.prod_congr rfl
    intro u hu
    have hlt : u < τ u := (Finset.mem_filter.mp hu).2
    by_cases h1 : u = u0
    · rw [h1, hτU, hsw_u0, hswV]
      by_cases h : x u0 = x (σ u0)
      · simp [h]
      · have h' : ¬ x (σ u0) = x u0 := fun e => h e.symm
        simp [h, h']
    by_cases h2 : u = (σ u0)
    · exfalso; rw [h2, ← hτU, hτ] at hlt
      rw [h2] at h1
      exact absurd (lt_trans hlt (by rw [← hτU] at hu0; exact hu0)) (by
        rw [hτU]; exact lt_irrefl _)
    have h3 : τ u ≠ u0 := by
      intro h; apply h2; rw [← hτ u, h, hτU]
    have h4 : τ u ≠ (σ u0) := by
      intro h; apply h1; rw [← hτ u, h, ← hτU, hτ]
    rw [hsw_o x u h1 h2, hsw_o x (τ u) h3 h4]
  have e1 := hfac x
  have e2 := hfac (sw x)
  rw [hRsw, hsw_u0, hswV, hDG, hGeq, ← hDG, e1] at e2
  have hBB' : B u0 (x u0) (x (σ u0)) = B u0 (x (σ u0)) (x u0) := mul_right_cancel₀ hRne e2
  rw [hxa] at hBB'
  revert hBB'; cases x u0 <;> simp <;> intro h <;> exact h.symm
