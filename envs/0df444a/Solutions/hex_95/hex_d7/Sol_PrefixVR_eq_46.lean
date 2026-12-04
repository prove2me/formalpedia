-- Prove2me | solution 1 for PrefixVR.eq_46
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:00:21.646483+00:00
-- url     : https://prove2.me/submissions/0efec149-190c-4fef-9c18-7fab62797dff

import Mathlib
import Definitions.hex_86.hex_96.Def_PrefixVR_step
import Definitions.hex_e3.hex_59.Def_PrefixVR_Sample
import Definitions.hex_fc.hex_ca.Def_PrefixVR_run

open PrefixVR

namespace PrefixVRAux

noncomputable def S {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (τ : ℕ) (D : ℕ → ℕ × Fin n) (k : ℕ) :
    State d × List (Fin n × EuclideanSpace ℝ (Fin d)) :=
  (runUpTo (logOracle g) η x₁ τ D k).run []

theorem S_succ {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (τ : ℕ) (D : ℕ → ℕ × Fin n) (k : ℕ) :
    S g η x₁ τ D (k + 1) =
      (step (logOracle g) η (k + 1) τ (D k).1 (D k).2 (S g η x₁ τ D k).1).run
        (S g η x₁ τ D k).2 := rfl

theorem S_zero {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (τ : ℕ) (D : ℕ → ℕ × Fin n) :
    S g η x₁ τ D 0 = S g η x₁ 0 D 0 ∧ (S g η x₁ τ D 0).1.xout = x₁ ∧
      (S g η x₁ τ D 0).1.x = x₁ := ⟨rfl, rfl, rfl⟩

theorem step_tau {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (t τ j : ℕ) (i : Fin n) (st st' : State d)
    (l : List (Fin n × EuclideanSpace ℝ (Fin d)))
    (hx : st.x = st'.x) (hv : st.v = st'.v) (hh : st.h = st'.h) :
    ((step (logOracle g) η t τ j i st).run l).1.x =
        ((step (logOracle g) η t 0 j i st').run l).1.x ∧
      ((step (logOracle g) η t τ j i st).run l).1.v =
        ((step (logOracle g) η t 0 j i st').run l).1.v ∧
      ((step (logOracle g) η t τ j i st).run l).1.h =
        ((step (logOracle g) η t 0 j i st').run l).1.h ∧
      ((step (logOracle g) η t τ j i st).run l).2 =
        ((step (logOracle g) η t 0 j i st').run l).2 ∧
      ((step (logOracle g) η t τ j i st).run l).1.xout = if t = τ then st.x else st.xout := by
  obtain ⟨x, v, h, xo⟩ := st
  obtain ⟨x', v', h', xo'⟩ := st'
  simp only at hx hv hh
  subst hx hv hh
  unfold step
  dsimp only
  by_cases h1 : cyclePos n t = 1 <;> by_cases h2 : cyclePos n t < n <;>
    by_cases h3 : t = τ <;> by_cases h4 : t = 0 <;>
    (first | simp only [eq_true h1, ↓reduceIte] | simp only [eq_false h1, ↓reduceIte]) <;>
    (first | simp only [eq_true h2, ↓reduceIte] | simp only [eq_false h2, ↓reduceIte]) <;>
    (first | simp only [eq_true h3, ↓reduceIte] | simp only [eq_false h3, ↓reduceIte]) <;>
    (first | simp only [eq_true h4, ↓reduceIte] | simp only [eq_false h4, ↓reduceIte]) <;>
    (repeat' constructor)

theorem inv {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (τ : ℕ) (D : ℕ → ℕ × Fin n) (k : ℕ) :
    (S g η x₁ τ D k).1.x = (S g η x₁ 0 D k).1.x ∧
      (S g η x₁ τ D k).1.v = (S g η x₁ 0 D k).1.v ∧
      (S g η x₁ τ D k).1.h = (S g η x₁ 0 D k).1.h ∧
      (S g η x₁ τ D k).2 = (S g η x₁ 0 D k).2 ∧
      (S g η x₁ τ D k).1.xout =
        if 1 ≤ τ ∧ τ ≤ k then (S g η x₁ 0 D (τ - 1)).1.x else x₁ := by
  induction k with
  | zero =>
    obtain ⟨h0, h1, -⟩ := S_zero g η x₁ τ D
    refine ⟨by rw [h0], by rw [h0], by rw [h0], by rw [h0], ?_⟩
    rw [h1, if_neg (by omega)]
  | succ k ih =>
    obtain ⟨ix, iv, ih', il, io⟩ := ih
    have key := step_tau g η (k + 1) τ (D k).1 (D k).2 (S g η x₁ τ D k).1 (S g η x₁ 0 D k).1
      (S g η x₁ τ D k).2 ix iv ih'
    rw [S_succ g η x₁ τ, S_succ g η x₁ 0, ← il]
    obtain ⟨k1, k2, k3, k4, k5⟩ := key
    refine ⟨k1, k2, k3, k4, ?_⟩
    rw [k5]
    by_cases hτ : k + 1 = τ
    · rw [if_pos hτ, if_pos (by omega), ix]
      subst hτ
      rfl
    · rw [if_neg hτ, io]
      by_cases hc : 1 ≤ τ ∧ τ ≤ k
      · rw [if_pos hc, if_pos (by omega)]
      · rw [if_neg hc, if_neg (by omega)]

theorem sum_shift (a : ℕ → ℝ) (T : ℕ) :
    ∑ i : Fin T, a (i.val + 1) = ∑ t ∈ Finset.Icc 1 T, a t := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_Icc_succ_top (by omega)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

end PrefixVRAux

theorem solution {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (T : ℕ) (hT : 1 ≤ T) (Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    expect (fun ω : Sample n T => Φ (output g η x₁ ω)) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        expect (fun ω : Sample n T => Φ (xIter g η x₁ ω t)) := by
  open PrefixVRAux in
  have hx : ∀ (ω : Sample n T) (t : ℕ), xIter g η x₁ ω t =
      (S g η x₁ 0 (drawSeq ((⟨0, hT⟩ : Fin T), ω.2)) (t - 1)).1.x := by
    intro ω t
    exact (inv g η x₁ (tau ω) (drawSeq ω) (t - 1)).1
  have ho : ∀ ω : Sample n T, output g η x₁ ω =
      (S g η x₁ 0 (drawSeq ((⟨0, hT⟩ : Fin T), ω.2)) (ω.1.val + 1 - 1)).1.x := by
    intro ω
    have h := (inv g η x₁ (tau ω) (drawSeq ω) T).2.2.2.2
    have hτ : 1 ≤ tau ω ∧ tau ω ≤ T := by
      have := ω.1.isLt
      unfold tau
      omega
    rw [if_pos hτ] at h
    exact h
  unfold expect
  simp only [hx, ho]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hs := sum_shift (fun t => ∑ f : ((k : Fin T) → Fin (jCard n (k.val + 1)) × Fin n),
    Φ (S g η x₁ 0 (drawSeq ((⟨0, hT⟩ : Fin T), f)) (t - 1)).1.x) T
  rw [hs, ← Finset.mul_sum, ← Finset.mul_sum]
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  field_simp
