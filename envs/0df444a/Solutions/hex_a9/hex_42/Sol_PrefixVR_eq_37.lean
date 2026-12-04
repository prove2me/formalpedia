-- Prove2me | solution 1 for PrefixVR.eq_37
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:05:09.872491+00:00
-- url     : https://prove2.me/submissions/34dac18e-9b76-4cc3-85d9-252d30367e60

import Mathlib
import Definitions.hex_da.hex_82.Def_PrefixVR_Variation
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

theorem step_x {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (t τ j : ℕ) (i : Fin n) (st : State d)
    (l : List (Fin n × EuclideanSpace ℝ (Fin d))) :
    ((step (logOracle g) η t τ j i st).run l).1.x = st.x - η • st.v := by
  unfold step
  dsimp only
  by_cases h1 : cyclePos n t = 1 <;> by_cases h2 : cyclePos n t < n <;>
    (first | simp only [eq_true h1, ↓reduceIte] | simp only [eq_false h1, ↓reduceIte]) <;>
    (first | simp only [eq_true h2, ↓reduceIte] | simp only [eq_false h2, ↓reduceIte]) <;>
    rfl

theorem step_v {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (t τ j : ℕ) (i : Fin n) (st : State d)
    (l : List (Fin n × EuclideanSpace ℝ (Fin d))) (h2 : cyclePos n t < n) :
    ((step (logOracle g) η t τ j i st).run l).1.v =
      st.v + (g i (st.x - η • st.v) - g i st.x) := by
  unfold step
  dsimp only
  by_cases h1 : cyclePos n t = 1 <;>
    (first | simp only [eq_true h1, ↓reduceIte] | simp only [eq_false h1, ↓reduceIte]) <;>
    simp only [eq_true h2, ↓reduceIte] <;>
    rfl

theorem S_congr {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (τ : ℕ) (D D' : ℕ → ℕ × Fin n) (k : ℕ)
    (h : ∀ k' < k, D k' = D' k') : S g η x₁ τ D k = S g η x₁ τ D' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [S_succ, S_succ, ih (fun k' hk' => h k' (Nat.lt_succ_of_lt hk')), h k (Nat.lt_succ_self k)]

def sh {n T : ℕ} [NeZero n] (k₀ : Fin T) (c : Fin n) (ω : Sample n T) : Sample n T :=
  (ω.1, Function.update ω.2 k₀ ((ω.2 k₀).1, (ω.2 k₀).2 + c))

theorem sh_sh {n T : ℕ} [NeZero n] (k₀ : Fin T) (c : Fin n) (ω : Sample n T) :
    sh k₀ (-c) (sh k₀ c ω) = ω := by
  obtain ⟨a, f⟩ := ω
  simp only [sh]
  congr 1
  funext k'
  by_cases h : k' = k₀
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem sum_sh {n T : ℕ} [NeZero n] (k₀ : Fin T) (c : Fin n) (G : Sample n T → ℝ) :
    ∑ ω, G (sh k₀ c ω) = ∑ ω, G ω := by
  have hinj : Function.Injective (sh (n := n) k₀ c) :=
    Function.LeftInverse.injective (g := sh k₀ (-c)) (sh_sh k₀ c)
  exact Function.Bijective.sum_comp (Finite.injective_iff_bijective.mp hinj) G

theorem draw_sh_ne {n T : ℕ} [NeZero n] (k₀ : Fin T) (c : Fin n) (ω : Sample n T) (k : ℕ)
    (hk : k ≠ k₀.val) : drawSeq (sh k₀ c ω) k = drawSeq ω k := by
  unfold drawSeq
  by_cases h : k < T
  · have hne : (⟨k, h⟩ : Fin T) ≠ k₀ := fun e => hk (congrArg Fin.val e)
    simp only [dif_pos h, sh, Function.update_of_ne hne]
  · simp only [dif_neg h]

theorem draw_sh_eq {n T : ℕ} [NeZero n] (k₀ : Fin T) (c : Fin n) (ω : Sample n T) :
    (drawSeq (sh k₀ c ω) k₀.val).2 = (drawSeq ω k₀.val).2 + c := by
  unfold drawSeq
  simp only [dif_pos k₀.isLt, sh, Fin.eta, Function.update_self]

theorem sum_sq_add {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : E)
    (B : Fin n → E) (hB : ∑ j, B j = 0) :
    ∑ j, ‖A + B j‖ ^ 2 = n * ‖A‖ ^ 2 + ∑ j, ‖B j‖ ^ 2 := by
  simp only [norm_add_sq_real]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hB, inner_zero_right]
  ring

theorem pure_bound {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (hvar : Variation g δ) (x v x' : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ∑ c : Fin n, ‖v + (g (i + c) x' - g (i + c) x) - gradAvg g x'‖ ^ 2 ≤
      n * (‖v - gradAvg g x‖ ^ 2 + δ ^ 2 * ‖x' - x‖ ^ 2) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnpos : (0 : ℝ) < n := by positivity
  have h1 := Equiv.sum_comp (Equiv.addLeft i)
    (fun j => ‖v + (g j x' - g j x) - gradAvg g x'‖ ^ 2)
  simp only [Equiv.coe_addLeft] at h1
  rw [h1]
  have e : ∀ j, v + (g j x' - g j x) - gradAvg g x' =
      (v - gradAvg g x) + (g j x' - g j x - gradAvg g x' + gradAvg g x) := by
    intro j; abel
  simp only [e]
  have hs : ∀ y, (n : ℕ) • gradAvg g y = ∑ i, g i y := by
    intro y
    unfold gradAvg
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hB : ∑ j, (g j x' - g j x - gradAvg g x' + gradAvg g x) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hs]
    abel
  rw [sum_sq_add _ _ hB]
  have hv := mul_le_mul_of_nonneg_left (hvar x' x) hnpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul] at hv
  nlinarith

theorem key {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (hvar : Variation g δ) (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (T k : ℕ) (hk : k < T)
    (hr : cyclePos n (k + 1) < n) (ω : Sample n T) :
    ∑ c : Fin n, ‖vIter g η x₁ (sh ⟨k, hk⟩ c ω) (k + 1 + 1) -
        gradAvg g (xIter g η x₁ (sh ⟨k, hk⟩ c ω) (k + 1 + 1))‖ ^ 2 ≤
      n * (‖vIter g η x₁ ω (k + 1) - gradAvg g (xIter g η x₁ ω (k + 1))‖ ^ 2 +
        δ ^ 2 * ‖xIter g η x₁ ω (k + 1 + 1) - xIter g η x₁ ω (k + 1)‖ ^ 2) := by
  have hst : ∀ c, S g η x₁ (tau (sh ⟨k, hk⟩ c ω)) (drawSeq (sh ⟨k, hk⟩ c ω)) k =
      S g η x₁ (tau ω) (drawSeq ω) k := by
    intro c
    exact S_congr g η x₁ (tau ω) _ _ k (fun k' hk' => draw_sh_ne ⟨k, hk⟩ c ω k' (by
      show k' ≠ k
      omega))
  have fx : ∀ ω' : Sample n T, xIter g η x₁ ω' (k + 1 + 1) =
      (S g η x₁ (tau ω') (drawSeq ω') k).1.x - η • (S g η x₁ (tau ω') (drawSeq ω') k).1.v := by
    intro ω'
    show (S g η x₁ (tau ω') (drawSeq ω') (k + 1)).1.x = _
    rw [S_succ, step_x]
  have fv : ∀ ω' : Sample n T, vIter g η x₁ ω' (k + 1 + 1) =
      (S g η x₁ (tau ω') (drawSeq ω') k).1.v +
        (g (drawSeq ω' k).2 ((S g η x₁ (tau ω') (drawSeq ω') k).1.x -
            η • (S g η x₁ (tau ω') (drawSeq ω') k).1.v) -
          g (drawSeq ω' k).2 (S g η x₁ (tau ω') (drawSeq ω') k).1.x) := by
    intro ω'
    show (S g η x₁ (tau ω') (drawSeq ω') (k + 1)).1.v = _
    rw [S_succ, step_v _ _ _ _ _ _ _ _ hr]
  have hx0 : xIter g η x₁ ω (k + 1) = (S g η x₁ (tau ω) (drawSeq ω) k).1.x := rfl
  have hv0 : vIter g η x₁ ω (k + 1) = (S g η x₁ (tau ω) (drawSeq ω) k).1.v := rfl
  have hd : ∀ c, (drawSeq (sh ⟨k, hk⟩ c ω) k).2 = (drawSeq ω k).2 + c :=
    fun c => draw_sh_eq ⟨k, hk⟩ c ω
  simp only [fx, fv, hst, hd, hx0, hv0]
  exact pure_bound g δ hvar _ _ _ _

end PrefixVRAux

theorem solution {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (hvar : Variation g δ) (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∀ t : ℕ, 1 ≤ t → t ≤ T → cyclePos n t < n →
      expect (fun ω : Sample n T =>
        ‖vIter g η x₁ ω (t + 1) - gradAvg g (xIter g η x₁ ω (t + 1))‖ ^ 2) ≤
      expect (fun ω : Sample n T => ‖vIter g η x₁ ω t - gradAvg g (xIter g η x₁ ω t)‖ ^ 2) +
        δ ^ 2 * moveEnergy g η x₁ T t := by
  open PrefixVRAux in
  intro t ht1 htT hr
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk : k < T := by omega
  have hnpos : (0 : ℝ) < n := by
    have := NeZero.ne n
    positivity
  unfold moveEnergy
  rw [if_pos ht1]
  unfold expect
  have h1 : (n : ℝ) * ∑ ω : Sample n T, ‖vIter g η x₁ ω (k + 1 + 1) -
      gradAvg g (xIter g η x₁ ω (k + 1 + 1))‖ ^ 2 =
      ∑ ω : Sample n T, ∑ c : Fin n, ‖vIter g η x₁ (sh ⟨k, hk⟩ c ω) (k + 1 + 1) -
        gradAvg g (xIter g η x₁ (sh ⟨k, hk⟩ c ω) (k + 1 + 1))‖ ^ 2 := by
    rw [Finset.sum_comm]
    have := fun c : Fin n => sum_sh ⟨k, hk⟩ c (fun ω : Sample n T =>
      ‖vIter g η x₁ ω (k + 1 + 1) - gradAvg g (xIter g η x₁ ω (k + 1 + 1))‖ ^ 2)
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 := Finset.sum_le_sum (fun (ω : Sample n T) (_ : ω ∈ Finset.univ) =>
    key g δ hvar η x₁ T k hk hr ω)
  rw [← h1, ← Finset.mul_sum] at h2
  have h3 := le_of_mul_le_mul_left h2 hnpos
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  have hN : (0 : ℝ) ≤ (Fintype.card (Sample n T) : ℝ)⁻¹ := by positivity
  calc _ ≤ (Fintype.card (Sample n T) : ℝ)⁻¹ * _ := mul_le_mul_of_nonneg_left h3 hN
    _ = _ := by ring
