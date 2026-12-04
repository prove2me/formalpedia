-- Prove2me | solution 1 for DelayedGLCB.eq_35_36
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:52:44.80667+00:00
-- url     : https://prove2.me/submissions/3302de1b-1eb7-4fd1-8645-51adabfe1b18

import Mathlib
import Definitions.hex_1f.hex_04.Def_DelayedGLCB_DUCB

open DelayedGLCB

namespace DelayedGLCBAux

open Matrix

theorem sym {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) : Rᵀ = R := by
  have h := hR.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem mulVec_eq_vecMul {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef)
    (x : Fin d → ℝ) : R *ᵥ x = x ᵥ* R := by
  have h := Matrix.mulVec_transpose R x
  rwa [sym R hR] at h

theorem outer_mulVec {d : ℕ} (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec]
  simp

theorem cross {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ) :
    x ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (R *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← mulVec_eq_vecMul R hR, dotProduct_comm]

theorem expand {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x v : Fin d → ℝ)
    (t : ℝ) :
    (v + t • x) ⬝ᵥ (R *ᵥ (v + t • x)) =
      v ⬝ᵥ (R *ᵥ v) + 2 * t * (v ⬝ᵥ (R *ᵥ x)) + t ^ 2 * (x ⬝ᵥ (R *ᵥ x)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    cross R hR x v]
  ring

theorem nonneg_qf {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (y : Fin d → ℝ) :
    0 ≤ y ⬝ᵥ (R *ᵥ y) := by
  have h := hR.posSemidef.dotProduct_mulVec_nonneg y
  simpa using h

theorem a_pos {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) : 0 < x ⬝ᵥ (R *ᵥ x) := by
  have h := hR.dotProduct_mulVec_pos hx
  simpa using h

theorem cs {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) (v : Fin d → ℝ) :
    (v ⬝ᵥ (R *ᵥ x)) ^ 2 ≤ (v ⬝ᵥ (R *ᵥ v)) * (x ⬝ᵥ (R *ᵥ x)) := by
  have ha := a_pos R hR x hx
  have h := nonneg_qf R hR (v + (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) • x)
  rw [expand R hR] at h
  have e : v ⬝ᵥ (R *ᵥ v) + 2 * (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) * (v ⬝ᵥ (R *ᵥ x)) +
      (-(v ⬝ᵥ (R *ᵥ x)) / (x ⬝ᵥ (R *ᵥ x))) ^ 2 * (x ⬝ᵥ (R *ᵥ x)) =
      v ⬝ᵥ (R *ᵥ v) - (v ⬝ᵥ (R *ᵥ x)) ^ 2 / (x ⬝ᵥ (R *ᵥ x)) := by
    field_simp
    ring
  rw [e] at h
  exact (div_le_iff₀ ha).mp (by linarith)

theorem cs_inv {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (hV : V.PosDef) (a b : Fin d → ℝ) :
    |a ⬝ᵥ b| ≤ wnorm V⁻¹ a * wnorm V b := by
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have h0a : 0 ≤ a ⬝ᵥ (V⁻¹ *ᵥ a) := nonneg_qf V⁻¹ hV.inv a
  have h0b : 0 ≤ b ⬝ᵥ (V *ᵥ b) := nonneg_qf V hV b
  unfold wnorm
  rw [← Real.sqrt_mul h0a]
  apply Real.abs_le_sqrt
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h := cs V hV b hb (V⁻¹ *ᵥ a)
    have e1 : (V⁻¹ *ᵥ a) ⬝ᵥ (V *ᵥ b) = a ⬝ᵥ b := by
      rw [← cross V hV b (V⁻¹ *ᵥ a), Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec, dotProduct_comm]
    have e2 : (V⁻¹ *ᵥ a) ⬝ᵥ (V *ᵥ (V⁻¹ *ᵥ a)) = a ⬝ᵥ (V⁻¹ *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, dotProduct_comm]
    rw [e1, e2] at h
    exact h

theorem acts_stable {Ω : Type*} {d K : ℕ} (A : DUCB d K) (E : Env Ω d K) (ω : Ω) :
    ∀ n s, s ≤ n → actsUpTo A E ω n s = action A E ω s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    obtain rfl : s = 0 := Nat.le_zero.mp hs
    rfl
  | succ n ih =>
    intro s hs
    rcases Nat.lt_or_ge n s with h | h
    · obtain rfl : s = n + 1 := le_antisymm hs h
      rfl
    · have e : actsUpTo A E ω (n + 1) s = actsUpTo A E ω n s := by
        show (if s ≤ n then actsUpTo A E ω n s else _) = _
        rw [if_pos h]
      rw [e, ih s h]

theorem data_eq {Ω : Type*} {d K : ℕ} (A : DUCB d K) (E : Env Ω d K) (ω : Ω) (n : ℕ) :
    dataOf E ω (actsUpTo A E ω n) (n + 1) = dataOf E ω (action A E ω) (n + 1) := by
  funext i
  have hs : (completeSet E.D ω (n + 1)).orderEmbOfFin rfl i ∈ completeSet E.D ω (n + 1) :=
    Finset.orderEmbOfFin_mem _ _ i
  have hlt : (completeSet E.D ω (n + 1)).orderEmbOfFin rfl i ≤ n := by
    have h2 : (completeSet E.D ω (n + 1)).orderEmbOfFin rfl i ∈ Finset.Ico 1 (n + 1) :=
      (Finset.mem_filter.mp (show _ ∈ (Finset.Ico 1 (n + 1)).filter _ from hs)).1
    have := (Finset.mem_Ico.mp h2).2
    omega
  have hact := acts_stable A E ω n _ hlt
  unfold dataOf featOf
  simp only [hact]

theorem V_eq {Ω : Type*} {d K : ℕ} (A : DUCB d K) (E : Env Ω d K) (ω : Ω) (n : ℕ) :
    Vmat (featOf E ω (actsUpTo A E ω n)) (n + 1) = V A E ω (n + 1) := by
  unfold V Vmat
  refine Finset.sum_congr rfl fun s hs => ?_
  have hlt : s ≤ n := by have := (Finset.mem_Ico.mp hs).2; omega
  unfold featOf X
  rw [acts_stable A E ω n s hlt]

theorem ucb_eq {Ω : Type*} {d K : ℕ} (A : DUCB d K) (E : Env Ω d K) (ω : Ω) (n : ℕ) (a : Fin K) :
    ucbIndex A E ω (actsUpTo A E ω n) (n + 1) a =
      E.x (n + 1) ω a ⬝ᵥ thetaHat A E ω (n + 1) +
        betaAt A E ω (n + 1) * wnorm (V A E ω (n + 1))⁻¹ (E.x (n + 1) ω a) := by
  unfold ucbIndex thetaHat thetaOf
  rw [V_eq, data_eq]

theorem action_eq {Ω : Type*} {d K : ℕ} (A : DUCB d K) (E : Env Ω d K) (ω : Ω) (n : ℕ)
    (h : A.τ < n + 1) :
    action A E ω (n + 1) = A.tie (ucbIndex A E ω (actsUpTo A E ω n) (n + 1)) := by
  show (if n + 1 ≤ n then actsUpTo A E ω n (n + 1) else
    stepOf A E ω (actsUpTo A E ω n) (n + 1)) = _
  rw [if_neg (by omega)]
  unfold stepOf
  rw [if_neg (by omega)]

end DelayedGLCBAux

namespace DelayedGLCB
open Matrix
end DelayedGLCB

open Matrix in
theorem solution {Ω : Type*} {d K : ℕ} (A : DUCB d K) (E : Env Ω d K) (ω : Ω) (θstar : Fin d → ℝ)
    (hA : IsArgmaxSelector A.tie) (t : ℕ) (ht : A.τ < t) (hV : (V A E ω t).PosDef) (b : Fin K) :
    (E.x t ω b ⬝ᵥ θstar - X A E ω t ⬝ᵥ θstar =
        (E.x t ω b - X A E ω t) ⬝ᵥ thetaHat A E ω t -
          (E.x t ω b - X A E ω t) ⬝ᵥ (thetaHat A E ω t - θstar)) ∧
      E.x t ω b ⬝ᵥ θstar - X A E ω t ⬝ᵥ θstar ≤
        betaAt A E ω t * (wnorm (V A E ω t)⁻¹ (X A E ω t) - wnorm (V A E ω t)⁻¹ (E.x t ω b)) +
          wnorm (V A E ω t)⁻¹ (E.x t ω b - X A E ω t) *
            wnorm (V A E ω t) (thetaHat A E ω t - θstar) := by
  open DelayedGLCBAux in
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  have hact := action_eq A E ω n ht
  have htie := hA (ucbIndex A E ω (actsUpTo A E ω n) (n + 1)) b
  rw [← hact, ucb_eq, ucb_eq] at htie
  have hX : X A E ω (n + 1) = E.x (n + 1) ω (action A E ω (n + 1)) := rfl
  rw [← hX] at htie
  have hcs := cs_inv (V A E ω (n + 1)) hV (E.x (n + 1) ω b - X A E ω (n + 1))
    (thetaHat A E ω (n + 1) - θstar)
  have hsplit : E.x (n + 1) ω b ⬝ᵥ θstar - X A E ω (n + 1) ⬝ᵥ θstar =
      (E.x (n + 1) ω b - X A E ω (n + 1)) ⬝ᵥ thetaHat A E ω (n + 1) -
        (E.x (n + 1) ω b - X A E ω (n + 1)) ⬝ᵥ (thetaHat A E ω (n + 1) - θstar) := by
    simp only [sub_dotProduct, dotProduct_sub]
    ring
  refine ⟨hsplit, ?_⟩
  have habs := neg_abs_le ((E.x (n + 1) ω b - X A E ω (n + 1)) ⬝ᵥ
    (thetaHat A E ω (n + 1) - θstar))
  have h2 : (E.x (n + 1) ω b - X A E ω (n + 1)) ⬝ᵥ thetaHat A E ω (n + 1) =
      E.x (n + 1) ω b ⬝ᵥ thetaHat A E ω (n + 1) - X A E ω (n + 1) ⬝ᵥ thetaHat A E ω (n + 1) :=
    sub_dotProduct _ _ _
  rw [hsplit, h2]
  linarith
