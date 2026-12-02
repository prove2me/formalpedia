-- Prove2me | solution 1 for SignSymRat.Hierarchy.rhoSK_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:15:26.182996+00:00
-- url     : https://prove2.me/submissions/f6e16e63-b6e8-45da-8376-d0dfafc1f2ae

import Definitions.hex_d5.hex_b2.Def_SignSymRat_Hierarchy_SparseQM
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.EReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MvPolynomial SemialgebraicSDP.Psatz SignSymRat.Hierarchy
open scoped Matrix

private def monLift {n s t : ℕ} (hst : s ≤ t) (a : Mon n s) : Mon n t :=
  ⟨fun i => ⟨(a.1 i : ℕ), lt_of_lt_of_le (a.1 i).isLt (Nat.succ_le_succ hst)⟩,
    by simpa using a.property.trans hst⟩

@[simp] private theorem monLift_toFinsupp {n s t : ℕ} (hst : s ≤ t) (a : Mon n s) :
    (monLift hst a).toFinsupp = a.toFinsupp := rfl

@[simp] private theorem monLift_monVec {n s t : ℕ} (hst : s ≤ t) (a : Mon n s) :
    monVec n t (monLift hst a) = monVec n s a := rfl

private theorem extend_gram {n s t : ℕ} (hst : s ≤ t)
    (A : Finset (Fin n →₀ ℕ)) (G : Matrix (Mon n s) (Mon n s) ℝ)
    (hG : InPattern A G) :
    ∃ Q : Matrix (Mon n t) (Mon n t) ℝ,
      InPattern A Q ∧ gramPoly Q = gramPoly G := by
  classical
  let E : Matrix (Mon n t) (Mon n s) ℝ :=
    fun a x => if a = monLift hst x then 1 else 0
  let Q := E * G * Eᴴ
  have hentry : ∀ a b, Q a b =
      ∑ x, ∑ y, (if a = monLift hst x then (1 : ℝ) else 0) * G x y *
        (if b = monLift hst y then (1 : ℝ) else 0) := by
    intro a b
    change (∑ y, (∑ x, E a x * G x y) * star (E b y)) = _
    simp only [E, star_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
  refine ⟨Q, ⟨hG.1.mul_mul_conjTranspose_same E, ?_⟩, ?_⟩
  · intro a b hab
    rw [hentry]
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    by_cases hax : a = monLift hst x
    · by_cases hby : b = monLift hst y
      · subst a
        subst b
        have hxy : x.toFinsupp + y.toFinsupp ∉ symClosure A := by simpa using hab
        simp [hG.2 x y hxy]
      · simp [hby]
    · simp [hax]
  · have hterm : ∀ a b x y,
        monVec n t a *
          C ((if a = monLift hst x then (1 : ℝ) else 0) * G x y *
            (if b = monLift hst y then (1 : ℝ) else 0)) * monVec n t b =
          if a = monLift hst x then
            if b = monLift hst y then monVec n t a * C (G x y) * monVec n t b else 0
          else 0 := by
      intro a b x y
      by_cases ha : a = monLift hst x <;> by_cases hb : b = monLift hst y <;> simp [ha, hb]
    unfold gramPoly
    simp_rw [hentry, map_sum, Finset.mul_sum, Finset.sum_mul, hterm]
    conv_lhs =>
      arg 2
      ext a
      rw [Finset.sum_comm]
      arg 2
      ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext x
      rw [Finset.sum_comm]
    simp

private theorem sparseQM_mono {n m : ℕ}
    (g : Fin m → MvPolynomial (Fin n) ℝ) (A : Finset (Fin n →₀ ℕ))
    {k l : ℕ} (hkl : k ≤ l) : sparseQM g A k ⊆ sparseQM g A l := by
  classical
  rintro f ⟨G0, G, hG0, hG, hf⟩
  obtain ⟨Q0, hQ0, he0⟩ := extend_gram hkl A G0 hG0
  have hExt : ∀ j : Fin m, ∃ Q : Matrix (Mon n (l - halfDeg (g j)))
      (Mon n (l - halfDeg (g j))) ℝ,
      InPattern A Q ∧ gramPoly Q = gramPoly (G j) := by
    intro j
    exact extend_gram (Nat.sub_le_sub_right hkl _) A (G j) (hG j)
  choose Q hQ he using hExt
  refine ⟨Q0, Q, hQ0, hQ, ?_⟩
  rw [he0]
  simp_rw [he]
  exact hf

theorem solution {n m N : ℕ} (P : SRFO n m N) [NeZero N] :
    ∀ k : ℕ, P.dmin ≤ k → P.rhoSK k ≤ P.rhoSK (k + 1) := by
  classical
  intro k hk
  unfold SRFO.rhoSK
  apply sSup_le_sSup
  rintro z ⟨c, ⟨h, hh⟩, rfl⟩
  refine ⟨c, ⟨h, ?_⟩, rfl⟩
  refine ⟨sparseQM_mono P.g (P.Aset 0) (Nat.le_succ k) hh.1, ?_⟩
  intro i hi
  obtain ⟨hmem, hsupp, hdeg⟩ := hh.2 i hi
  refine ⟨sparseQM_mono P.g (P.Aset i) (Nat.le_succ k) hmem, hsupp, ?_⟩
  exact hdeg.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.le_succ k)) _)
