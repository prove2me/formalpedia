-- Prove2me | solution 1 for GlobalTheory.relIndex_conj_eq_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:17:26.267857+00:00
-- url     : https://prove2.me/submissions/5963328c-0cf0-4250-b976-280edc4b587b

import Mathlib.GroupTheory.Commensurable
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped Pointwise

set_option autoImplicit false

theorem solution : ∀ (A : Type) [Group A] (K : Subgroup A) (g : A) (n : ℕ), 0 < n →
    (K.map (MulAut.conj g).toMonoidHom).relIndex K ≠ 0 →
    K.relIndex (K.map (MulAut.conj g).toMonoidHom) ≠ 0 →
    (K.map (MulAut.conj (g ^ n)).toMonoidHom).relIndex K =
      K.relIndex (K.map (MulAut.conj (g ^ n)).toMonoidHom) →
    (K.map (MulAut.conj g).toMonoidHom).relIndex K =
      K.relIndex (K.map (MulAut.conj g).toMonoidHom) := by
  intro A inst K g n hn hleft hright hpow
  let r : Subgroup A → Subgroup A → ℚ := fun H J => (H.relIndex J : ℚ) / (J.relIndex H : ℚ)
  have common (H J D : Subgroup A) (hDH : D ≤ H) (hDJ : D ≤ J)
      (hD0 : D.relIndex H ≠ 0) :
      r H J = (D.relIndex J : ℚ) / (D.relIndex H : ℚ) := by
    have hDI : D ≤ H ⊓ J := le_inf hDH hDJ
    have hH := Subgroup.relIndex_mul_relIndex D (H ⊓ J) H hDI inf_le_left
    have hJ := Subgroup.relIndex_mul_relIndex D (H ⊓ J) J hDI inf_le_right
    have ht0 : D.relIndex (H ⊓ J) ≠ 0 := by
      intro ht
      apply hD0
      rw [← hH, ht, zero_mul]
    rw [Subgroup.inf_relIndex_left] at hH
    rw [Subgroup.inf_relIndex_right] at hJ
    dsimp [r]
    rw [← hJ, ← hH, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr ht0)]
  have cocycle (H J L : Subgroup A) (hHJ : Subgroup.Commensurable H J)
      (hJL : Subgroup.Commensurable J L) : r H L = r H J * r J L := by
    let D : Subgroup A := H ⊓ J ⊓ L
    have hHL := hHJ.trans hJL
    have hDH : D ≤ H := inf_le_left.trans inf_le_left
    have hDJ : D ≤ J := inf_le_left.trans inf_le_right
    have hDL : D ≤ L := inf_le_right
    have hD0H : D.relIndex H ≠ 0 :=
      Subgroup.relIndex_inf_ne_zero
        (Subgroup.relIndex_inf_ne_zero (by simp) hHJ.2) hHL.2
    have hD0J : D.relIndex J ≠ 0 :=
      Subgroup.relIndex_inf_ne_zero
        (Subgroup.relIndex_inf_ne_zero hHJ.1 (by simp)) hJL.2
    rw [common H L D hDH hDL hD0H,
      common H J D hDH hDJ hD0H, common J L D hDJ hDL hD0J]
    field_simp [Nat.cast_ne_zero.mpr hD0H, Nat.cast_ne_zero.mpr hD0J]
  let a : ConjAct A := ConjAct.toConjAct g
  have ha : Subgroup.Commensurable (a • K) K := ⟨hleft, hright⟩
  have hmem : a ∈ Subgroup.Commensurable.commensurator' K := ha
  have hp (m : ℕ) : Subgroup.Commensurable ((a ^ m) • K) K :=
    (Subgroup.Commensurable.commensurator' K).pow_mem hmem m
  have invariant (b : ConjAct A) (H J : Subgroup A) :
      r (b • H) (b • J) = r H J := by
    dsimp [r]
    rw [Subgroup.relIndex_pointwise_smul, Subgroup.relIndex_pointwise_smul]
  have rp (m : ℕ) : r ((a ^ m) • K) K = (r (a • K) K) ^ m := by
    induction m with
    | zero => simp [r]
    | succ m ih =>
      calc
        r ((a ^ (m + 1)) • K) K = r (a • ((a ^ m) • K)) K := by
          rw [pow_succ', mul_smul]
        _ = r (a • ((a ^ m) • K)) (a • K) * r (a • K) K :=
          cocycle _ _ _ ((hp m).conj a) ha
        _ = (r (a • K) K) ^ (m + 1) := by rw [invariant, ih, pow_succ]
  have hpone : r ((a ^ n) • K) K = 1 := by
    change (((a ^ n) • K).relIndex K : ℚ) / (K.relIndex ((a ^ n) • K) : ℚ) = 1
    change ((a ^ n) • K).relIndex K = K.relIndex ((a ^ n) • K) at hpow
    rw [hpow]
    exact div_self (Nat.cast_ne_zero.mpr (hp n).2)
  have hone : r (a • K) K = 1 := by
    apply (pow_eq_one_iff_of_nonneg (by dsimp [r]; positivity) (Nat.ne_of_gt hn)).mp
    rw [← rp, hpone]
  have heq : ((a • K).relIndex K : ℚ) = (K.relIndex (a • K) : ℚ) :=
    (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr ha.2)).mp hone
  exact_mod_cast heq
