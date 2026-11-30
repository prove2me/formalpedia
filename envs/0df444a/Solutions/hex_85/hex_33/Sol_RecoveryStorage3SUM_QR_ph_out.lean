-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.ph_out
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:06:21.024622+00:00
-- url     : https://prove2.me/submissions/60e81fb5-e94f-43ef-a4e2-5c10a6b8fdc5

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RS3_QR1O

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR RecoveryStorage3SUM.FN
open Classical

section base
variable (X : QCtx)

theorem w_eq : X.w = X.S.b * X.lgn := rfl

theorem lgn_pos : 1 ≤ X.lgn := by unfold QCtx.lgn; omega

theorem n_lt_lgn : X.n + 2 < 2 ^ X.lgn := Nat.lt_pow_succ_log_self (by norm_num) _

theorem w_big (hS : X.S.OK) :
    16 * (X.S.kp + Nat.log 2 X.S.H + Nat.log 2 (X.S.q + 1) + 8) * X.lgn ≤ X.w := by
  have hb := hS.2.2.2.2.2.2.2.2
  unfold b0 at hb
  rw [w_eq]; exact Nat.mul_le_mul_right _ (by omega)

theorem w_ge (hS : X.S.OK) : 128 ≤ X.w := by
  have h := w_big X hS; have := lgn_pos X
  have : 16 * (X.S.kp + Nat.log 2 X.S.H + Nat.log 2 (X.S.q + 1) + 8) ≥ 128 := by omega
  nlinarith

theorem qn_bd (hS : X.S.OK) : (X.S.q + 1) * (X.n + 2) * 1024 ≤ 2 ^ (X.w - 1) := by
  have h1 := n_lt_lgn X
  have h2 : X.S.q + 1 < 2 ^ (Nat.log 2 (X.S.q + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hw := w_big X hS; have hl := lgn_pos X
  have e1 : Nat.log 2 (X.S.q + 1) ≤ Nat.log 2 (X.S.q + 1) * X.lgn := Nat.le_mul_of_pos_right _ hl
  have e : Nat.log 2 (X.S.q + 1) + 1 + X.lgn + 10 ≤ X.w - 1 := by
    have : 16 * (X.S.kp + Nat.log 2 X.S.H + Nat.log 2 (X.S.q + 1) + 8) * X.lgn =
      16 * (X.S.kp * X.lgn) + 16 * (Nat.log 2 X.S.H * X.lgn) +
        16 * (Nat.log 2 (X.S.q + 1) * X.lgn) + 128 * X.lgn := by ring
    omega
  calc (X.S.q + 1) * (X.n + 2) * 1024 ≤ 2 ^ (Nat.log 2 (X.S.q + 1) + 1) * 2 ^ X.lgn * 2 ^ 10 := by
        gcongr; omega
    _ = 2 ^ (Nat.log 2 (X.S.q + 1) + 1 + X.lgn + 10) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (X.w - 1) := Nat.pow_le_pow_right (by norm_num) e

end base

def oBody : HS := seqs [.aget 26 3 23, .mul 28 27 26, .add 27 27 26, .sub 27 27 28, .add 29 23 25,
  .eset 29 26]
def oPost : HS := seqs [.setc 29 0, .eset 29 27]
def outHS : HS := .seq (.setc 27 0) (.seq (forLoop 23 5 24 25 oBody) oPost)

section main
variable (X : QCtx)

noncomputable def ansV (i : ℕ) : ℤ := if X.ans (X.cs.getD i 0) then 1 else 0

def OI (A : Fin NA → ℕ → ℤ) (k : ℕ) (Z : ZS) : Prop :=
  Z.a = A ∧ (∀ i < k, Z.e (i + 1) = ansV X i) ∧
    Z.v 27 = if ∃ i < k, X.ans (X.cs.getD i 0) then 1 else 0

theorem any_iff : X.cs.any X.ans = true ↔ ∃ i < X.cs.length, X.ans (X.cs.getD i 0) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hac⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    refine ⟨i, hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simpa using hac
  · rintro ⟨i, hi, h⟩
    refine ⟨_, ?_, h⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi

theorem out_spec (hS : X.S.OK) (E : Env) (Z : ZS) (hR : AnsRdy X Z) :
    ZRuns E X.w outHS Z (100 * shOut X) (OutOK X) := by
  obtain ⟨hnc, ha⟩ := hR
  have hP := qn_bd X hS
  have hq := X.hq.cs_length
  have hcs : X.cs.length * 32 + 200 ≤ 2 ^ (X.w - 1) := by
    have : X.cs.length ≤ (X.S.q + 1) * (X.n + 2) := le_trans hq (Nat.mul_le_mul (by omega) (by omega))
    have : 1 ≤ (X.S.q + 1) * (X.n + 2) := Nat.mul_pos (by omega) (by omega)
    omega
  have hcsz : (X.cs.length : ℤ) * 32 + 200 ≤ 2 ^ (X.w - 1) := by exact_mod_cast hcs
  have hN : (X.cs.length : ℤ) < 2 ^ (X.w - 1) := by linarith
  have H := zfor (E := E) (w := X.w) 23 5 24 25 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) oBody X.cs.length (zcost oBody) hN (OI X Z.a)
    (by
      rintro k Y x u hx ⟨h1, h2, h3⟩
      have : (27 : Fin NV) ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
      exact ⟨h1, h2, by simp [this, h3]⟩)
    (by
      rintro k hk Y ⟨h1, h2, h3⟩ h23 h25 h5
      have hk' : (k : ℤ) * 32 + 200 ≤ 2 ^ (X.w - 1) := by
        have : (k : ℤ) < X.cs.length := by exact_mod_cast hk
        linarith
      have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
      have hW : Win X.w k := by
        unfold Win
        have : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ ((2 ^ (X.w - 1) : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      have hx : Y.a 3 k = ansV X k := by rw [h1, ha k hk]; rfl
      have hxk : ((k : ℤ) + 1).toNat = k + 1 := by omega
      refine zsl_runs oBody Y ?_ ?_
      · simp only [oBody, seqs, zok, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, Fin.isValue,
          h23, h25, Int.toNat_natCast]
        exact ⟨⟨hk0, by linarith, hW⟩, True.intro, True.intro, True.intro, True.intro,
          ⟨by linarith, by linarith⟩, True.intro⟩
      · refine ⟨⟨by simp [oBody, seqs, zsl, h1], fun i hi => ?_, ?_⟩, by simp [oBody, seqs, zsl],
          by simp [oBody, seqs, zsl], by simp [oBody, seqs, zsl]⟩
        · simp only [oBody, seqs, zsl, ZS.setv_v, ZS.setv_e, ZS.setv_a, ZS.sete_v, ZS.sete_e, ZS.sete_a, Fin.reduceEq, if_true,
            if_false, Fin.isValue, h23, h25, Int.toNat_natCast, hxk, hx]
          by_cases hik : i = k
          · subst hik; simp
          · rw [if_neg (by omega)]; exact h2 i (by omega)
        · simp only [oBody, seqs, zsl, ZS.setv_v, ZS.setv_e, ZS.setv_a, ZS.sete_v, ZS.sete_e, ZS.sete_a, Fin.reduceEq, if_true,
            if_false, Fin.isValue, h23, h25, Int.toNat_natCast, hxk, hx, h3]
          unfold ansV
          by_cases hf : ∃ i < k, X.ans (X.cs.getD i 0) = true
          · have hf' : ∃ i < k + 1, X.ans (X.cs.getD i 0) = true :=
              let ⟨i, hi, h⟩ := hf; ⟨i, by omega, h⟩
            rw [if_pos hf, if_pos hf']; split_ifs <;> ring
          · by_cases ht : X.ans (X.cs.getD k 0) = true
            · have hf' : ∃ i < k + 1, X.ans (X.cs.getD i 0) = true := ⟨k, by omega, ht⟩
              rw [if_neg hf, if_pos hf', if_pos ht]; ring
            · have hf' : ¬ ∃ i < k + 1, X.ans (X.cs.getD i 0) = true := by
                rintro ⟨i, hi, h⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
                · exact hf ⟨i, h', h⟩
                · subst h'; exact ht h
              rw [if_neg hf, if_neg hf', if_neg ht]; ring)
  unfold outHS
  refine (ZRuns.seq (zsl_runs (.setc 27 0) Z True.intro (P := fun Y => OI X Z.a 0 Y ∧
    Y.v 5 = X.cs.length) ?_) (fun Y hY => ZRuns.seq (H Y hY.1 hY.2) (fun Y2 h2 =>
    zsl_runs oPost Y2 (by simp [oPost, seqs, zok, zsl] <;> linarith) ?_))).mono ?_ (fun _ h => h)
  · refine ⟨⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by simp [zsl]⟩, ?_⟩
    simp only [zsl, ZS.setv_v, Fin.reduceEq, if_false, Fin.isValue]; exact hnc
  · obtain ⟨⟨-, h2e, h27⟩, -⟩ := h2
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [oPost, seqs, zsl, ZS.setv_v, ZS.setv_e, ZS.sete_v, ZS.sete_e, ZS.sete_a, Fin.reduceEq, if_true, if_false,
        Fin.isValue]
      simp only [Int.toNat_zero, if_true, h27]
      by_cases hf : X.cs.any X.ans = true
      · rw [if_pos hf, if_pos ((any_iff X).1 hf)]
      · rw [if_neg hf, if_neg (fun h => hf ((any_iff X).2 h))]
    · simp only [oPost, seqs, zsl, ZS.setv_v, ZS.setv_e, ZS.sete_v, ZS.sete_e, ZS.sete_a, Fin.reduceEq, if_true, if_false,
        Fin.isValue, Int.toNat_zero]
      rw [if_neg (by omega)]; exact h2e i hi
  · have e1 : zcost oBody ≤ 40 := by have := cA_le 3; simp [zcost, oBody, seqs]; omega
    have e2 : zcost oPost ≤ 10 := by simp [zcost, oPost, seqs, cC_0]
    have e3 : zcost (.setc 27 0) ≤ 10 := by simp [zcost, cC_0]
    have : X.cs.length * (zcost oBody + 7) ≤ X.cs.length * 47 := Nat.mul_le_mul_left _ (by omega)
    unfold shOut
    omega

end main

end RS3_QR1O

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR RS3_QR1O in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Z : ZS), AnsRdy X Z →
      ZRuns E X.w ph Z (k₀ * shOut X) (OutOK X) := by
  refine ⟨outHS, by simp [outHS, oBody, oPost, forLoop, seqs, HS.CoinFree],
    by simp [outHS, oBody, oPost, forLoop, seqs, HS.EvalFree], 100, ?_⟩
  rintro X rfl E Z hR
  exact out_spec X hS E Z hR
