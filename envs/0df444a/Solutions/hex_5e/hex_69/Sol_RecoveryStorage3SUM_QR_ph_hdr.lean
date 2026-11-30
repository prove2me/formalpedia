-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.ph_hdr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:59:14.754938+00:00
-- url     : https://prove2.me/submissions/8b952eb7-1751-4e12-be69-ed98d75359dd

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RS3_QR1H

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR RecoveryStorage3SUM.FN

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

theorem P_eq : (2 : ℤ) ^ X.w = 2 * 2 ^ (X.w - 1) ∨ X.w = 0 := by
  rcases Nat.eq_zero_or_pos X.w with h | h
  · exact Or.inr h
  · left; rw [← pow_succ']; congr 1; omega

theorem Z0_e (k : ℕ) : X.Z0.e k = (X.m0 (k : ℤ)).toInt := rfl
theorem Z0_a : X.Z0.a = fun _ _ => 0 := by
  funext t k; simp [QCtx.Z0, zOf, St.init]

theorem qm_cells {w : ℕ} (hw : 0 < w) (ws : List ℤ) (mP : ℤ → BitVec w) (hS : StoredAs ws mP)
    (q : List ℤ) :
    (∀ a < ws.length, queryMemory w mP q ((a : ℤ) + 1) = iv w (ws.getD a 0)) ∧
      ∀ k : ℕ, queryMemory w mP q ((ws.length : ℤ) + 1 + k) = iv w (q.getD k 0) := by
  obtain ⟨h0, hc⟩ := hS
  have hL : storedLength mP = ws.length * w := h0
  have hW : storedWords w (storedLength mP) = ws.length := by
    rw [hL]; unfold storedWords
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.succ_mul]; omega
  constructor
  · intro a ha
    unfold queryMemory
    rw [if_neg (by omega), if_neg (by omega), if_pos (by rw [hW]; omega)]
    have ht : ((a : ℤ) + 1).toNat - 1 = a := by omega
    rw [ht, hc a ha]
    have hlt : (BitVec.ofInt w (ws.getD a 0)).toNat < 2 ^ (storedLength mP - a * w) := by
      refine lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) ?_)
      rw [hL]
      have : (a + 1) * w ≤ ws.length * w := Nat.mul_le_mul_right _ ha
      rw [Nat.succ_mul] at this
      omega
    rw [Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · intro k
    unfold queryMemory
    rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [hW]; omega), hW]
    have ht : ((ws.length : ℤ) + 1 + k).toNat - 1 - ws.length = k := by omega
    rw [ht]

theorem Z0_stored (hS : X.S.OK) (a : ℕ) (ha : a < X.W) :
    X.Z0.e (a + 1) = (iv X.w (X.ws.getD a 0)).toInt := by
  have hw : 0 < X.w := by have := w_ge X hS; omega
  rw [Z0_e]; push_cast
  exact congrArg BitVec.toInt ((qm_cells hw X.ws X.mP X.hsto X.qi).1 a ha)

theorem Z0_query (hS : X.S.OK) (k : ℕ) :
    X.Z0.e (X.W + 1 + k) = (iv X.w (X.qi.getD k 0)).toInt := by
  have hw : 0 < X.w := by have := w_ge X hS; omega
  rw [Z0_e]; push_cast
  exact congrArg BitVec.toInt ((qm_cells hw X.ws X.mP X.hsto X.qi).2 k)

theorem as'_le : X.as'.length ≤ X.n := by
  have h := (X.hq.as'_nodup.subperm X.hq.as'_subset).length_le
  rw [X.hleg.as_length] at h; exact h

theorem bs'_le : X.bs'.length ≤ X.n := by
  have h := (X.hq.bs'_nodup.subperm X.hq.bs'_subset).length_le
  rw [X.hleg.bs_length] at h; exact h

theorem small_toInt (hS : X.S.OK) (x : ℤ) (h0 : -((X.S.q + 1) * (X.n + 2) * 1024 : ℕ) ≤ x)
    (h1 : x ≤ ((X.S.q + 1) * (X.n + 2) * 1024 : ℕ) - 1) : (iv X.w x).toInt = x := by
  have hq := qn_bd X hS
  have hq' : (((X.S.q + 1) * (X.n + 2) * 1024 : ℕ) : ℤ) ≤ 2 ^ (X.w - 1) := by exact_mod_cast hq
  exact toInt_iv' (by have := w_ge X hS; omega) (by linarith) (by linarith)

theorem ws_tag : X.ws.getD 0 0 = modeTag X.st ∧ 1 ≤ X.W := by
  unfold QCtx.W QCtx.ws
  rcases X.st with _ | _ | ⟨Rl, runs, dr⟩ <;>
    simp [RecoveryStorage3SUM.Variant.storedWords, modeTag]

theorem ws_n (h : modeTag X.st ≠ 1) : X.ws.getD 1 0 = X.n ∧ 2 ≤ X.W := by
  have hn := X.hleg.as_length
  revert h
  unfold QCtx.W QCtx.ws
  rcases X.st with _ | _ | ⟨Rl, runs, dr⟩ <;>
    simp [RecoveryStorage3SUM.Variant.storedWords, modeTag, hn]

theorem ws_fail (h : modeTag X.st = 1) : X.W = 1 := by
  revert h
  unfold QCtx.W QCtx.ws
  rcases X.st with _ | _ | ⟨Rl, runs, dr⟩ <;>
    simp_all [RecoveryStorage3SUM.Variant.storedWords, modeTag]

theorem tag_range : 0 ≤ modeTag X.st ∧ modeTag X.st ≤ 2 := by
  rcases X.st with _ | _ | ⟨Rl, runs, dr⟩ <;> simp [modeTag]

theorem W_bd (hS : X.S.OK) : X.W * X.w < 2 ^ X.w ∧ X.W + 3 < 2 ^ (X.w - 1) := by
  have h1 : X.W * X.w < 2 ^ X.w := by
    have := X.hsto.1; rw [← QCtx.ws.eq_def, ← QCtx.W.eq_def] at this
    rw [← this]; exact BitVec.isLt _
  refine ⟨h1, ?_⟩
  have hw := w_ge X hS
  have e : 2 ^ X.w = 2 * 2 ^ (X.w - 1) := by rw [← pow_succ']; congr 1; omega
  have h64 : 2 ^ 6 ≤ 2 ^ (X.w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : X.W * 128 ≤ X.W * X.w := Nat.mul_le_mul_left _ hw
  omega

end base

theorem zudiv {E : Env} {w : ℕ} (x y z : Fin NV) (Z : ZS) (r : ℕ)
    (hr : (iv w (Z.v y)).toNat / (iv w (Z.v z)).toNat = r) (hrw : r < 2 ^ w) {P : ZS → Prop}
    (hP : P (Z.setv x r)) : ZRuns E w (.udiv x y z) Z 1 P := by
  intro c
  refine ⟨1, _, c, HExec.udiv x y z (Z.emb w) c, ⟨rfl, Z.setv x r, ?_, hP⟩, le_rfl⟩
  rw [ZS.emb_setv]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv]
  show (iv w (Z.v y)).toNat / (iv w (Z.v z)).toNat = (iv w r).toNat
  rw [hr, toNat_iv (by positivity) (by exact_mod_cast hrw)]; simp

def hdrPre : HS := seqs [.setc 23 1, .eget 24 23, .setc 25 1, .sub 15 24 25, .setc 25 2,
  .sub 16 24 25, .mul 26 15 15, .setc 25 1, .sub 26 26 25]
def nfPre : HS := seqs [.setc 23 2, .eget 0 23, .setc 27 1, .setc 28 0, .setc 25 3,
  .sub 29 27 0, .sub 29 29 25]
def lgBody : HS := seqs [.add 27 27 27, .setc 25 1, .add 28 28 25, .setc 25 3, .sub 29 27 0,
  .sub 29 29 25]
def nfPost (b : ℕ) : HS := seqs [.setc 30 b, .mul 30 30 28, .setc 23 0, .eget 31 23]
def hdrNF (b : ℕ) : HS := .seq nfPre (.seq (.loop 29 lgBody) (.seq (nfPost b) (.udiv 1 31 30)))
def hdrPost : HS := seqs [.setc 25 1, .add 2 1 25, .eget 3 2, .add 23 2 25, .eget 4 23,
  .setc 25 2, .add 23 2 25, .eget 5 23]
def hdrHS (b : ℕ) : HS := .seq hdrPre (.seq (.ite 26 (.setc 1 1) (hdrNF b)) hdrPost)

theorem cC_small : cC 0 ≤ 12 ∧ cC 1 ≤ 12 ∧ cC 2 ≤ 12 ∧ cC 3 ≤ 12 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

section main
variable (X : QCtx)

theorem Pz (hS : X.S.OK) : (((X.S.q + 1) * (X.n + 2) * 1024 : ℕ) : ℤ) ≤ 2 ^ (X.w - 1) := by
  exact_mod_cast qn_bd X hS

theorem P1024 (hS : X.S.OK) : (1024 : ℤ) + 1024 * X.n ≤ 2 ^ (X.w - 1) := by
  have := Pz X hS; push_cast at this; nlinarith

theorem pre_runs (hS : X.S.OK) (E : Env) :
    ZRuns E X.w hdrPre X.Z0 (zcost hdrPre) (fun Y => Y.e = X.Z0.e ∧ Y.a = X.Z0.a ∧
      Y.v 15 = modeTag X.st - 1 ∧ Y.v 16 = modeTag X.st - 2 ∧
      Y.v 26 = (modeTag X.st - 1) * (modeTag X.st - 1) - 1) := by
  have hP := P1024 X hS
  have ht := ws_tag X
  have h1 : X.Z0.e 1 = modeTag X.st := by
    have := Z0_stored X hS 0 ht.2
    rw [ht.1] at this; rw [this]
    have := tag_range X
    exact small_toInt X hS _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  refine zsl_runs hdrPre X.Z0 ?_ ?_
  · simp [hdrPre, seqs, zok, zsl]; linarith
  · simp [hdrPre, seqs, zsl, h1]

/-- State after the middle part. -/
def Q1 (Y : ZS) : Prop := Y.e = X.Z0.e ∧ Y.a = X.Z0.a ∧ Y.v 15 = modeTag X.st - 1 ∧
  Y.v 16 = modeTag X.st - 2 ∧ Y.v 1 = X.W ∧ (modeTag X.st ≠ 1 → Y.v 0 = X.n)

def LInv (Y : ZS) : Prop := Y.e = X.Z0.e ∧ Y.a = X.Z0.a ∧ Y.v 15 = modeTag X.st - 1 ∧
  Y.v 16 = modeTag X.st - 2 ∧ Y.v 0 = X.n ∧ ∃ k : ℕ, Y.v 27 = 2 ^ k ∧ Y.v 28 = k ∧
    (2 : ℤ) ^ k ≤ 2 * ((X.n : ℤ) + 2) ∧ Y.v 29 = 2 ^ k - X.n - 3

theorem loop_runs (hS : X.S.OK) (E : Env) (Y : ZS) (hY : LInv X Y) :
    ZRuns E X.w (.loop 29 lgBody) Y (X.lgn * (zcost lgBody + 5) + 5)
      (fun Y' => LInv X Y' ∧ Y'.v 28 = X.lgn) := by
  have hP := P1024 X hS
  have hL := n_lt_lgn X
  have hk0 : ∀ Y, LInv X Y → (Y.v 28).toNat ≤ X.lgn := by
    rintro Y ⟨-, -, -, -, -, k, -, h28, hk, -⟩
    rw [h28, Int.toNat_natCast]
    have : 2 ^ k ≤ 2 * (X.n + 2) := by exact_mod_cast hk
    have : 2 ^ k < 2 ^ (X.lgn + 1) := by rw [pow_succ]; omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)
  have H := zwhile (E := E) (w := X.w) 29 lgBody (LInv X) (fun Y => X.lgn - (Y.v 28).toNat)
    (zcost lgBody)
    (by
      rintro Y ⟨-, -, -, -, -, k, -, -, hk, h29⟩
      rw [h29]
      have : (0 : ℤ) < 2 ^ k := by positivity
      exact small_toInt X hS _ (by push_cast; nlinarith) (by push_cast; nlinarith))
    (by
      rintro Y ⟨he, ha, h15, h16, h0, k, h27, h28, hk, h29⟩ hneg
      refine zsl_runs lgBody Y (by simp [lgBody, seqs, zok]) ?_
      have hlt : 2 ^ k ≤ X.n + 2 := by
        have : (2 : ℤ) ^ k ≤ X.n + 2 := by linarith
        exact_mod_cast this
      have hkl : k < X.lgn := by
        have : 2 ^ k < 2 ^ X.lgn := by omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
      refine ⟨⟨by simp [lgBody, seqs, zsl, he], by simp [lgBody, seqs, zsl, ha],
        by simp [lgBody, seqs, zsl, h15], by simp [lgBody, seqs, zsl, h16],
        by simp [lgBody, seqs, zsl, h0], k + 1, by simp [lgBody, seqs, zsl, h27, pow_succ]; ring,
        by simp [lgBody, seqs, zsl, h28], by rw [pow_succ]; linarith,
        by simp [lgBody, seqs, zsl, h27, h0, pow_succ]; ring⟩, ?_⟩
      simp only [lgBody, seqs, zsl, ZS.setv_v]
      simp [h28]; omega)
    Y hY
  refine H.mono ?_ ?_
  · have := hk0 Y hY
    have h2 : X.lgn - (Y.v 28).toNat ≤ X.lgn := Nat.sub_le _ _
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) _
  · rintro Y' ⟨hI, hn⟩
    refine ⟨hI, ?_⟩
    obtain ⟨-, -, -, -, -, k, h27, h28, hk, h29⟩ := hI
    rw [h28]
    have h1 : X.n + 2 < 2 ^ k := by
      have : (X.n : ℤ) + 2 < 2 ^ k := by rw [h29] at hn; linarith
      exact_mod_cast this
    have h2 : 2 ^ k ≤ 2 * (X.n + 2) := by exact_mod_cast hk
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1
      · exact h
    have : Nat.log 2 (X.n + 2) = k - 1 := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
        omega
      · rw [show k - 1 + 1 = k by omega]; exact h1
    unfold QCtx.lgn; rw [this]; push_cast; omega

theorem nf_runs (hS : X.S.OK) (E : Env) (Z1 : ZS) (he : Z1.e = X.Z0.e) (ha : Z1.a = X.Z0.a)
    (h15 : Z1.v 15 = modeTag X.st - 1) (h16 : Z1.v 16 = modeTag X.st - 2)
    (htag : modeTag X.st ≠ 1) :
    ZRuns E X.w (hdrNF X.S.b) Z1
      (zcost nfPre + (X.lgn * (zcost lgBody + 5) + 5 + (zcost (nfPost X.S.b) + 1))) (Q1 X) := by
  have hP := P1024 X hS
  have hwn := ws_n X htag
  have hn2 : X.Z0.e 2 = X.n := by
    have := Z0_stored X hS 1 (by omega)
    rw [hwn.1] at this; rw [this]
    exact small_toInt X hS _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  refine ZRuns.seq (zsl_runs nfPre Z1 (by simp [nfPre, seqs, zok, zsl] <;> linarith)
    (P := LInv X) ?_) (fun Z2 h2 => ZRuns.seq (loop_runs X hS E Z2 h2) (fun Z3 h3 => ?_))
  · refine ⟨by simp [nfPre, seqs, zsl, he], by simp [nfPre, seqs, zsl, ha],
      by simp [nfPre, seqs, zsl, h15], by simp [nfPre, seqs, zsl, h16],
      by simp [nfPre, seqs, zsl, he, hn2], 0, by simp [nfPre, seqs, zsl], by simp [nfPre, seqs, zsl],
      by push_cast; linarith, by simp [nfPre, seqs, zsl, he, hn2]⟩
  obtain ⟨⟨he3, ha3, h153, h163, h03, -⟩, h283⟩ := h3
  have hw := w_ge X hS
  have hWb := W_bd X hS
  have hWlt : X.W < 2 ^ X.w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right X.W (show 0 < X.w by omega)) hWb.1
  refine ZRuns.seq (zsl_runs (nfPost X.S.b) Z3 (by simp [nfPost, seqs, zok, zsl] <;> linarith)
    (P := fun Z4 => Z4 = zsl (nfPost X.S.b) Z3) rfl) (fun Z4 h4 => ?_)
  subst h4
  refine zudiv 1 31 30 _ X.W ?_ ?_ ?_
  · have e31 : (zsl (nfPost X.S.b) Z3).v 31 = X.Z0.e 0 := by simp [nfPost, seqs, zsl, he3]
    have e30 : (zsl (nfPost X.S.b) Z3).v 30 = (X.w : ℤ) := by
      simp [nfPost, seqs, zsl, h283, w_eq]
    rw [e31, e30, Z0_e, iv_toInt]
    have hm : X.m0 ((0 : ℕ) : ℤ) = X.mP 0 := by simp [QCtx.m0, queryMemory]
    rw [hm, X.hsto.1, toNat_iv (by positivity) (by
      have : X.w < 2 ^ X.w := Nat.lt_two_pow_self
      exact_mod_cast this)]
    simp only [Int.toNat_natCast]
    rw [← QCtx.ws.eq_def, ← QCtx.W.eq_def]
    exact Nat.mul_div_cancel _ (lt_of_lt_of_le (by norm_num) hw)
  · exact hWlt
  · refine ⟨by simp [nfPost, seqs, zsl, he3], by simp [nfPost, seqs, zsl, ha3],
      by simp [nfPost, seqs, zsl, h153], by simp [nfPost, seqs, zsl, h163], by simp,
      fun _ => by simp [nfPost, seqs, zsl, h03]⟩

theorem post_runs (hS : X.S.OK) (E : Env) (Y : ZS) (hY : Q1 X Y) :
    ZRuns E X.w hdrPost Y (zcost hdrPost) (Hdr X) := by
  obtain ⟨he, ha, h15, h16, h1, h0⟩ := hY
  have hWb := W_bd X hS
  have hW3 : (X.W : ℤ) + 3 < 2 ^ (X.w - 1) := by exact_mod_cast hWb.2
  have hP := Pz X hS
  have hq := X.hq.cs_length
  have hA := as'_le X
  have hB := bs'_le X
  have q0 := Z0_query X hS 0
  have q1 := Z0_query X hS 1
  have q2 := Z0_query X hS 2
  simp only [QCtx.qi, queryInput, List.getD_cons_zero, List.getD_cons_succ] at q0 q1 q2
  have hqn : X.cs.length ≤ (X.S.q + 1) * (X.n + 2) := by nlinarith
  rw [small_toInt X hS _ (by push_cast; nlinarith) (by push_cast; nlinarith)] at q0 q1 q2
  simp only [add_zero] at q0
  have hr := tag_range X
  have hw := w_ge X hS
  have h1024 : (1024 : ℤ) ≤ 2 ^ (X.w - 1) := by have := P1024 X hS; push_cast at this; linarith
  refine zsl_runs hdrPost Y ?_ ?_
  · simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zok, zsl, h1]
    refine ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩, by positivity, by linarith⟩
  · refine ⟨by simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, he], by simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, ha],
      by simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, h1], by simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, h1], ?_, ?_, ?_,
      by simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, h15], by simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, h16], ?_, ?_,
      fun h => by simp [hdrPost, seqs, vN, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, h0 h]⟩
    · simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, h1, he]
      exact q0
    · simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, h1, he]
      have : ((X.W : ℤ) + 1 + 1).toNat = X.W + 1 + 1 := by omega
      rw [this, q1]
    · simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, h1, he]
      have : ((X.W : ℤ) + 1 + 2).toNat = X.W + 1 + 2 := by omega
      rw [this, q2]
    · simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, h15]
      exact bmod_id (by omega) (by linarith) (by linarith)
    · simp [hdrPost, seqs, vW, vQB, vNA, vNB, vNC, vVB, vVF, zsl, h16]
      exact bmod_id (by omega) (by linarith) (by linarith)

theorem cost_le (b : ℕ) (l kp : ℕ) :
    zcost hdrPre + (max (cC 1) (zcost nfPre + (l * (zcost lgBody + 5) + 5 + (zcost (nfPost b) + 1)))
      + 5 + zcost hdrPost) ≤ (200 + cC b) * (l + kp + 1) := by
  obtain ⟨c0, c1, c2, c3⟩ := cC_small
  have e1 : zcost hdrPre ≤ 60 := by simp [zcost, hdrPre, seqs]; omega
  have e2 : zcost nfPre ≤ 60 := by simp [zcost, nfPre, seqs]; omega
  have e3 : zcost lgBody ≤ 35 := by simp [zcost, lgBody, seqs]; omega
  have e4 : zcost (nfPost b) ≤ cC b + 20 := by simp [zcost, nfPost, seqs]; omega
  have e5 : zcost hdrPost ≤ 40 := by simp [zcost, hdrPost, seqs]; omega
  have e6 : l * (zcost lgBody + 5) ≤ l * 40 := Nat.mul_le_mul_left _ (by omega)
  have hm : max (cC 1) (zcost nfPre + (l * (zcost lgBody + 5) + 5 + (zcost (nfPost b) + 1))) ≤
      12 + (zcost nfPre + (l * (zcost lgBody + 5) + 5 + (zcost (nfPost b) + 1))) :=
    max_le (by omega) (by omega)
  have : (200 + cC b) * (l + kp + 1) = 200 * l + 200 * kp + 200 + cC b * (l + kp + 1) := by ring
  have : cC b ≤ cC b * (l + kp + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem hdr_spec (hS : X.S.OK) (E : Env) :
    ZRuns E X.w (hdrHS X.S.b) X.Z0 ((200 + cC X.S.b) * shHdr X) (Hdr X) := by
  have hP := P1024 X hS
  have hr := tag_range X
  refine (ZRuns.seq (pre_runs X hS E) (fun Z1 h1 => ZRuns.seq (ZRuns.ite ?_
    (fun hneg => zsl_runs (.setc 1 1) Z1 trivial ?_)
    (fun hnn => nf_runs X hS E Z1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 ?_))
    (fun Z2 h2 => post_runs X hS E Z2 h2))).mono (cost_le X.S.b X.lgn X.kp) (fun _ h => h)
  · rw [h1.2.2.2.2]
    exact small_toInt X hS _ (by push_cast; nlinarith) (by push_cast; nlinarith)
  · obtain ⟨he, ha, h15, h16, h26⟩ := h1
    have ht : modeTag X.st = 1 := by
      rw [h26] at hneg
      have : modeTag X.st = 0 ∨ modeTag X.st = 1 ∨ modeTag X.st = 2 := by omega
      rcases this with h | h | h
      · rw [h] at hneg; norm_num at hneg
      · exact h
      · rw [h] at hneg; norm_num at hneg
    refine ⟨by simp [zsl, he], by simp [zsl, ha], by simp [zsl, h15], by simp [zsl, h16],
      by simp [zsl, ws_fail X ht], fun h => absurd ht h⟩
  · intro ht
    rw [h1.2.2.2.2, ht] at hnn
    norm_num at hnn

end main

end RS3_QR1H

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR RS3_QR1H in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ E : Env, ZRuns E X.w ph X.Z0 (k₀ * shHdr X) (Hdr X) := by
  refine ⟨hdrHS S.b, by simp [hdrHS, hdrPre, hdrNF, nfPre, lgBody, nfPost, hdrPost, seqs,
    HS.CoinFree], by simp [hdrHS, hdrPre, hdrNF, nfPre, lgBody, nfPost, hdrPost, seqs,
    HS.EvalFree], 200 + cC S.b, ?_⟩
  rintro X rfl E
  exact hdr_spec X hS E
