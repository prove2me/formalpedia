-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:58:46.604447+00:00
-- url     : https://prove2.me/submissions/d604ad27-9120-4396-bc65-5d90520025e0

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RS3_QT_t0

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

theorem rootP_le_sq (n u v : ℕ) (hv : 0 < v) (huv : u ≤ 2 * v) :
    RecoveryStorage3SUM.Variant.rootP n u v ≤ (n + 2) ^ 2 := by
  unfold RecoveryStorage3SUM.Variant.rootP RecoveryStorage3SUM.Variant.iroot
  set r := Nat.findGreatest (fun r => r ^ v ≤ n ^ u) (n ^ u)
  have hr : r ^ v ≤ n ^ u :=
    Nat.findGreatest_spec (P := fun r => r ^ v ≤ n ^ u) (m := 0) (Nat.zero_le _)
      (by simp [Nat.pos_iff_ne_zero.mp hv])
  by_contra h
  push Not at h
  have h1 : ((n + 2) ^ 2) ^ v < r ^ v := Nat.pow_lt_pow_left h (by omega)
  have h2 : n ^ u ≤ (n + 2) ^ (2 * v) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) huv)
  rw [← pow_mul] at h1
  omega

theorem bnds (X : QCtx) (hS : X.S.OK) :
    (∀ k m, k < X.ub → m ≤ 4 * X.Rp → X.cell k m < 2 ^ (X.w - 1)) ∧
    X.Mx < 2 ^ (X.w - 1) ∧ (∀ k, k ≤ X.JJ + X.cs.length → Win X.w k) ∧
    X.n * X.n + 2 < 2 ^ (X.w - 1) ∧ X.Rp ≤ (2 ^ (Nat.log 2 (X.n + 2) + 1)) ^ 5 ∧ 8 ≤ X.w := by
  obtain ⟨hc, hac, -, -, -, -, -, -, hb⟩ := hS
  have hn : X.as.length = X.n := X.hleg.as_length
  set n := X.n with hn_def
  set L := Nat.log 2 (n + 2) + 1 with hL
  set E := 2 ^ L with hE
  have hEn : n + 2 < E := Nat.lt_pow_succ_log_self (by norm_num) _
  have hE2 : 2 ≤ E := by omega
  have hE1 : 1 ≤ E := by omega
  have hLE : L < E := Nat.lt_two_pow_self
  have hL1 : 1 ≤ L := by omega
  have hlgX : RecoveryStorage3SUM.Variant.lg X.as.length = L := by
    rw [hn]; rfl
  have hw : 2 ^ X.w = E ^ X.S.b := by
    show 2 ^ (X.S.b * L) = _
    rw [mul_comm, pow_mul]
  have hwL : X.w = X.S.b * L := rfl
  clear_value E L
  set γ := X.S.cfg.cJ + X.S.cfg.cK + Nat.log 2 (X.S.q + 1) + Nat.log 2 X.S.H + X.S.kp + 20 with hγ
  set T := E ^ γ with hT
  have hpow : ∀ a, a ≤ γ → E ^ a ≤ T := fun a ha => Nat.pow_le_pow_right hE1 ha
  have hc2 : ∀ c : ℕ, c < E ^ c := fun c =>
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hE2 c)
  have hJJ : X.JJ ≤ T := by
    show X.S.cfg.cJ * RecoveryStorage3SUM.Variant.lg X.as.length ≤ T
    rw [hlgX]
    calc X.S.cfg.cJ * L ≤ E ^ X.S.cfg.cJ * E ^ 1 :=
          Nat.mul_le_mul (hc2 _).le (by simpa using hLE.le)
      _ = E ^ (X.S.cfg.cJ + 1) := by rw [pow_add]
      _ ≤ T := hpow _ (by omega)
  have hKK : X.KK ≤ T := by
    show X.S.cfg.cK * RecoveryStorage3SUM.Variant.lg X.as.length ≤ T
    rw [hlgX]
    calc X.S.cfg.cK * L ≤ E ^ X.S.cfg.cK * E ^ 1 :=
          Nat.mul_le_mul (hc2 _).le (by simpa using hLE.le)
      _ = E ^ (X.S.cfg.cK + 1) := by rw [pow_add]
      _ ≤ T := hpow _ (by omega)
  have hsq : (n + 2) ^ 2 ≤ E ^ 2 := Nat.pow_le_pow_left hEn.le 2
  have hLL : X.LL ≤ T := by
    show 6 * (max 1 (RecoveryStorage3SUM.Variant.rootP X.as.length (X.S.cfg.c - 2 * X.S.cfg.a)
      (2 * X.S.cfg.c)) * RecoveryStorage3SUM.Variant.lg X.as.length ^ 2) ≤ T
    rw [hlgX, hn]
    have hr := rootP_le_sq n (X.S.cfg.c - 2 * X.S.cfg.a) (2 * X.S.cfg.c) (by omega) (by omega)
    have hm : max 1 (RecoveryStorage3SUM.Variant.rootP n (X.S.cfg.c - 2 * X.S.cfg.a)
        (2 * X.S.cfg.c)) ≤ E ^ 2 := by
      apply max_le _ (hr.trans hsq); exact Nat.one_le_pow _ _ (by omega)
    have h6 : 6 ≤ E ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hE2 3)
    have hL2 : L ^ 2 ≤ E ^ 2 := Nat.pow_le_pow_left hLE.le 2
    calc 6 * (max 1 _ * L ^ 2) ≤ E ^ 3 * (E ^ 2 * E ^ 2) :=
          Nat.mul_le_mul h6 (Nat.mul_le_mul hm hL2)
      _ = E ^ 7 := by rw [← pow_add, ← pow_add]
      _ ≤ T := hpow _ (by omega)
  have hRp : X.Rp ≤ E ^ 5 := by
    show RecoveryStorage3SUM.Variant.rootP X.as.length (3 * X.S.cfg.c + 2 * X.S.cfg.a)
      (2 * X.S.cfg.c) * RecoveryStorage3SUM.Variant.lg X.as.length ^ 3 ≤ E ^ 5
    rw [hlgX, hn]
    have hr := rootP_le_sq n (3 * X.S.cfg.c + 2 * X.S.cfg.a) (2 * X.S.cfg.c) (by omega) (by omega)
    calc _ ≤ E ^ 2 * E ^ 3 := Nat.mul_le_mul (hr.trans hsq) (Nat.pow_le_pow_left hLE.le 3)
      _ = E ^ 5 := by rw [← pow_add]
  have hRT : X.Rp ≤ T := le_trans hRp (hpow _ (by omega))
  have hnT : n + 2 ≤ T := le_trans hEn.le (by simpa using hpow 1 (by omega))
  have hq : X.S.q + 1 < E ^ (Nat.log 2 (X.S.q + 1) + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_left hE2 _)
  have hcs : X.cs.length ≤ T := by
    have h1 := X.hq.cs_length
    calc X.cs.length ≤ X.S.q * n := h1
      _ ≤ E ^ (Nat.log 2 (X.S.q + 1) + 1) * E ^ 1 :=
          Nat.mul_le_mul (by omega) (by simp; omega)
      _ = E ^ (Nat.log 2 (X.S.q + 1) + 2) := by rw [← pow_add]
      _ ≤ T := hpow _ (by omega)
  have hH : X.S.H < E ^ (Nat.log 2 X.S.H + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_left hE2 _)
  have hMx : X.Mx ≤ T := by
    show X.S.H * (n + 2) ^ X.S.kp ≤ T
    calc X.S.H * (n + 2) ^ X.S.kp ≤ E ^ (Nat.log 2 X.S.H + 1) * E ^ X.S.kp :=
          Nat.mul_le_mul hH.le (Nat.pow_le_pow_left hEn.le _)
      _ = E ^ (Nat.log 2 X.S.H + 1 + X.S.kp) := by rw [← pow_add]
      _ ≤ T := hpow _ (by omega)
  have hA' : X.as'.length ≤ n := by
    rw [← List.toFinset_card_of_nodup X.hq.as'_nodup, ← hn]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
    intro x hx; simp only [List.mem_toFinset] at hx ⊢; exact X.hq.as'_subset x hx
  have hB' : X.bs'.length ≤ n := by
    have hbn : X.bs.length = n := X.hleg.bs_length
    rw [← List.toFinset_card_of_nodup X.hq.bs'_nodup, ← hbn]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
    intro x hx; simp only [List.mem_toFinset] at hx ⊢; exact X.hq.bs'_subset x hx
  have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hbig : 1024 * T ^ 5 ≤ 2 ^ X.w := by
    have hb' : γ * 5 + 10 ≤ X.S.b := by
      unfold b0 at hb; omega
    rw [hw]
    calc 1024 * T ^ 5 ≤ E ^ 10 * T ^ 5 :=
          Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hE2 10))
      _ = E ^ (γ * 5 + 10) := by rw [pow_add, pow_mul, mul_comm]
      _ ≤ E ^ X.S.b := Nat.pow_le_pow_right hE1 hb'
  have hw8 : 8 ≤ X.w := by
    rw [hwL]
    have : 8 ≤ X.S.b := by unfold b0 at hb; omega
    exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have hwpow : 2 ^ X.w = 2 * 2 ^ (X.w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hWw : X.W * X.w < 2 ^ X.w := by
    have h0 := X.hsto.1
    have := (X.mP 0).isLt
    show X.ws.length * X.w < _
    unfold QCtx.ws; rw [← h0]; exact this
  have hW8 : 8 * X.W < 2 ^ X.w :=
    lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hw8) hWw
  have hub : X.ub ≤ 8 * T ^ 4 := by
    show 5 + X.JJ * (2 + X.cs.length * X.KK * X.LL) ≤ 8 * T ^ 4
    have h1 : X.cs.length * X.KK * X.LL ≤ T ^ 3 := by
      calc X.cs.length * X.KK * X.LL ≤ T * T * T := Nat.mul_le_mul (Nat.mul_le_mul hcs hKK) hLL
        _ = T ^ 3 := by ring
    have h2 : X.JJ * (2 + X.cs.length * X.KK * X.LL) ≤ T * (2 + T ^ 3) :=
      Nat.mul_le_mul hJJ (by omega)
    have h3 : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) _
    have h4 : 1 ≤ T ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h5 : T * (2 + T ^ 3) = 2 * T + T ^ 4 := by ring
    omega
  have h3 : T ≤ T ^ 5 := Nat.le_self_pow (by norm_num) _
  have h4 : T ^ 4 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  refine ⟨?_, by omega, ?_, ?_, hRp, hw8⟩
  · intro k m hk hm
    show X.W + 4 + X.as'.length + X.bs'.length + X.cs.length + k + X.ub * m < _
    have hm' : m ≤ 4 * T := by omega
    have h1 : X.ub * m ≤ 8 * T ^ 4 * (4 * T) := Nat.mul_le_mul hub hm'
    have h2 : 8 * T ^ 4 * (4 * T) = 32 * T ^ 5 := by ring
    omega
  · intro k hk
    unfold Win
    omega
  · have h1 : n * n ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
    have h2 : T * T ≤ T ^ 5 := by
      calc T * T = T ^ 2 := by ring
        _ ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
    omega

theorem p_mem (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) :
    Nat.Prime (runs j).1 ∧ X.Rp ≤ (runs j).1 ∧ (runs j).1 < 2 * X.Rp := by
  have hwf := X.hwf
  rw [hst] at hwf
  have h := hwf.2.2.2.2.1 j
  simp only [RecoveryStorage3SUM.Param.passingAttemptsP, Finset.mem_filter,
    RecoveryStorage3SUM.Param.attemptSpaceP, Finset.mem_product,
    RecoveryStorage3SUM.Param.primeSpaceP, Finset.mem_Ico] at h
  exact ⟨h.1.1.2, h.1.1.1.1, h.1.1.1.2⟩

theorem storedWords_eq (X : QCtx) (hw : 0 < X.w) :
    storedWords X.w (storedLength X.mP) = X.W := by
  have hL : storedLength X.mP = X.W * X.w := X.hsto.1
  rw [hL]; unfold storedWords
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  · rw [Nat.succ_mul]; omega

theorem z0e_query (X : QCtx) (hw : 0 < X.w) (j : ℕ) :
    X.Z0.e (X.W + 1 + j) = (iv X.w (X.qi.getD j 0)).toInt := by
  show (X.m0 ((X.W + 1 + j : ℕ) : ℤ)).toInt = _
  congr 1
  have hW := storedWords_eq X hw
  unfold QCtx.m0 queryMemory
  push_cast
  rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [hW]; omega), hW]
  have ht : ((X.W : ℤ) + 1 + j).toNat - 1 - X.W = j := by omega
  rw [ht]

theorem qi_cs (X : QCtx) (i : ℕ) :
    X.qi.getD (3 + X.as'.length + X.bs'.length + i) 0 = X.cs.getD i 0 := by
  unfold QCtx.qi queryInput
  rw [show 3 + X.as'.length + X.bs'.length + i = (X.as'.length + X.bs'.length + i) + 1 + 1 + 1 by
    omega]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  congr 2; omega

theorem tg0_lt (X : QCtx) {j i : ℕ} (hj : j < X.JJ) (hi : i < X.cs.length) :
    tg0 X j i + X.KK * X.LL < X.ub := by
  unfold tg0 QCtx.gRun QCtx.ub
  have h1 : i * X.KK * X.LL + X.KK * X.LL ≤ X.cs.length * X.KK * X.LL := by
    have : (i + 1) * X.KK * X.LL ≤ X.cs.length * X.KK * X.LL :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)
    rw [Nat.succ_mul, Nat.add_mul] at this; exact this
  have : j * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
      X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

/-! ## Code -/

abbrev vI0 : Fin NV := 40
abbrev vCV0 : Fin NV := 41
abbrev vON0 : Fin NV := 42
abbrev vX0 : Fin NV := 43
abbrev vT0 : Fin NV := 44
abbrev vLG0 : Fin NV := 45
abbrev vO5 : Fin NV := 46
abbrev vC0 : Fin NV := 47
abbrev vTW : Fin NV := 48

def getP : HS := .aget vP aPR vJ
def lgPre : HS := seqs [.setc vTW 2, .setc vT0 2, .add vX0 vP vP, .add vX0 vX0 vT0, .setc vLG0 0,
  .setc vO5 1, .setc vT0 0, .sub vC0 vT0 vX0]
def lgBody : HS := seqs [.udiv vX0 vX0 vTW, .add vLG0 vLG0 vO5, .sub vC0 vT0 vX0]
def lgHS : HS := .seq lgPre (.loop vC0 lgBody)
def wgHS (bQ : ℕ) : HS := .seq (.setc vT0 bQ) (.mul vGW vT0 vLG0)
def mwHS : HS := .seq (.setc vMW 1) (forLoop vI0 vGW vCV0 vON0 (.add vMW vMW vMW))
def tlA : HS := seqs [.setc vI0 3, .add vI0 vQB vI0, .add vI0 vI0 vNA, .add vI0 vI0 vNB,
  .add vI0 vI0 vI, .eget vC vI0]
def tlB : HS := seqs [.mul vKL vKK vLL, .setc vND 0]
def tail : HS := .seq tlA (.seq (resHS vR vC vP vI0) tlB)
def t0HS (bQ : ℕ) : HS := .seq getP (.seq lgHS (.seq (wgHS bQ) (.seq mwHS tail)))

theorem t0HS_free (bQ : ℕ) : (t0HS bQ).CoinFree ∧ (t0HS bQ).EvalFree := by
  simp [t0HS, getP, lgHS, lgPre, lgBody, wgHS, mwHS, tail, tlA, tlB, resHS, forLoop, seqs,
    HS.CoinFree, HS.EvalFree]

/-- Frame: arrays, memory and the variables below `32` unchanged. -/
def Fr (Z Z' : ZS) : Prop := Z'.a = Z.a ∧ Z'.e = Z.e ∧ ∀ y : Fin NV, (y : ℕ) < 32 → Z'.v y = Z.v y

theorem setv_ne' (Z : ZS) (x y : Fin NV) (u : ℤ) (h : (y : ℕ) ≠ (x : ℕ)) :
    (Z.setv x u).v y = Z.v y := by
  simp [ZS.setv_v, show y ≠ x from fun e => h (congrArg Fin.val e)]

section stages
variable {E : Env} {w : ℕ}

theorem lg_runs (hw : 0 < w) (n : ℕ) (hn : ((n : ℤ) + 2) < 2 ^ (w - 1)) (Z : ZS)
    (hZ : Z.v vP + Z.v vP = n) :
    ZRuns E w lgHS Z (zcost lgPre + ((Nat.log 2 (n + 2) + 1) * (zcost lgBody + 5) + 5))
      (fun Z' => Fr Z Z' ∧ Z'.v vLG0 = ((Nat.log 2 (n + 2) + 1 : ℕ) : ℤ)) := by
  set L := Nat.log 2 (n + 2) + 1 with hL
  let Inv : ZS → Prop := fun Z' => Fr Z Z' ∧ Z'.v vT0 = 0 ∧ Z'.v vTW = 2 ∧ Z'.v vO5 = 1 ∧
    ∃ k : ℕ, k ≤ L ∧ Z'.v vLG0 = k ∧ Z'.v vX0 = (((n + 2) / 2 ^ k : ℕ) : ℤ) ∧ Z'.v vC0 = -Z'.v vX0
  let μ : ZS → ℕ := fun Z' => L - (Z'.v vLG0).toNat
  have H1 : ZRuns E w lgPre Z (zcost lgPre) (fun Z' => Inv Z' ∧ μ Z' = L) := by
    refine zsl_runs lgPre Z (by simp [lgPre, seqs, zok]) ?_
    have hd : ∀ y : Fin NV, (y : ℕ) < 32 → lgPre.wv y = false := by decide
    refine ⟨⟨⟨rfl, rfl, fun y hy => zsl_v_frame _ y (hd y hy) Z⟩, ?_, ?_, ?_, 0, by omega,
      ?_, ?_, ?_⟩, ?_⟩
    · simp +decide [lgPre, seqs, zsl]
    · simp +decide [lgPre, seqs, zsl]
    · simp +decide [lgPre, seqs, zsl]
    · simp +decide [lgPre, seqs, zsl]
    · simp +decide [lgPre, seqs, zsl, hZ]
    · simp +decide [lgPre, seqs, zsl]
    · simp +decide [μ, lgPre, seqs, zsl]
  refine (ZRuns.seq H1 (fun Z1 h => ?_)).mono le_rfl (fun Z' h => h)
  obtain ⟨hI1, hμ1⟩ := h
  rw [← hμ1]
  refine (zwhile vC0 lgBody Inv μ (zcost lgBody) ?_ ?_ Z1 hI1).mono le_rfl ?_
  · rintro Z' ⟨-, -, -, -, k, -, -, hx, hc⟩
    have h1 : ((n + 2) / 2 ^ k : ℕ) ≤ n + 2 := Nat.div_le_self _ _
    have h2 : (((n + 2) / 2 ^ k : ℕ) : ℤ) ≤ n + 2 := by exact_mod_cast h1
    exact toInt_iv' hw (by rw [hc, hx]; linarith) (by rw [hc, hx]; linarith [show (0:ℤ) ≤ ((n + 2) / 2 ^ k : ℕ) by positivity, show (0:ℤ) < 2 ^ (w - 1) by positivity])
  · rintro Z' ⟨hF, hT, h2, h1, k, hk, hlg, hx, hc⟩ hneg
    have hxpos : 0 < (n + 2) / 2 ^ k := by
      have : (0:ℤ) < (((n + 2) / 2 ^ k : ℕ) : ℤ) := by rw [← hx]; linarith
      exact_mod_cast this
    have hkL : k + 1 ≤ L := by
      have : 2 ^ k ≤ n + 2 := by
        rcases Nat.eq_zero_or_pos (2 ^ k) with h0 | h0
        · exact absurd h0 (by positivity)
        · exact (Nat.div_pos_iff.1 hxpos).2
      have := Nat.le_log_of_pow_le (by norm_num) this
      omega
    have hx0 : (0:ℤ) ≤ Z'.v vX0 := by rw [hx]; positivity
    have hxw : Z'.v vX0 < 2 ^ (w - 1) := by
      have h1 : ((n + 2) / 2 ^ k : ℕ) ≤ n + 2 := Nat.div_le_self _ _
      have h2 : (((n + 2) / 2 ^ k : ℕ) : ℤ) ≤ n + 2 := by exact_mod_cast h1
      rw [hx]; linarith
    refine zsl_runs lgBody Z' (by
      simp only [lgBody, seqs, zok, and_true, h2]
      exact ⟨hx0, hxw, by norm_num, by linarith⟩) ?_
    have ediv : Z'.v vX0 / 2 = (((n + 2) / 2 ^ (k + 1) : ℕ) : ℤ) := by
      rw [hx, pow_succ, ← Nat.div_div_eq_div_mul]; push_cast; rfl
    have hd : ∀ y : Fin NV, (y : ℕ) < 32 → lgBody.wv y = false := by decide
    refine ⟨⟨⟨hF.1, hF.2.1, fun y hy => (zsl_v_frame _ y (hd y hy) Z').trans (hF.2.2 y hy)⟩,
      ?_, ?_, ?_, k + 1, hkL, ?_, ?_, ?_⟩, ?_⟩
    · simp +decide [lgBody, seqs, zsl, hT]
    · simp +decide [lgBody, seqs, zsl, h2]
    · simp +decide [lgBody, seqs, zsl, h1]
    · simp +decide [lgBody, seqs, zsl, hlg, h1]
    · simp +decide [lgBody, seqs, zsl, h2, ediv]
    · simp +decide [lgBody, seqs, zsl, hT]
    · simp +decide only [μ, lgBody, seqs, zsl, ZS.setv_v]; simp +decide [hlg, h1]; omega
  · rintro Z' ⟨⟨hF, -, -, -, k, hk, hlg, hx, hc⟩, hnn⟩
    refine ⟨hF, ?_⟩
    rw [hlg]
    have hx0 : (n + 2) / 2 ^ k = 0 := by
      have : (((n + 2) / 2 ^ k : ℕ) : ℤ) ≤ 0 := by rw [← hx]; linarith
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
    have hlt : n + 2 < 2 ^ k := by
      rcases Nat.div_eq_zero_iff.1 hx0 with h | h
      · exact absurd h (by positivity)
      · exact h
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    congr 1; omega

theorem wg_runs (bQ L : ℕ) (Z : ZS) (hL : Z.v vLG0 = L) :
    ZRuns E w (wgHS bQ) Z (zcost (wgHS bQ)) (fun Z' => Fr Z Z' ∧ Z'.v vGW = (bQ * L : ℕ)) := by
  have hd0 : ∀ y : Fin NV, (y : ℕ) < 32 → (wgHS bQ).wv y = false := by
    intro y hy; simp only [wgHS, HS.wv]; revert y; decide
  refine zsl_runs _ Z (by simp [wgHS, zok]) ⟨⟨rfl, rfl, fun y hy =>
    zsl_v_frame (wgHS bQ) y (hd0 y hy) Z⟩, ?_⟩
  simp +decide [wgHS, zsl, hL]

theorem mw_runs (wg : ℕ) (hwg : (wg : ℤ) < 2 ^ (w - 1)) (Z : ZS) (hW : Z.v vGW = wg) :
    ZRuns E w mwHS Z (zcost (.setc vMW 1 : HS) + (wg * (1 + 7) + 12))
      (fun Z' => Fr Z Z' ∧ Z'.v vGW = wg ∧ Z'.v vMW = 2 ^ wg) := by
  let Inv : ℕ → ZS → Prop := fun k Z' => Fr Z Z' ∧ Z'.v vGW = wg ∧ Z'.v vMW = 2 ^ k
  have H1 : ZRuns E w (.setc vMW 1) Z (zcost (.setc vMW 1 : HS)) (Inv 0) := by
    refine zsl_runs (.setc vMW 1) Z trivial ⟨⟨rfl, rfl, fun y hy => ?_⟩, ?_, ?_⟩
    · simp only [zsl]; rw [setv_ne' _ _ _ _ (by show (y : ℕ) ≠ 32; omega)]
    · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]; exact hW
    · simp [zsl]
  refine (ZRuns.seq H1 (fun Z1 h1 => zfor vI0 vGW vCV0 vON0 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ wg 1 hwg Inv
      (by
        rintro k Z' x u hx ⟨hF, hg, hm⟩
        have hx' : (x : ℕ) = 40 ∨ (x : ℕ) = 41 ∨ (x : ℕ) = 42 := by
          rcases hx with rfl | rfl | rfl <;> decide
        refine ⟨⟨hF.1, hF.2.1, fun y hy => ?_⟩, ?_, ?_⟩
        · rw [setv_ne' _ _ _ _ (by omega)]; exact hF.2.2 y hy
        · rw [setv_ne' _ _ _ _ (by show 39 ≠ (x : ℕ); omega)]; exact hg
        · rw [setv_ne' _ _ _ _ (by show 32 ≠ (x : ℕ); omega)]; exact hm)
      (by
        rintro k - Z' ⟨hF, hg, hm⟩ - - -
        refine zsl_runs (.add vMW vMW vMW) Z' trivial ⟨⟨⟨hF.1, hF.2.1, fun y hy => ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
        · simp only [zsl]; rw [setv_ne' _ _ _ _ (by show (y : ℕ) ≠ 32; omega)]; exact hF.2.2 y hy
        · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]; exact hg
        · simp [zsl, hm, pow_succ]; ring
        · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]
        · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]
        · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)])
      Z1 h1 (by rw [h1.2.1]))).mono le_rfl (fun Z' h => h.1)

end stages

/-! ## Tail -/

def addrA (Z : ZS) : ℤ := Z.v vQB + 3 + Z.v vNA + Z.v vNB + Z.v vI

theorem tlA_v (Z : ZS) : (zsl tlA Z).v vC = Z.e (addrA Z).toNat := by
  simp +decide [tlA, seqs, zsl, addrA]

theorem tlA_zok (w : ℕ) (Z : ZS) (h0 : 0 ≤ addrA Z) (h1 : addrA Z < 2 ^ (w - 1)) :
    zok w tlA Z := by
  simp +decide [tlA, seqs, zok, zsl]
  simp only [addrA] at h0 h1
  exact ⟨h0, h1⟩

theorem tail_e (Z : ZS) : (zsl tail Z).e = Z.e := zsl_e_frame _ (by decide) _
theorem tail_a (Z : ZS) : (zsl tail Z).a = Z.a := by
  funext t; exact zsl_a_frame _ t (by revert t; decide) Z
theorem tail_vf (Z : ZS) (y : Fin NV) (hy : (y : ℕ) < 23 ∨ (y : ℕ) = 24 ∨ (y : ℕ) = 32 ∨
    (y : ℕ) = 39) : (zsl tail Z).v y = Z.v y :=
  zsl_v_frame _ y (by revert y; decide) Z

theorem tail_spec (Z : ZS) (hp : 0 < Z.v vP) :
    (zsl tail Z).v vC = Z.e (addrA Z).toNat ∧
    (zsl tail Z).v vR = Z.e (addrA Z).toNat % Z.v vP ∧
    (zsl tail Z).v vKL = Z.v vKK * Z.v vLL ∧ (zsl tail Z).v vND = 0 := by
  have h1 : (zsl tlA Z).v vP = Z.v vP := zsl_v_frame _ _ (by decide) _
  have h2 := tlA_v Z
  have h3 : (zsl tlA Z).v vKK = Z.v vKK := zsl_v_frame _ _ (by decide) _
  have h4 : (zsl tlA Z).v vLL = Z.v vLL := zsl_v_frame _ _ (by decide) _
  show (zsl tlB (zsl (resHS vR vC vP vI0) (zsl tlA Z))).v vC = _ ∧
    (zsl tlB (zsl (resHS vR vC vP vI0) (zsl tlA Z))).v vR = _ ∧
    (zsl tlB (zsl (resHS vR vC vP vI0) (zsl tlA Z))).v vKL = _ ∧
    (zsl tlB (zsl (resHS vR vC vP vI0) (zsl tlA Z))).v vND = _
  rw [zsl_res vR vC vP vI0 (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by rw [h1]; exact hp)]
  simp +decide [tlB, seqs, zsl, h1, h2, h3, h4]

theorem tail_zok {w : ℕ} (hw : 0 < w) (Z : ZS) (h0 : 0 ≤ addrA Z) (h1 : addrA Z < 2 ^ (w - 1))
    (hc1 : -(2 ^ (w - 1) : ℤ) < Z.e (addrA Z).toNat) (hc2 : Z.e (addrA Z).toNat < 2 ^ (w - 1))
    (hp : 0 < Z.v vP) (hp2 : Z.v vP < 2 ^ (w - 1)) : zok w tail Z := by
  have e1 : (zsl tlA Z).v vP = Z.v vP := zsl_v_frame _ _ (by decide) _
  have e2 := tlA_v Z
  refine ⟨tlA_zok w Z h0 h1, ?_, ?_⟩
  · exact zok_res hw vR vC vP vI0 (by decide) (by decide) (by decide) (by decide) (by decide) _
      (by rw [e2]; exact hc1) (by rw [e2]; exact hc2) (by rw [e1]; exact hp) (by rw [e1]; exact hp2)
  · simp [tlB, seqs, zok]

/-! ## Post -/

section post
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem discK_zero (j : Fin X.JJ) (r : ℕ) : discK X Rl runs dr j r 0 = ∅ := by
  unfold discK
  simp only [Nat.not_lt_zero, if_false]
  ext x; simp

theorem post0 (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (Z Zf : ZS)
    (hT : TInv X Rl runs dr j i Z) (hB : BitOK X Rl Z.e) (hvI : Z.v vI = i)
    (hO2 : Z.v vONE2 = 1) (he : Zf.e = Z.e) (ha : Zf.a = Z.a)
    (hv : ∀ y : Fin NV, (y : ℕ) < 23 → Zf.v y = Z.v y)
    (hC : Zf.v vC = X.cs.getD i 0) (hP : Zf.v vP = (runs j).1)
    (hR : Zf.v vR = residue (runs j).1 (X.cs.getD i 0)) (hGW : Zf.v vGW = wgQ X.S (runs j).1)
    (hMW : Zf.v vMW = 2 ^ wgQ X.S (runs j).1) (hKL : Zf.v vKL = X.KK * X.LL)
    (hND : Zf.v vND = 0) : DInv X Rl runs dr j i 0 Zf := by
  obtain ⟨hV, hM, hSt, hAM, hJ, hONE, hBk, hCg⟩ := hT
  have hg : X.gRun j + 2 + i * X.KK * X.LL = tg0 X j i := rfl
  rw [hg] at hV hM
  have hlt := tg0_lt X j.2 hi
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hM
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := hV
  unfold DInv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_zero]
    exact ⟨by rw [hv vN (by decide)]; exact v1, by rw [hv vW (by decide)]; exact v2,
      by rw [hv vQB (by decide)]; exact v3, by rw [hv vNA (by decide)]; exact v4,
      by rw [hv vNB (by decide)]; exact v5, by rw [hv vNC (by decide)]; exact v6,
      by rw [hv vJJ (by decide)]; exact v7, by rw [hv vKK (by decide)]; exact v8,
      by rw [hv vLL (by decide)]; exact v9, by rw [hv vTT (by decide)]; exact v10,
      by rw [hv vSS (by decide)]; exact v11, by rw [hv vMX (by decide)]; exact v12,
      by rw [hv vGB (by decide)]; exact v13, by rw [hv vUB (by decide)]; exact v14,
      by rw [hv vGK (by decide)]; exact v15⟩
  · rw [he, ha]
    exact ⟨m1, m2, m3, m4, m5, m6, fun k hk hk' m => m7 k (by omega) hk' m, by omega⟩
  · intro k hk hk' m
    rw [he]; exact m7 k (by omega) (by omega) m
  · intro m
    rw [he, discK_zero, m7 _ (by omega) hlt m]
    simp
  · refine ⟨[], List.nodup_nil, ?_, by rw [hND]; rfl, fun t ht => absurd ht (by simp)⟩
    rw [discK_zero]; rfl
  · refine ⟨fun m => by rw [he]; exact hSt m, by rw [ha]; exact hAM,
      by rw [hv vJ (by decide)]; exact hJ, by rw [hv vONE (by decide)]; exact hONE,
      by rw [he]; exact hBk, by rw [he]; exact hCg, by rw [hv vI (by decide)]; exact hvI,
      by rw [hv vONE2 (by decide)]; exact hO2, by rw [he]; exact hB, hC, hP, hR, hGW, hMW, hKL⟩

end post

/-! ## Main -/

def k0 (bQ : ℕ) : ℕ := zcost getP + zcost lgPre + 5 + zcost (wgHS bQ) + zcost (.setc vMW 1 : HS) +
  12 + zcost tail + 8 * (zcost lgBody + 5) + 64 * bQ

theorem cost_le (bQ L wg l : ℕ) (hl : 1 ≤ l) (hL : L ≤ 8 * l) (hwg : wg = bQ * L) :
    zcost getP + (zcost lgPre + (L * (zcost lgBody + 5) + 5) + (zcost (wgHS bQ) +
      (zcost (.setc vMW 1 : HS) + (wg * (1 + 7) + 12) + zcost tail))) ≤ k0 bQ * l := by
  set C := zcost getP + zcost lgPre + 5 + zcost (wgHS bQ) + zcost (.setc vMW 1 : HS) + 12 +
    zcost tail with hC
  have e : k0 bQ * l = C * l + 8 * (zcost lgBody + 5) * l + 64 * bQ * l := by
    unfold k0; rw [hC]; ring
  have a1 : L * (zcost lgBody + 5) ≤ 8 * (zcost lgBody + 5) * l := by
    calc L * (zcost lgBody + 5) ≤ (8 * l) * (zcost lgBody + 5) := Nat.mul_le_mul_right _ hL
      _ = 8 * (zcost lgBody + 5) * l := by ring
  have a2 : wg * (1 + 7) ≤ 64 * bQ * l := by
    rw [hwg]
    calc bQ * L * (1 + 7) ≤ bQ * (8 * l) * (1 + 7) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
      _ = 64 * bQ * l := by ring
  have a3 : C ≤ C * l := Nat.le_mul_of_pos_right _ hl
  rw [e]
  omega

theorem main0 (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (E : Env) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (Z : ZS)
    (hT : TInv X Rl runs dr j i Z) (hB : BitOK X Rl Z.e) (hvI : Z.v vI = i)
    (hO2 : Z.v vONE2 = 1) :
    ZRuns E X.w (t0HS S.G.bQ) Z (k0 S.G.bQ * (X.lgn + 1)) (DInv X Rl runs dr j i 0) := by
  subst hXS
  obtain ⟨hcell, hMx, hWin, -, hRp, hw8⟩ := bnds X hS
  obtain ⟨hpr, hRp1, hp2⟩ := p_mem X Rl runs dr hst j
  have hw0 : 0 < X.w := by omega
  set p := (runs j).1 with hp_def
  set bQ := X.S.G.bQ with hbQ
  set l := Nat.log 2 (X.n + 2) + 1 with hl
  set L := Nat.log 2 (2 * p + 2) + 1 with hLdef
  set wg := bQ * L with hwg
  have hT' := hT
  obtain ⟨hV, hM, -, -, hJ, -, -, -⟩ := hT'
  have hpos : 0 < p := hpr.pos
  have hub0 : 0 < X.ub := by unfold QCtx.ub; omega
  -- widths
  have hc4 := hcell 0 (4 * X.Rp) hub0 le_rfl
  have hge : 4 * X.Rp ≤ X.cell 0 (4 * X.Rp) := by
    unfold QCtx.cell; nlinarith
  have hpw : 2 * p + 2 < 2 ^ (X.w - 1) := by omega
  have hgb : X.gb < 2 ^ (X.w - 1) := by
    have := hcell 0 0 hub0 (by omega); unfold QCtx.cell at this; omega
  have hLb : L ≤ 5 * l + 3 := by
    have h1 : 2 * p + 2 < 2 ^ (5 * l + 3) := by
      have : 2 ^ (5 * l + 3) = 8 * (2 ^ l) ^ 5 := by rw [← pow_mul]; ring
      rw [this]; omega
    have := Nat.log_lt_of_lt_pow (by omega) h1
    omega
  have hb := hS.2.2.2.2.2.2.2.2
  unfold b0 at hb
  have hwL : X.w = X.S.b * l := rfl
  have hwgw : wg < X.w := by
    have h1 : wg ≤ bQ * (8 * l) := by
      rw [hwg]; exact Nat.mul_le_mul_left _ (by omega)
    have h2 : bQ * (8 * l) < X.S.b * l := by
      rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hwpow : X.w ≤ 2 ^ (X.w - 1) := by
    have := Nat.lt_two_pow_self (n := X.w - 1); omega
  -- stages
  have hJw : Win X.w j := hWin j (by omega)
  have hP1 : ZRuns E X.w getP Z (zcost getP) (fun Z1 => Z1 = Z.setv vP p) := by
    refine zsl_runs getP Z ⟨by rw [hJ]; positivity, ?_, ?_⟩ ?_
    · rw [hJ]; unfold Win at hJw
      have : ((100 + 32 * (j : ℕ) + 32 : ℕ) : ℤ) ≤ ((2 ^ (X.w - 1) : ℕ) : ℤ) := by
        exact_mod_cast hJw
      push_cast at this; omega
    · rw [hJ, Int.toNat_natCast]; exact hJw
    · show Z.setv vP (Z.a aPR (Z.v vJ).toNat) = _
      rw [hJ, Int.toNat_natCast, hM.2.1 j]
  rw [show X.lgn = l from rfl]
  refine (ZRuns.seq hP1 (fun Z1 h1 => ?_)).mono (cost_le bQ L wg (l + 1) (by omega) (by omega) rfl)
    (fun _ h => h)
  subst h1
  refine ZRuns.seq (lg_runs hw0 (2 * p) (by exact_mod_cast hpw) _ (by simp; ring))
    (fun Z2 h2 => ?_)
  obtain ⟨F2, hL2⟩ := h2
  refine ZRuns.seq (wg_runs bQ L Z2 hL2) (fun Z3 h3 => ?_)
  obtain ⟨F3, hW3⟩ := h3
  refine ZRuns.seq (mw_runs wg (by exact_mod_cast (lt_of_lt_of_le hwgw hwpow)) Z3 hW3)
    (fun Z4 h4 => ?_)
  obtain ⟨F4, hW4, hM4⟩ := h4
  -- facts on Z4
  have ha4 : Z4.a = Z.a := by rw [F4.1, F3.1, F2.1]; rfl
  have he4 : Z4.e = Z.e := by rw [F4.2.1, F3.2.1, F2.2.1]; rfl
  have hv4 : ∀ y : Fin NV, (y : ℕ) < 32 → Z4.v y = (Z.setv vP p).v y := fun y hy =>
    (F4.2.2 y hy).trans ((F3.2.2 y hy).trans (F2.2.2 y hy))
  have hvz : ∀ y : Fin NV, (y : ℕ) < 23 → Z4.v y = Z.v y := fun y hy => by
    rw [hv4 y (by omega), setv_ne' _ _ _ _ (by show (y : ℕ) ≠ 24; omega)]
  have hP4 : Z4.v vP = p := by rw [hv4 vP (by decide)]; simp
  have haddr : addrA Z4 = ((X.W + 1 + (3 + X.as'.length + X.bs'.length + i) : ℕ) : ℤ) := by
    unfold addrA
    rw [hvz vQB (by decide), hvz vNA (by decide), hvz vNB (by decide), hvz vI (by decide),
      hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hvI]
    push_cast; ring
  have hlt_gb : X.W + 1 + (3 + X.as'.length + X.bs'.length + i) < X.gb := by
    unfold QCtx.gb; omega
  have hcmem : X.cs.getD i 0 ∈ X.cs := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have hcb := X.hq.cs_bounded _ hcmem
  unfold PolyBounded at hcb
  have hMxz : (X.Mx : ℤ) = (X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp := by
    unfold QCtx.Mx; push_cast; ring
  have hMxw : (X.Mx : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast hMx
  have hcab := abs_le.mp hcb
  have hcval : Z4.e (addrA Z4).toNat = X.cs.getD i 0 := by
    rw [haddr, Int.toNat_natCast, he4, hM.1 _ (by omega) hlt_gb, z0e_query X hw0, qi_cs]
    exact toInt_iv' hw0 (by linarith) (by linarith)
  have hpw' : (p : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast (by omega : p < 2 ^ (X.w - 1))
  have hpz : (0 : ℤ) < p := by exact_mod_cast hpos
  refine zsl_runs tail Z4 (tail_zok hw0 Z4 (by rw [haddr]; positivity)
    (by rw [haddr]; exact_mod_cast (by omega : X.W + 1 + (3 + X.as'.length + X.bs'.length + i) <
      2 ^ (X.w - 1)))
    (by rw [hcval]; linarith) (by rw [hcval]; linarith) (by rw [hP4]; exact hpz)
    (by rw [hP4]; exact hpw')) ?_
  obtain ⟨s1, s2, s3, s4⟩ := tail_spec Z4 (by rw [hP4]; exact hpz)
  refine post0 X Rl runs dr j i hi Z _ hT hB hvI hO2 (by rw [tail_e, he4]) (by rw [tail_a, ha4])
    (fun y hy => by rw [tail_vf Z4 y (Or.inl hy), hvz y hy]) (by rw [s1, hcval])
    (by rw [tail_vf Z4 vP (by decide), hP4]) ?_ ?_ ?_ ?_ s4
  · rw [s2, hcval, hP4]
    unfold residue
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')]
  · rw [tail_vf Z4 vGW (by decide), hW4]; rfl
  · rw [tail_vf Z4 vMW (by decide), hM4]; rfl
  · rw [s3, hvz vKK (by decide), hvz vLL (by decide), hV.2.2.2.2.2.2.2.1,
      hV.2.2.2.2.2.2.2.2.1]

end RS3_QT_t0

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (i : ℕ), i < X.cs.length → ∀ Z : ZS,
      TInv X Rl runs dr j i Z → BitOK X Rl Z.e → Z.v vI = i → Z.v vONE2 = 1 →
      ZRuns E X.w ph Z (k₀ * (X.lgn + 1)) (DInv X Rl runs dr j i 0) :=
  ⟨RS3_QT_t0.t0HS S.G.bQ, (RS3_QT_t0.t0HS_free _).1, (RS3_QT_t0.t0HS_free _).2,
    RS3_QT_t0.k0 S.G.bQ, fun X hXS E Rl runs dr hst j i hi Z hT hB hvI hO2 =>
      RS3_QT_t0.main0 S hS X hXS E Rl runs dr hst j i hi Z hT hB hvI hO2⟩
