-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.ph_bk
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:26:15.148533+00:00
-- url     : https://prove2.me/submissions/fcd9bcd7-cc5d-447c-8033-e2b243e3e22d

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RS3_QB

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

/-- All the width facts used by the bucket phase. -/
theorem bounds (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (j : ℕ) (hj : j < X.JJ)
    (p : ℕ) (hp : p < 2 * X.Rp) (hW : 7 + X.n ≤ X.W) :
    (∀ m ≤ 3 * (p + X.n) + 2, X.cell (X.gRun j) m < 2 ^ (X.w - 1)) ∧
    X.Mx < 2 ^ (X.w - 1) ∧ Win X.w j ∧ 8 + X.n ≤ X.gb ∧ 8 ≤ X.w ∧ X.gRun j < X.ub := by
  obtain ⟨hc, hac, -, -, -, -, -, -, hb⟩ := hS
  subst hXS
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
  -- individual bounds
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
  have hpT : p ≤ T := by
    have : 2 * E ^ 5 ≤ E ^ 6 := by rw [pow_succ]; rw [mul_comm]; exact Nat.mul_le_mul_left _ hE2
    exact le_trans (by omega) (le_trans this (hpow _ (by omega)))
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
  -- the big power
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
  -- W from the stored header
  have hWw : X.W * X.w < 2 ^ X.w := by
    have h0 := X.hsto.1
    have := (X.mP 0).isLt
    show X.ws.length * X.w < _
    unfold QCtx.ws; rw [← h0]; exact this
  have hW8 : 8 * X.W < 2 ^ X.w := lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hw8) hWw
  -- ub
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
  have hR : X.gRun j < X.ub := by
    show 4 + j * (2 + X.cs.length * X.KK * X.LL) < 5 + X.JJ * (2 + X.cs.length * X.KK * X.LL)
    have : j * (2 + X.cs.length * X.KK * X.LL) ≤ X.JJ * (2 + X.cs.length * X.KK * X.LL) :=
      Nat.mul_le_mul_right _ hj.le
    omega
  refine ⟨?_, ?_, ?_, ?_, hw8, hR⟩
  · intro m hm
    show X.W + 4 + X.as'.length + X.bs'.length + X.cs.length + X.gRun j + X.ub * m < _
    have hm' : m ≤ 8 * T := by omega
    have h1 : X.ub * m ≤ 8 * T ^ 4 * (8 * T) := Nat.mul_le_mul hub hm'
    have h2 : 8 * T ^ 4 * (8 * T) = 64 * T ^ 5 := by ring
    have h3 : T ≤ T ^ 5 := Nat.le_self_pow (by norm_num) _
    have h4 : T ^ 4 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
    omega
  · have h3 : T ≤ T ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  · unfold Win
    have h3 : T ≤ T ^ 5 := Nat.le_self_pow (by norm_num) _
    have h4 : 1 ≤ T ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  · show 8 + n ≤ X.W + 4 + X.as'.length + X.bs'.length + X.cs.length
    omega

theorem qm_cells {w : ℕ} (hw : 0 < w) (ws : List ℤ) (mP : ℤ → BitVec w) (hS : RecoveryStorage3SUM.FN.StoredAs ws mP)
    (q : List ℤ) :
    ∀ a < ws.length, queryMemory w mP q ((a : ℤ) + 1) = iv w (ws.getD a 0) := by
  obtain ⟨h0, hc⟩ := hS
  have hL : storedLength mP = ws.length * w := h0
  intro a ha
  have hW : storedWords w (storedLength mP) = ws.length := by
    rw [hL]; unfold storedWords
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.succ_mul]; omega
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

theorem ws_ok (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) :
    7 + X.n ≤ X.W ∧ ∀ t < X.n, X.ws.getD (7 + t) 0 = (Bsort X).getD t 0 := by
  have hcard : X.bs.toFinset.card = X.n := by
    rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
  have hlen : (Bsort X).length = X.n := by
    unfold Bsort; rw [Finset.length_sort, hcard]
  have hws : X.ws = ([2, (X.as.length : ℤ), (X.JJ : ℤ), (X.KK : ℤ), (X.LL : ℤ), (X.TT : ℤ),
      (Rl.length : ℤ)] ++ Bsort X) ++ (Rl ++ ((List.finRange X.JJ).flatMap fun j =>
        [((runs j).1 : ℤ)] ++
          ((List.finRange X.KK).flatMap fun k => (List.finRange X.LL).flatMap fun i =>
            ((RecoveryStorage3SUM.Adaptive.part ((runs j).2 k) i).card : ℤ) ::
              (RecoveryStorage3SUM.Adaptive.part ((runs j).2 k) i).sort (· ≤ ·)) ++
          ((List.finRange X.KK).flatMap fun k => (List.finRange X.LL).flatMap fun i =>
            let ws := RecoveryStorage3SUM.FN.storedList (2 * (runs j).1) (X.cfg.T X.as.length) X.cfg.D
              (RecoveryStorage3SUM.Variant.gMap X.bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))
            (ws.length : ℤ) :: ws))) := by
    unfold QCtx.ws; rw [hst]; simp only [RecoveryStorage3SUM.Variant.storedWords, List.append_assoc]
    rfl
  constructor
  · unfold QCtx.W; rw [hws]; simp only [List.length_append, hlen]; simp
  · intro t ht
    rw [hws, List.getD_append _ _ _ _ (by simp [hlen]; omega), List.getD_append_right _ _ _ _ (by simp)]
    congr 1; simp

theorem z0_B (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (hMx : X.Mx < 2 ^ (X.w - 1)) (hw : 0 < X.w) (t : ℕ) (ht : t < X.n) :
    X.Z0.e (8 + t) = (Bsort X).getD t 0 ∧ |(Bsort X).getD t 0| ≤ X.Mx := by
  obtain ⟨hW, hg⟩ := ws_ok X Rl runs dr hst
  have hlen : (Bsort X).length = X.n := by
    unfold Bsort
    rw [Finset.length_sort, List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
  have hmem : (Bsort X).getD t 0 ∈ X.bs := by
    have h1 : (Bsort X).getD t 0 ∈ Bsort X := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    unfold Bsort at h1; rw [Finset.mem_sort, List.mem_toFinset] at h1; exact h1
  have hb := X.hleg.bs_bounded _ hmem
  unfold PolyBounded at hb
  have hbM : |(Bsort X).getD t 0| ≤ X.Mx := by
    unfold QCtx.Mx; push_cast; exact hb
  refine ⟨?_, hbM⟩
  have hq := qm_cells hw X.ws X.mP X.hsto X.qi (7 + t) (by unfold QCtx.W at hW; omega)
  show (X.m0 ((8 + t : ℕ) : ℤ)).toInt = _
  have hc : ((8 + t : ℕ) : ℤ) = ((7 + t : ℕ) : ℤ) + 1 := by push_cast; ring
  unfold QCtx.m0
  rw [hc, hq, hg t ht]
  have h1 := abs_le.mp hbM
  apply toInt_iv' hw
  · have : (X.Mx : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast hMx
    linarith [h1.1]
  · have : (X.Mx : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast hMx
    linarith [h1.2]

def b1 : HS := seqs [.sub 28 0 25, .sub 28 28 27, .setc 29 8, .add 29 28 29, .eget 30 29]
def b2 : HS := resHS 31 30 23 32
def b3 : HS := seqs [.setc 33 3, .mul 33 33 31, .mul 33 33 13, .add 33 33 24, .eget 34 33,
  .setc 35 3, .mul 35 35 28, .setc 36 2, .add 35 35 36, .mul 35 35 13, .add 35 35 24, .eset 35 34,
  .add 36 28 27, .eset 33 36, .add 33 33 13, .eget 34 33, .add 34 34 27, .eset 33 34]
def body : HS := .seq b1 (.seq b2 b3)
def bkHS : HS := seqs [.aget 23 aPR vJ, .add 24 vGB vGK, forLoop 25 vN 26 27 body, .setc 36 1,
  .add vGK vGK 36]

theorem bkHS_free : bkHS.CoinFree ∧ bkHS.EvalFree := by
  simp [bkHS, body, b1, b2, b3, resHS, seqs, forLoop, HS.CoinFree, HS.EvalFree]

theorem zcost_body : zcost body ≤ 120 := by
  have h := zcost_res 31 30 23 32
  have h8 : cC 8 ≤ 13 := by decide
  have h3 : cC 3 ≤ 10 := by decide
  have h2 : cC 2 ≤ 10 := by decide
  simp only [body, b1, b2, b3, seqs, zcost] at h ⊢
  linarith

theorem body_wv (y : Fin NV) (hy : y.val < 28) : body.wv y = false := by
  revert y; decide

theorem body_wa (t : Fin NA) : body.wa t = false := by
  revert t; decide

theorem b1_v28 (Z : ZS) : (zsl b1 Z).v 28 = Z.v 0 - Z.v 25 - Z.v 27 := by
  simp [b1, seqs, zsl]

theorem b1_v30 (Z : ZS) : (zsl b1 Z).v 30 = Z.e (Z.v 0 - Z.v 25 - Z.v 27 + 8).toNat := by
  simp [b1, seqs, zsl]

theorem b1_e (Z : ZS) : (zsl b1 Z).e = Z.e := zsl_e_frame _ (by decide) _
theorem b1_a (Z : ZS) : (zsl b1 Z).a = Z.a := by
  have h : ∀ t : Fin NA, b1.wa t = false := by decide
  funext t; exact zsl_a_frame b1 t (h t) Z

theorem b1_v (Z : ZS) (y : Fin NV) (hy : y ≠ 28 ∧ y ≠ 29 ∧ y ≠ 30) : (zsl b1 Z).v y = Z.v y := by
  apply zsl_v_frame
  obtain ⟨h1, h2, h3⟩ := hy
  simp [b1, seqs, HS.wv, Ne.symm h1, Ne.symm h2, Ne.symm h3]

theorem b1_zok (w : ℕ) (Z : ZS) (h0 : 0 ≤ Z.v 0 - Z.v 25 - Z.v 27 + 8)
    (h1 : Z.v 0 - Z.v 25 - Z.v 27 + 8 < 2 ^ (w - 1)) : zok w b1 Z := by
  simp [b1, seqs, zok, zsl]
  constructor <;> linarith

theorem b3_e (Z : ZS) :
    (zsl b3 Z).e =
      let ha := (3 * Z.v 31 * Z.v 13 + Z.v 24).toNat
      let na := ((3 * Z.v 28 + 2) * Z.v 13 + Z.v 24).toNat
      let ca := (3 * Z.v 31 * Z.v 13 + Z.v 24 + Z.v 13).toNat
      let e2 := Function.update (Function.update Z.e na (Z.e ha)) ha (Z.v 28 + Z.v 27)
      Function.update e2 ca (e2 ca + Z.v 27) := by
  funext y
  simp [b3, seqs, zsl, Function.update_apply]

theorem b3_zok (w : ℕ) (Z : ZS)
    (h1 : 0 ≤ 3 * Z.v 31 * Z.v 13 + Z.v 24) (h2 : 3 * Z.v 31 * Z.v 13 + Z.v 24 < 2 ^ (w - 1))
    (h3 : 0 ≤ (3 * Z.v 28 + 2) * Z.v 13 + Z.v 24)
    (h4 : (3 * Z.v 28 + 2) * Z.v 13 + Z.v 24 < 2 ^ (w - 1))
    (h5 : 0 ≤ 3 * Z.v 31 * Z.v 13 + Z.v 24 + Z.v 13)
    (h6 : 3 * Z.v 31 * Z.v 13 + Z.v 24 + Z.v 13 < 2 ^ (w - 1)) : zok w b3 Z := by
  simp [b3, seqs, zok, zsl]
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h1, h2⟩, h5, h6⟩

theorem llist_frame (e e' : ℕ → ℤ) (nx : ℕ → ℕ) : ∀ f h,
    (∀ u ∈ llist e nx h f, e' (nx u) = e (nx u)) → llist e' nx h f = llist e nx h f := by
  intro f
  induction f with
  | zero => intro h _; rfl
  | succ f ih =>
    intro h hf
    simp only [llist] at hf ⊢
    split_ifs with h0
    · rfl
    · rw [if_neg h0] at hf
      have h1 := hf _ List.mem_cons_self
      rw [h1, ih _ (fun u hu => hf u (List.mem_cons_of_mem _ hu))]

theorem ub_pos (X : QCtx) : 0 < X.ub := by unfold QCtx.ub; omega

theorem cell_inj (X : QCtx) (k m m' : ℕ) (h : X.cell k m = X.cell k m') : m = m' := by
  unfold QCtx.cell at h
  exact Nat.eq_of_mul_eq_mul_left (ub_pos X) (by omega)

theorem cell_ne (X : QCtx) (k k' m m' : ℕ) (hk : k < X.ub) (hk' : k' < X.ub) (h : k ≠ k') :
    X.cell k m ≠ X.cell k' m' := by
  unfold QCtx.cell; intro heq
  have h1 : k + X.ub * m = k' + X.ub * m' := by omega
  have h2 := congrArg (· % X.ub) h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h2
  exact h h2

theorem cell_ge (X : QCtx) (k m : ℕ) : X.gb ≤ X.cell k m := by unfold QCtx.cell; omega

theorem cell_cast (X : QCtx) (k m : ℕ) : ((X.cell k m : ℕ) : ℤ) = (m : ℤ) * X.ub + (X.gb + k) := by
  unfold QCtx.cell; push_cast; ring

/-- Indices `t ∈ [s, n)` of `B.sort` in residue class `ρ`. -/
noncomputable def rl (X : QCtx) (p s ρ : ℕ) : List ℕ :=
  (List.range' s (X.n - s)).filter fun t => residue p ((Bsort X).getD t 0) = ρ

theorem rl_step (X : QCtx) (p t ρ : ℕ) (ht : t < X.n) :
    rl X p t ρ = if residue p ((Bsort X).getD t 0) = ρ then t :: rl X p (t + 1) ρ
      else rl X p (t + 1) ρ := by
  unfold rl
  have : X.n - t = (X.n - (t + 1)) + 1 := by omega
  rw [this, List.range'_succ, List.filter_cons]
  split_ifs <;> simp_all

theorem rl_mem (X : QCtx) (p s ρ u : ℕ) (hu : u ∈ rl X p s ρ) : s ≤ u ∧ u < X.n := by
  unfold rl at hu
  rw [List.mem_filter, List.mem_range'_1] at hu
  omega

theorem rl_len (X : QCtx) (p s ρ : ℕ) : (rl X p s ρ).length ≤ X.n := by
  unfold rl
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem rl_end (X : QCtx) (p ρ : ℕ) : rl X p X.n ρ = [] := by
  unfold rl; simp

theorem rl_zero (X : QCtx) (p ρ : ℕ) : rl X p 0 ρ = bucketIdx X p ρ := by
  have hcard : X.bs.toFinset.card = X.n := by
    rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
  unfold rl bucketIdx
  rw [hcard, List.range_eq_range', Nat.sub_zero]

/-- The loop invariant after `k` iterations (indices `t ≥ n - k` pushed). -/
def BInv (X : QCtx) (R p : ℕ) (Z2 : ZS) (k : ℕ) (Z : ZS) : Prop :=
  (∀ y : Fin NV, y.val < 25 → Z.v y = Z2.v y) ∧ Z.a = Z2.a ∧
  (∀ y, (∀ m, y ≠ X.cell R m) → Z.e y = Z2.e y) ∧
  ∀ ρ < p, (∀ f, (rl X p (X.n - k) ρ).length < f →
      llist Z.e (fun t => X.cell R (3 * t + 2)) (Z.e (X.cell R (3 * ρ))) f = rl X p (X.n - k) ρ) ∧
    Z.e (X.cell R (3 * ρ + 1)) = (rl X p (X.n - k) ρ).length

/-- The memory effect of one push. -/
theorem mem_step (X : QCtx) (R p t : ℕ) (ht : t < X.n) (e : ℕ → ℤ)
    (hold : ∀ ρ < p, (∀ f, (rl X p (t + 1) ρ).length < f →
      llist e (fun u => X.cell R (3 * u + 2)) (e (X.cell R (3 * ρ))) f = rl X p (t + 1) ρ) ∧
      e (X.cell R (3 * ρ + 1)) = (rl X p (t + 1) ρ).length) :
    let ρ := residue p ((Bsort X).getD t 0)
    let HA := X.cell R (3 * ρ)
    let NA := X.cell R (3 * t + 2)
    let CA := X.cell R (3 * ρ + 1)
    let e' := Function.update (Function.update (Function.update e NA (e HA)) HA ((t : ℤ) + 1)) CA
      (e CA + 1)
    ∀ ρ' < p, (∀ f, (rl X p t ρ').length < f →
      llist e' (fun u => X.cell R (3 * u + 2)) (e' (X.cell R (3 * ρ'))) f = rl X p t ρ') ∧
      e' (X.cell R (3 * ρ' + 1)) = (rl X p t ρ').length := by
  intro ρ HA NA CA e' ρ' hρ'
  have hinj := cell_inj X R
  have hHN : HA ≠ NA := fun h => by have := hinj _ _ h; omega
  have hCN : CA ≠ NA := fun h => by have := hinj _ _ h; omega
  have hCH : CA ≠ HA := fun h => by have := hinj _ _ h; omega
  -- frame on old list cells
  have hfr : ∀ u, t + 1 ≤ u → e' (X.cell R (3 * u + 2)) = e (X.cell R (3 * u + 2)) := by
    intro u hu
    have h1 : X.cell R (3 * u + 2) ≠ NA := fun h => by have := hinj _ _ h; omega
    have h2 : X.cell R (3 * u + 2) ≠ HA := fun h => by have := hinj _ _ h; omega
    have h3 : X.cell R (3 * u + 2) ≠ CA := fun h => by have := hinj _ _ h; omega
    simp only [e', Function.update_apply, if_neg h1, if_neg h2, if_neg h3]
  have hlist : ∀ h f, (∀ u ∈ llist e (fun u => X.cell R (3 * u + 2)) h f, t + 1 ≤ u) →
      llist e' (fun u => X.cell R (3 * u + 2)) h f = llist e (fun u => X.cell R (3 * u + 2)) h f :=
    fun h f hm => llist_frame e e' _ f h (fun u hu => hfr u (hm u hu))
  obtain ⟨hl, hc⟩ := hold ρ' hρ'
  rw [rl_step X p t ρ' ht]
  by_cases hr : ρ = ρ'
  · subst hr
    rw [if_pos rfl]
    have eHA : e' HA = (t : ℤ) + 1 := by
      simp only [e']; rw [Function.update_of_ne hCH.symm, Function.update_self]
    have eCA : e' CA = e CA + 1 := by simp only [e']; rw [Function.update_self]
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
      change llist e' _ (e' HA) (f' + 1) = _
      rw [eHA]
      simp only [llist]
      rw [if_neg (by omega)]
      have h1 : ((t : ℤ) + 1 - 1).toNat = t := by omega
      rw [h1]
      have eNA : e' NA = e HA := by
        simp only [e']
        rw [Function.update_of_ne hCN.symm, Function.update_of_ne hHN.symm, Function.update_self]
      change t :: llist e' _ (e' NA) f' = _
      rw [eNA]
      have hf' : (rl X p (t + 1) ρ).length < f' := by simp at hf; omega
      have hold' := hl f' hf'
      rw [hlist _ _ (by rw [hold']; intro u hu; exact (rl_mem X p _ _ u hu).1), hold']
    · change e' CA = _
      rw [eCA, hc]; simp
  · rw [if_neg hr]
    have h1 : X.cell R (3 * ρ') ≠ HA := fun h => by have := hinj _ _ h; omega
    have h2 : X.cell R (3 * ρ') ≠ NA := fun h => by have := hinj _ _ h; omega
    have h3 : X.cell R (3 * ρ') ≠ CA := fun h => by have := hinj _ _ h; omega
    have h4 : X.cell R (3 * ρ' + 1) ≠ HA := fun h => by have := hinj _ _ h; omega
    have h5 : X.cell R (3 * ρ' + 1) ≠ NA := fun h => by have := hinj _ _ h; omega
    have h6 : X.cell R (3 * ρ' + 1) ≠ CA := fun h => by have := hinj _ _ h; omega
    have eH : e' (X.cell R (3 * ρ')) = e (X.cell R (3 * ρ')) := by
      simp only [e', Function.update_apply, if_neg h1, if_neg h2, if_neg h3]
    have eC : e' (X.cell R (3 * ρ' + 1)) = e (X.cell R (3 * ρ' + 1)) := by
      simp only [e', Function.update_apply, if_neg h4, if_neg h5, if_neg h6]
    refine ⟨?_, by rw [eC, hc]⟩
    intro f hf
    rw [eH, hlist _ _ (by rw [hl f hf]; intro u hu; exact (rl_mem X p _ _ u hu).1), hl f hf]

theorem cell_ge_mul (X : QCtx) (k m : ℕ) : m ≤ X.cell k m := by
  unfold QCtx.cell
  have := Nat.le_mul_of_pos_left m (ub_pos X)
  omega

theorem body_step (E : Env) (X : QCtx) (R p : ℕ) (Z2 : ZS) (hw : 0 < X.w) (h23 : Z2.v 23 = p) (h13 : Z2.v 13 = X.ub) (h24 : Z2.v 24 = X.gb + R)
    (hB : ∀ t < X.n, Z2.e (8 + t) = (Bsort X).getD t 0)
    (hBr : ∀ t < X.n, |(Bsort X).getD t 0| < 2 ^ (X.w - 1))
    (hp0 : 0 < p) (hcell : ∀ m ≤ 3 * (p + X.n) + 2, X.cell R m < 2 ^ (X.w - 1))
    (hgb : 8 + X.n ≤ X.gb) :
    ∀ k < X.n, ∀ Z, BInv X R p Z2 k Z → Z.v 25 = k → Z.v 27 = 1 → Z.v 0 = X.n →
      ZRuns E X.w body Z 120 (fun Z' => BInv X R p Z2 (k + 1) Z' ∧ Z'.v 25 = Z.v 25 ∧
        Z'.v 0 = Z.v 0 ∧ Z'.v 27 = Z.v 27) := by
  intro k hk Z hI h25 h27 h0'
  obtain ⟨hIv, hIa, hIe, hIm⟩ := hI
  set t := X.n - 1 - k with ht_def
  have htn : t < X.n := by omega
  have hZ23 : Z.v 23 = p := (hIv 23 (by decide)).trans h23
  have hZ13 : Z.v 13 = X.ub := (hIv 13 (by decide)).trans h13
  have hZ24 : Z.v 24 = X.gb + R := (hIv 24 (by decide)).trans h24
  have hBt : Z.e (8 + t) = (Bsort X).getD t 0 := by
    rw [hIe (8 + t) (fun m h => by have := cell_ge X R m; omega)]; exact hB t htn
  set x := (Bsort X).getD t 0 with hx
  have hxr := abs_lt.mp (hBr t htn)
  set ρ := residue p x with hρ_def
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp0
  have hres : x % (p : ℤ) = (ρ : ℤ) := by
    rw [hρ_def, residue, Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))]
  have hρp : ρ < p := by
    have := Int.emod_lt_of_pos x hpz
    omega
  set Z1 := zsl b1 Z with hZ1
  have hidx : (Z.v 0 - Z.v 25 - Z.v 27 + 8).toNat = 8 + t := by
    rw [h0', h25, h27]; omega
  have hZ1_28 : Z1.v 28 = t := by rw [hZ1, b1_v28, h0', h25, h27]; omega
  have hZ1_30 : Z1.v 30 = x := by rw [hZ1, b1_v30, hidx, hBt]
  have hZ1_23 : Z1.v 23 = p := by rw [hZ1, b1_v Z 23 (by decide), hZ23]
  have hZ1_13 : Z1.v 13 = X.ub := by rw [hZ1, b1_v Z 13 (by decide), hZ13]
  have hZ1_24 : Z1.v 24 = X.gb + R := by rw [hZ1, b1_v Z 24 (by decide), hZ24]
  have hZ1_27 : Z1.v 27 = 1 := by rw [hZ1, b1_v Z 27 (by decide), h27]
  have hZ1_e : Z1.e = Z.e := b1_e Z
  have hZ1_a : Z1.a = Z.a := b1_a Z
  have hb2 : zsl b2 Z1 = (Z1.setv 31 (Z1.v 30 % Z1.v 23)).setv 32 0 :=
    zsl_res 31 30 23 32 (by decide) (by decide) (by decide) (by decide) (by decide) Z1
      (by rw [hZ1_23]; exact hpz)
  set Z3 := zsl b2 Z1 with hZ3
  have hZ3_31 : Z3.v 31 = ρ := by rw [hb2]; simp [hZ1_30, hZ1_23, hres]
  have hZ3_13 : Z3.v 13 = X.ub := by rw [hb2]; simp [hZ1_13]
  have hZ3_24 : Z3.v 24 = X.gb + R := by rw [hb2]; simp [hZ1_24]
  have hZ3_28 : Z3.v 28 = t := by rw [hb2]; simp [hZ1_28]
  have hZ3_27 : Z3.v 27 = 1 := by rw [hb2]; simp [hZ1_27]
  have hZ3_e : Z3.e = Z.e := by rw [hb2]; simp [hZ1_e]
  set HA := X.cell R (3 * ρ) with hHA
  set NA := X.cell R (3 * t + 2) with hNA
  set CA := X.cell R (3 * ρ + 1) with hCA
  have cHA : 3 * Z3.v 31 * Z3.v 13 + Z3.v 24 = (HA : ℤ) := by
    rw [hZ3_31, hZ3_13, hZ3_24, hHA, cell_cast]; push_cast; ring
  have cNA : (3 * Z3.v 28 + 2) * Z3.v 13 + Z3.v 24 = (NA : ℤ) := by
    rw [hZ3_28, hZ3_13, hZ3_24, hNA, cell_cast]; push_cast; ring
  have cCA : 3 * Z3.v 31 * Z3.v 13 + Z3.v 24 + Z3.v 13 = (CA : ℤ) := by
    rw [hZ3_31, hZ3_13, hZ3_24, hCA, cell_cast]; push_cast; ring
  have hinj := cell_inj X R
  have hHN : HA ≠ NA := fun h => by have := hinj _ _ h; omega
  have hCN : CA ≠ NA := fun h => by have := hinj _ _ h; omega
  have hCH : CA ≠ HA := fun h => by have := hinj _ _ h; omega
  have hbe : (zsl body Z).e = Function.update (Function.update (Function.update Z.e NA (Z.e HA)) HA
      ((t : ℤ) + 1)) CA (Z.e CA + 1) := by
    show (zsl b3 Z3).e = _
    rw [b3_e]
    dsimp only
    rw [cCA, cHA, cNA]
    simp only [Int.toNat_natCast, hZ3_e, hZ3_28, hZ3_27]
    rw [Function.update_of_ne hCH, Function.update_of_ne hCN]
  have hbv : ∀ y : Fin NV, y.val < 28 → (zsl body Z).v y = Z.v y :=
    fun y hy => zsl_v_frame body y (body_wv y hy) Z
  have hba : (zsl body Z).a = Z.a := by funext t; exact zsl_a_frame body t (body_wa t) Z
  -- bounds
  have hlt : ∀ m ≤ 3 * (p + X.n) + 2, ((X.cell R m : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    intro m hm; exact_mod_cast hcell m hm
  have hpw : (p : ℤ) < 2 ^ (X.w - 1) := by
    have h1 := hlt (3 * p) (by omega)
    have h2 : p ≤ X.cell R (3 * p) := le_trans (by omega) (cell_ge_mul X R (3 * p))
    have : (p : ℤ) ≤ X.cell R (3 * p) := by exact_mod_cast h2
    linarith
  have hzok : zok X.w body Z := by
    refine ⟨?_, ?_, ?_⟩
    · apply b1_zok
      · rw [h0', h25, h27]; omega
      · have h1 := hlt 0 (by omega)
        have h2 := cell_ge X R 0
        have : ((8 + X.n : ℕ) : ℤ) ≤ X.cell R 0 := by exact_mod_cast le_trans hgb h2
        rw [h0', h25, h27]; push_cast at this; linarith
    · apply zok_res hw 31 30 23 32 (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [hZ1_30]; linarith
      · rw [hZ1_30]; linarith
      · rw [hZ1_23]; exact hpz
      · rw [hZ1_23]; exact hpw
    · show zok X.w b3 Z3
      apply b3_zok
      · rw [cHA]; exact Int.natCast_nonneg _
      · rw [cHA]; exact hlt _ (by omega)
      · rw [cNA]; exact Int.natCast_nonneg _
      · rw [cNA]; exact hlt _ (by omega)
      · rw [cCA]; exact Int.natCast_nonneg _
      · rw [cCA]; exact hlt _ (by omega)
  refine ZRuns.mono (zsl_runs (E := E) body Z hzok (P := fun Z' => Z' = zsl body Z) rfl)
    zcost_body ?_
  rintro Z' rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hbv 25 (by decide), hbv 0 (by decide), hbv 27 (by decide)⟩
  · intro y hy; rw [hbv y (by omega)]; exact hIv y hy
  · rw [hba]; exact hIa
  · intro y hy
    rw [hbe, Function.update_of_ne (hy _), Function.update_of_ne (hy _), Function.update_of_ne (hy _)]
    exact hIe y hy
  · have hk1 : X.n - (k + 1) = t := by omega
    have hk0 : X.n - k = t + 1 := by omega
    rw [hk1, hbe]
    rw [hk0] at hIm
    exact mem_step X R p t htn Z.e hIm

theorem main (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (E : Env) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : ℕ)
    (hj : j < X.JJ) (Z : ZS) (hinv : RunInv X Rl runs dr j Z) (hvJ : Z.v vJ = j)
    (hvONE : Z.v vONE = 1) :
    ZRuns E X.w bkHS Z (200 * shBk X) (BkInv X Rl runs dr j) := by
  set jF : Fin X.JJ := ⟨j, hj⟩ with hjF
  obtain ⟨hprime, -, hp2⟩ := p_mem X Rl runs dr hst jF
  set p := (runs jF).1 with hp_def
  have hp0 : 0 < p := hprime.pos
  obtain ⟨hW, -⟩ := ws_ok X Rl runs dr hst
  obtain ⟨hcell, hMx, hWin, hgb, hw8, hRub⟩ := bounds S hS X hXS j hj p hp2 hW
  have hw : 0 < X.w := by omega
  set R := X.gRun j with hR_def
  have hR4 : 4 ≤ R := by rw [hR_def]; unfold QCtx.gRun; omega
  obtain ⟨hV, hM, hSt, hAns⟩ := hinv
  obtain ⟨hvN, hvW, hvQB, hvNA, hvNB, hvNC, hvJJ, hvKK, hvLL, hvTT, hvSS, hvMX, hvGB, hvUB,
    hvGK⟩ := hV
  obtain ⟨hlow, hPR, hOFF, hC0, hC1, hC2, hfresh, hgub⟩ := hM
  have hlt : ∀ m ≤ 3 * (p + X.n) + 2, ((X.cell R m : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    intro m hm; exact_mod_cast hcell m hm
  have hnw : (X.n : ℤ) < 2 ^ (X.w - 1) := by
    have h1 := hlt X.n (by omega)
    have : (X.n : ℤ) ≤ X.cell R X.n := by exact_mod_cast cell_ge_mul X R X.n
    linarith
  have hjw : (j : ℤ) < 2 ^ (X.w - 1) := by
    have : ((100 + 32 * j + 32 : ℕ) : ℤ) ≤ 2 ^ (X.w - 1) := by
      unfold Win at hWin; exact_mod_cast hWin
    push_cast at this; linarith
  -- prelude
  set Z1 := Z.setv 23 p with hZ1
  set Z2 := Z1.setv 24 ((X.gb : ℤ) + R) with hZ2
  have h1 : ZRuns E X.w (.aget 23 aPR vJ) Z (cA aPR) (fun Z' => Z' = Z1) := by
    apply zsl_runs
    · show 0 ≤ Z.v vJ ∧ Z.v vJ < 2 ^ (X.w - 1) ∧ Win X.w (Z.v vJ).toNat
      rw [hvJ]; exact ⟨by positivity, hjw, by simpa using hWin⟩
    · show Z.setv 23 (Z.a aPR (Z.v vJ).toNat) = Z1
      rw [hvJ, Int.toNat_natCast]
      have := hPR jF
      rw [hZ1]; congr 1
  have h2 : ZRuns E X.w (.add 24 vGB vGK) Z1 1 (fun Z' => Z' = Z2) := by
    apply zsl_runs (s := .add 24 vGB vGK) Z1 trivial
    show Z1.setv 24 (Z1.v vGB + Z1.v vGK) = Z2
    have e1 : Z1.v vGB = X.gb := by rw [hZ1, ZS.setv_v, if_neg (by decide)]; exact hvGB
    have e2 : Z1.v vGK = R := by rw [hZ1, ZS.setv_v, if_neg (by decide)]; exact hvGK
    rw [e1, e2]
  -- Z2 facts
  have hZ2v : ∀ y : Fin NV, y ≠ 23 → y ≠ 24 → Z2.v y = Z.v y := by
    intro y h23 h24; simp [hZ2, hZ1, h23, h24]
  have hZ2e : Z2.e = Z.e := rfl
  have hZ2a : Z2.a = Z.a := rfl
  have hfr : ∀ y, (∀ m, y ≠ X.cell R m) → ∀ Z', BInv X R p Z2 X.n Z' → Z'.e y = Z.e y :=
    fun y hy Z' hI => hI.2.2.1 y hy
  have hB : ∀ t < X.n, Z2.e (8 + t) = (Bsort X).getD t 0 := by
    intro t ht
    rw [hZ2e, hlow (8 + t) (by omega) (by omega)]
    exact (z0_B X Rl runs dr hst hMx hw t ht).1
  have hBr : ∀ t < X.n, |(Bsort X).getD t 0| < 2 ^ (X.w - 1) := by
    intro t ht
    have h := (z0_B X Rl runs dr hst hMx hw t ht).2
    have : (X.Mx : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast hMx
    linarith
  -- the loop
  have hstep := body_step E X R p Z2 hw (by simp [hZ2, hZ1]) (by simp [hZ2, hZ1, hvUB])
    (by simp [hZ2]) hB hBr hp0 hcell hgb
  have hframe : ∀ k Z' (x : Fin NV) (u : ℤ), (x = 25 ∨ x = 26 ∨ x = 27) → BInv X R p Z2 k Z' →
      BInv X R p Z2 k (Z'.setv x u) := by
    intro k Z' x u hx hI
    obtain ⟨hIv, hIa, hIe, hIm⟩ := hI
    refine ⟨?_, hIa, hIe, hIm⟩
    intro y hy
    have hne : y ≠ x := by
      rintro rfl; rcases hx with rfl | rfl | rfl <;> exact absurd hy (by decide)
    rw [ZS.setv_v, if_neg hne]; exact hIv y hy
  have hinv0 : BInv X R p Z2 0 Z2 := by
    refine ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, ?_⟩
    intro ρ hρ
    rw [Nat.sub_zero, rl_end]
    have h0 : ∀ m, Z2.e (X.cell R m) = 0 := fun m => hfresh R le_rfl hRub m
    refine ⟨?_, by rw [h0]; rfl⟩
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    rw [h0]; simp [llist]
  have hZ2n : Z2.v vN = X.n := by rw [hZ2v vN (by decide) (by decide)]; exact hvN
  have hloop := zfor (E := E) (w := X.w) 25 vN 26 27 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) body X.n 120 hnw (BInv X R p Z2) hframe hstep Z2 hinv0 hZ2n
  -- epilogue
  have h4 : ∀ Zl, (BInv X R p Z2 X.n Zl ∧ Zl.v vN = X.n) →
      ZRuns E X.w (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)) Zl 5
        (BkInv X Rl runs dr j) := by
    rintro Zl ⟨hI, -⟩
    obtain ⟨hIv, hIa, hIe, hIm⟩ := hI
    have hc : zcost (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)) ≤ 5 := by
      simp only [zcost]; rw [cC_1]
    refine ZRuns.mono (zsl_runs (E := E) (w := X.w) _ Zl (by simp [zok]) (P := fun Z' => Z' =
      zsl (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)) Zl) rfl) hc ?_
    rintro Zf rfl
    have hfv : ∀ y : Fin NV, y.val < 23 → y ≠ vGK →
        (zsl (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)) Zl).v y = Z.v y := by
      intro y hy hy14
      have h36 : y ≠ 36 := by rintro rfl; exact absurd hy (by decide)
      have : (zsl (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)) Zl).v y = Zl.v y := by
        simp [zsl, hy14, h36]
      rw [this, hIv y (by omega), hZ2v y (by rintro rfl; exact absurd hy (by decide))
        (by rintro rfl; exact absurd hy (by decide))]
    have hf14 : (zsl (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)) Zl).v vGK = R + 1 := by
      have : (zsl (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)) Zl).v vGK = Zl.v vGK + 1 := by
        have h36 : vGK ≠ 36 := by decide
        simp [zsl, h36]
      rw [this, hIv vGK (by decide), hZ2v vGK (by decide) (by decide), hvGK]
    have hfe : (zsl (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)) Zl).e = Zl.e := rfl
    have hfa : (zsl (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)) Zl).a = Z.a := hIa
    set Zf := zsl (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)) Zl with hZf
    have hout : ∀ y, (∀ m, y ≠ X.cell R m) → Zf.e y = Z.e y := fun y hy => by
      rw [hfe]; exact hIe y hy
    have hne : ∀ k m, k < X.ub → k ≠ R → Zf.e (X.cell k m) = Z.e (X.cell k m) := fun k m hk hkR =>
      hout _ (fun m' => cell_ne X k R m m' hk hRub hkR)
    refine ⟨⟨hfv vN (by decide) (by decide) ▸ hvN, hfv vW (by decide) (by decide) ▸ hvW,
      hfv vQB (by decide) (by decide) ▸ hvQB, hfv vNA (by decide) (by decide) ▸ hvNA,
      hfv vNB (by decide) (by decide) ▸ hvNB, hfv vNC (by decide) (by decide) ▸ hvNC,
      hfv vJJ (by decide) (by decide) ▸ hvJJ, hfv vKK (by decide) (by decide) ▸ hvKK,
      hfv vLL (by decide) (by decide) ▸ hvLL, hfv vTT (by decide) (by decide) ▸ hvTT,
      hfv vSS (by decide) (by decide) ▸ hvSS, hfv vMX (by decide) (by decide) ▸ hvMX,
      hfv vGB (by decide) (by decide) ▸ hvGB, hfv vUB (by decide) (by decide) ▸ hvUB,
      by rw [hf14]; push_cast; ring⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, ?_, ?_,
      hfv vJ (by decide) (by decide) ▸ hvJ, hfv vONE (by decide) (by decide) ▸ hvONE, ?_⟩
    · intro k hk1 hk2
      rw [hout k (fun m h => by have := cell_ge X R m; omega)]; exact hlow k hk1 hk2
    · rw [hfa]; exact hPR
    · rw [hfa]; exact hOFF
    · intro v hv; rw [hne 0 _ (by omega) (by omega)]; exact hC0 v hv
    · intro v hv; rw [hne 1 _ (by omega) (by omega)]; exact hC1 v hv
    · intro v hv; rw [hne 2 _ (by omega) (by omega)]; exact hC2 v hv
    · intro k hk hku m; rw [hne k m hku (by omega)]; exact hfresh k (by omega) hku m
    · intro m; rw [hne 3 m (by omega) (by omega)]; exact hSt m
    · rw [hfa]; exact hAns
    · intro h ρ hρ
      have hm := hIm ρ hρ
      rw [Nat.sub_self, rl_zero] at hm
      have hcard : X.bs.toFinset.card = X.n := by
        rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
      have hlen : (bucketIdx X p ρ).length ≤ X.n := by rw [← rl_zero]; exact rl_len X p 0 ρ
      refine ⟨?_, ?_⟩
      · rw [hfe, hcard]; exact hm.1 _ (by omega)
      · rw [hfe]; exact hm.2
  have hcA := cA_le aPR
  have h3 : ∀ Z2', Z2' = Z2 → ZRuns E X.w (.seq (forLoop 25 vN 26 27 body)
      (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip))) Z2' (X.n * (120 + 7) + 12 + 5)
      (BkInv X Rl runs dr j) := by
    rintro _ rfl; exact ZRuns.seq hloop h4
  have h2' : ∀ Z1', Z1' = Z1 → ZRuns E X.w (.seq (.add 24 vGB vGK) (.seq (forLoop 25 vN 26 27 body)
      (.seq (.setc 36 1) (.seq (.add vGK vGK 36) .skip)))) Z1' (1 + (X.n * (120 + 7) + 12 + 5))
      (BkInv X Rl runs dr j) := by
    rintro _ rfl; exact ZRuns.seq h2 h3
  have hall := ZRuns.seq h1 h2'
  unfold bkHS seqs
  refine hall.mono ?_ (fun _ h => h)
  unfold shBk
  linarith

end RS3_QB

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ j < X.JJ, ∀ Z : ZS, RunInv X Rl runs dr j Z → Z.v vJ = j → Z.v vONE = 1 →
        ZRuns E X.w ph Z (k₀ * shBk X) (BkInv X Rl runs dr j) :=
  ⟨RS3_QB.bkHS, RS3_QB.bkHS_free.1, RS3_QB.bkHS_free.2, 200,
    fun X hXS E Rl runs dr hst j hj Z hinv hvJ hvONE =>
      RS3_QB.main S hS X hXS E Rl runs dr hst j hj Z hinv hvJ hvONE⟩
