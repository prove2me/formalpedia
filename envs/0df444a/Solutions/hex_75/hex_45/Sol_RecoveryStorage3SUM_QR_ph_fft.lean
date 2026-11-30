-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.ph_fft
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:26:14.966473+00:00
-- url     : https://prove2.me/submissions/9cb65212-f51d-48a4-87ae-ab080fca0537

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2
import Definitions.hex_0d.hex_6d.Def_RecoveryStorage3SUM_I1U3
import Theorems.hex_bf.hex_22.Thm_RecoveryStorage3SUM_QR_fft_guest
import Theorems.hex_d9.hex_a7.Thm_RecoveryStorage3SUM_QR_addr_fit
import Theorems.hex_e7.hex_3f.Thm_RecoveryStorage3SUM_Variant_asymp_roots

set_option autoImplicit false

namespace RS3_QR5

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

abbrev vB0 : Fin NV := 23
abbrev vS0 : Fin NV := 24
abbrev vLN : Fin NV := 25
abbrev vY0 : Fin NV := 26
abbrev vT : Fin NV := 27
abbrev vMW : Fin NV := 28
abbrev vLG : Fin NV := 29
abbrev vX : Fin NV := 30
abbrev vC : Fin NV := 31
abbrev vTWO : Fin NV := 32
abbrev vI5 : Fin NV := 33
abbrev vN5 : Fin NV := 34
abbrev vCV5 : Fin NV := 35
abbrev vONE5 : Fin NV := 36
abbrev vAD : Fin NV := 37
abbrev vVL : Fin NV := 38

def lgPre : HS := seqs [.setc vTWO 2, .setc vT 2, .add vX vN vT, .setc vLG 0, .setc vONE5 1,
  .setc vT 0, .sub vC vT vX]
def lgBody : HS := seqs [.udiv vX vX vTWO, .add vLG vLG vONE5, .sub vC vT vX]
def lgHS : HS := .seq lgPre (.loop vC lgBody)
def wgHS (bF : ℕ) : HS := .seq (.setc vT bF) (.mul WGV vT vLG)
def mwHS : HS := .seq (.setc vMW 1) (forLoop vI5 WGV vCV5 vONE5 (.add vMW vMW vMW))
def setHS : HS := seqs [.add vB0 vGB vGK, .setc vS0 0, .setc vLN 0, .add vY0 vB0 vUB,
  .add vY0 vY0 vUB]
def w0HS : HS := seqs [.aget vVL aPR vJ, .eset vB0 vVL, .eset vY0 vNA, .add vAD vY0 vUB,
  .add vAD vAD vUB, .eset vAD vNB]
def cpPre : HS := seqs [.setc vT 3, .add vAD vI5 vT, .add vVL vQB vAD, .eget vVL vVL]
def cpPost : HS := seqs [.add vAD vAD vAD, .mul vAD vAD vUB, .add vAD vAD vB0, .eset vAD vVL]
def cpBody : HS := .seq cpPre (.seq (.umod vVL vVL vMW) cpPost)
def cpHS : HS := .seq (.add vN5 vNA vNB) (forLoop vI5 vN5 vCV5 vONE5 cpBody)
def trF : HS := trPW vB0 vS0 vLN vY0 vB0 vUB
def fblk : N.A.Blk := ⟨N.A.rdT trF, N.A.wrT trF, .setc EOUT 0, N.A.cnZero⟩
def preHS (bF : ℕ) : HS := .seq lgHS (.seq (wgHS bF) (.seq mwHS (.seq setHS (.seq w0HS cpHS))))
def fftCode (bF : ℕ) : HS := .seq (preHS bF) (.seq (N.A.interpA fblk mainHS.prog) (.add vGK vGK vONE))

def noCoin : HS → Bool
  | .coin _ _ => false
  | .seq a b => noCoin a && noCoin b
  | .ite _ a b => noCoin a && noCoin b
  | .loop _ b => noCoin b
  | _ => true

theorem noCoin_ok : ∀ s : HS, noCoin s = true → s.CoinFree := by
  intro s; induction s <;> simp_all [noCoin, HS.CoinFree]

theorem mainHS_coinFree : mainHS.CoinFree := noCoin_ok _ (by decide)

theorem fftCode_coinFree (bF : ℕ) : (fftCode bF).CoinFree := by
  have h := N.A.interpA_coinFree fblk mainHS.prog (by simp [fblk, trF, N.A.rdT, trPW, HS.CoinFree])
    (by simp [fblk, trF, N.A.wrT, trPW, HS.CoinFree]) (by simp [fblk, HS.CoinFree])
    (by simp [fblk, N.A.cnZero, HS.CoinFree])
  simp [fftCode, preHS, lgHS, lgPre, lgBody, wgHS, mwHS, setHS, w0HS, cpHS, cpBody, cpPre, cpPost,
    forLoop, seqs, HS.CoinFree, h]

theorem fftCode_evalFree (bF : ℕ) : (fftCode bF).EvalFree := by
  have h := N.A.interpA_evalFree fblk mainHS.prog (by simp [fblk, trF, N.A.rdT, trPW, HS.EvalFree])
    (by simp [fblk, trF, N.A.wrT, trPW, HS.EvalFree]) (by simp [fblk, HS.EvalFree])
    (by simp [fblk, N.A.cnZero, HS.EvalFree])
  simp [fftCode, preHS, lgHS, lgPre, lgBody, wgHS, mwHS, setHS, w0HS, cpHS, cpBody, cpPre, cpPost,
    forLoop, seqs, HS.EvalFree, h]

theorem cell_ne (X : QCtx) {k k' m m' : ℕ} (hk : k < X.ub) (hk' : k' < X.ub) (h : k ≠ k') :
    X.cell k m ≠ X.cell k' m' := by
  intro e
  unfold QCtx.cell at e
  have e2 : k + X.ub * m = k' + X.ub * m' := by omega
  have := congrArg (· % X.ub) e2
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at this
  exact h this

theorem cell_ge (X : QCtx) (k m : ℕ) : X.gb ≤ X.cell k m := by unfold QCtx.cell; omega

theorem ub_ge (X : QCtx) : 5 ≤ X.ub := by unfold QCtx.ub; omega

theorem gRun_lt (X : QCtx) {j : ℕ} (hj : j < X.JJ) : X.gRun j + 2 ≤ X.ub := by
  unfold QCtx.gRun QCtx.ub
  have : j * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
      X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

theorem gRun_ge (X : QCtx) (j : ℕ) : 4 ≤ X.gRun j := by unfold QCtx.gRun; omega

theorem llist_congr (e e' : ℕ → ℤ) (nx : ℕ → ℕ) (he : ∀ t, e' (nx t) = e (nx t)) :
    ∀ f h, llist e' nx h f = llist e nx h f := by
  intro f
  induction f with
  | zero => intro h; rfl
  | succ f ih => intro h; simp only [llist, he, ih]

section inv
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : ℕ)

noncomputable def B0X : ℕ := X.gb + (X.gRun j + 1)

def Jm (Z : ZS) : Prop :=
  VarsOK X Rl (X.gRun j + 1) Z ∧ MemOK X Rl runs dr (X.gRun j + 2) Z.e Z.a ∧
    StampBd X (j * X.cs.length) Z.e ∧ AnsAfter X Rl runs dr j Z.a ∧
    Z.v vJ = j ∧ Z.v vONE = 1 ∧ Bk X runs j Z.e

def Jf (Z : ZS) : Prop :=
  Jm X Rl runs dr j Z ∧ Z.v vB0 = B0X X j ∧ Z.v vS0 = 0 ∧ Z.v vLN = 0 ∧
    Z.v vY0 = ((B0X X j + 2 * X.ub : ℕ) : ℤ)

theorem varsOK_fr (g : ℕ) {Z Z' : ZS} (h : VarsOK X Rl g Z)
    (hv : ∀ y : Fin NV, (y : ℕ) < 23 → Z'.v y = Z.v y) : VarsOK X Rl g Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨by rw [hv vN (by decide)]; exact h1, by rw [hv vW (by decide)]; exact h2,
    by rw [hv vQB (by decide)]; exact h3, by rw [hv vNA (by decide)]; exact h4,
    by rw [hv vNB (by decide)]; exact h5, by rw [hv vNC (by decide)]; exact h6,
    by rw [hv vJJ (by decide)]; exact h7, by rw [hv vKK (by decide)]; exact h8,
    by rw [hv vLL (by decide)]; exact h9, by rw [hv vTT (by decide)]; exact h10,
    by rw [hv vSS (by decide)]; exact h11, by rw [hv vMX (by decide)]; exact h12,
    by rw [hv vGB (by decide)]; exact h13, by rw [hv vUB (by decide)]; exact h14,
    by rw [hv vGK (by decide)]; exact h15⟩

theorem bkInv_fr {Z Z' : ZS} (h : BkInv X Rl runs dr j Z)
    (hv : ∀ y : Fin NV, (y : ℕ) < 23 → Z'.v y = Z.v y) (ha : Z'.a = Z.a) (he : Z'.e = Z.e) :
    BkInv X Rl runs dr j Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨varsOK_fr X Rl _ h1 hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha, he]; exact h2
  · rw [he]; exact h3
  · rw [ha]; exact h4
  · rw [hv vJ (by decide)]; exact h5
  · rw [hv vONE (by decide)]; exact h6
  · rw [he]; exact h7

theorem bkInv_jm (hj : j < X.JJ) {Z : ZS} (h : BkInv X Rl runs dr j Z) : Jm X Rl runs dr j Z := by
  obtain ⟨h1, ⟨m1, m2, m3, m4, m5, m6, m7, _⟩, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, ⟨m1, m2, m3, m4, m5, m6, fun k hk => m7 k (by omega), gRun_lt X hj⟩, h3, h4, h5, h6,
    h7⟩

theorem jm_fr (hj : j < X.JJ) {Z Z' : ZS} (h : Jm X Rl runs dr j Z)
    (hv : ∀ y : Fin NV, (y : ℕ) < 23 → Z'.v y = Z.v y) (ha : ∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t)
    (he : ∀ n, (∀ m, n ≠ X.cell (X.gRun j + 1) m) → Z'.e n = Z.e n) : Jm X Rl runs dr j Z' := by
  obtain ⟨h1, ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩, h3, h4, h5, h6, h7⟩ := h
  have hub := ub_ge X
  have hg := gRun_lt X hj
  have hg4 := gRun_ge X j
  have hreg : ∀ k m, k < X.ub → k ≠ X.gRun j + 1 → Z'.e (X.cell k m) = Z.e (X.cell k m) :=
    fun k m hk hne => he _ (fun m' => cell_ne X hk (by omega) hne)
  have hPR := ha aPR (by decide)
  have hOP := ha aOFFP (by decide)
  have hOT := ha aOFFT (by decide)
  have hAN := ha aANS (by decide)
  refine ⟨varsOK_fr X Rl _ h1 hv, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, m8⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    rw [he k (fun m e => by have := cell_ge X (X.gRun j + 1) m; omega)]; exact m1 k hk1 hk2
  · intro j'; rw [hPR]; exact m2 j'
  · intro j' k i; rw [hOP, hOT]; exact m3 j' k i
  · intro v hv'; rw [hreg 0 _ (by omega) (by omega)]; exact m4 v hv'
  · intro v hv'; rw [hreg 1 _ (by omega) (by omega)]; exact m5 v hv'
  · intro v hv'; rw [hreg 2 _ (by omega) (by omega)]; exact m6 v hv'
  · intro k hk hk' m; rw [hreg k m hk' (by omega)]; exact m7 k hk hk' m
  · intro m; rw [hreg 3 m (by omega) (by omega)]; exact h3 m
  · intro i hi; rw [hAN]; exact h4 i hi
  · rw [hv vJ (by decide)]; exact h5
  · rw [hv vONE (by decide)]; exact h6
  · intro hj' ρ hρ
    obtain ⟨b1, b2⟩ := h7 hj' ρ hρ
    have hk : X.gRun j < X.ub := by omega
    refine ⟨?_, ?_⟩
    · rw [llist_congr Z.e Z'.e _ (fun t => hreg _ _ hk (by omega)), hreg _ _ hk (by omega)]
      exact b1
    · rw [hreg _ _ hk (by omega)]; exact b2

theorem jf_fr (hj : j < X.JJ) {Z Z' : ZS} (h : Jf X Rl runs dr j Z)
    (hv : ∀ y : Fin NV, (y : ℕ) < 27 → Z'.v y = Z.v y) (ha : ∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t)
    (he : ∀ n, (∀ m, n ≠ X.cell (X.gRun j + 1) m) → Z'.e n = Z.e n) : Jf X Rl runs dr j Z' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨jm_fr X Rl runs dr j hj h1 (fun y hy => hv y (by omega)) ha he,
    by rw [hv vB0 (by decide)]; exact h2, by rw [hv vS0 (by decide)]; exact h3,
    by rw [hv vLN (by decide)]; exact h4, by rw [hv vY0 (by decide)]; exact h5⟩

end inv

end RS3_QR5

namespace RS3_QR5

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

theorem setv_ne' (Z : ZS) (x y : Fin NV) (u : ℤ) (h : (y : ℕ) ≠ (x : ℕ)) :
    (Z.setv x u).v y = Z.v y := by
  simp [ZS.setv_v, show y ≠ x from fun e => h (congrArg Fin.val e)]

theorem zumodM {E : Env} {w wg : ℕ} (hw : wg < w) (x y m : Fin NV) (Z : ZS)
    (hM : Z.v m = 2 ^ wg) :
    ZRuns E w (.umod x y m) Z 1 (fun Z' => Z' = Z.setv x (Z.v y % 2 ^ wg)) := by
  intro c
  refine ⟨1, _, c, HExec.umod x y m (Z.emb w) c, ⟨rfl, Z.setv x (Z.v y % 2 ^ wg), ?_, rfl⟩, le_rfl⟩
  rw [ZS.emb_setv]
  congr 1
  show iv w (Z.v y) % iv w (Z.v m) = _
  rw [hM, N.iv_umod_pow hw]

theorem zig_inj' {a b : ℤ} (h : zig a = zig b) : a = b := by
  unfold zig at h; split_ifs at h <;> omega

theorem zig_le' {wa : ℕ} (hwa : 1 ≤ wa) {z : ℤ} (hz : InGr wa z) : (zig z : ℤ) ≤ 2 ^ wa := by
  obtain ⟨h1, h2⟩ := hz
  have e : (2:ℤ) ^ wa = 2 * 2 ^ (wa - 1) := by rw [← pow_succ']; congr 1; omega
  have : (zig z : ℤ) = if 0 ≤ z then 2 * z else -2 * z - 1 := by unfold zig; split_ifs <;> omega
  rw [this]; split_ifs <;> omega

theorem zig_nat (k : ℕ) : zig (k : ℤ) = 2 * k := by simp [zig]

def Fr23 (Z Z' : ZS) : Prop := Z'.a = Z.a ∧ Z'.e = Z.e ∧ ∀ y : Fin NV, (y : ℕ) < 23 → Z'.v y = Z.v y

theorem Fr23.trans {Z1 Z2 Z3 : ZS} (h1 : Fr23 Z1 Z2) (h2 : Fr23 Z2 Z3) : Fr23 Z1 Z3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun y hy => (h2.2.2 y hy).trans (h1.2.2 y hy)⟩

section stages
variable {E : Env} {w : ℕ}

theorem lg_runs (hw : 0 < w) (n : ℕ) (hn : ((n : ℤ) + 2) < 2 ^ (w - 1)) (Z : ZS)
    (hZ : Z.v vN = n) :
    ZRuns E w lgHS Z (zcost lgPre + ((Nat.log 2 (n + 2) + 1) * (zcost lgBody + 5) + 5))
      (fun Z' => Fr23 Z Z' ∧ Z'.v vLG = ((Nat.log 2 (n + 2) + 1 : ℕ) : ℤ)) := by
  set L := Nat.log 2 (n + 2) + 1 with hL
  let Inv : ZS → Prop := fun Z' => Fr23 Z Z' ∧ Z'.v vT = 0 ∧ Z'.v vTWO = 2 ∧ Z'.v vONE5 = 1 ∧
    ∃ k : ℕ, k ≤ L ∧ Z'.v vLG = k ∧ Z'.v vX = (((n + 2) / 2 ^ k : ℕ) : ℤ) ∧ Z'.v vC = -Z'.v vX
  let μ : ZS → ℕ := fun Z' => L - (Z'.v vLG).toNat
  have H1 : ZRuns E w lgPre Z (zcost lgPre) (fun Z' => Inv Z' ∧ μ Z' = L) := by
    refine zsl_runs lgPre Z (by simp [lgPre, seqs, zok]) ?_
    have hd : ∀ y : Fin NV, (y : ℕ) < 27 → lgPre.wv y = false := by decide
    refine ⟨⟨⟨rfl, rfl, fun y hy => zsl_v_frame _ y (hd y (by omega)) Z⟩, ?_, ?_, ?_, 0, by omega,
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
  refine (zwhile vC lgBody Inv μ (zcost lgBody) ?_ ?_ Z1 hI1).mono le_rfl ?_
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
    have hx0 : (0:ℤ) ≤ Z'.v vX := by rw [hx]; positivity
    have hxw : Z'.v vX < 2 ^ (w - 1) := by
      have h1 : ((n + 2) / 2 ^ k : ℕ) ≤ n + 2 := Nat.div_le_self _ _
      have h2 : (((n + 2) / 2 ^ k : ℕ) : ℤ) ≤ n + 2 := by exact_mod_cast h1
      rw [hx]; linarith
    refine zsl_runs lgBody Z' (by
      simp only [lgBody, seqs, zok, true_and, and_true, h2]
      exact ⟨hx0, hxw, by norm_num, by linarith⟩) ?_
    have ediv : Z'.v vX / 2 = (((n + 2) / 2 ^ (k + 1) : ℕ) : ℤ) := by
      rw [hx, pow_succ, ← Nat.div_div_eq_div_mul]; push_cast; rfl
    have hd : ∀ y : Fin NV, (y : ℕ) < 27 → lgBody.wv y = false := by decide
    refine ⟨⟨⟨hF.1, hF.2.1, fun y hy => (zsl_v_frame _ y (hd y (by omega)) Z').trans (hF.2.2 y hy)⟩,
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

theorem wg_runs (bF L : ℕ) (Z : ZS) (hL : Z.v vLG = L) :
    ZRuns E w (wgHS bF) Z (zcost (wgHS bF)) (fun Z' => Fr23 Z Z' ∧ Z'.v WGV = (bF * L : ℕ)) := by
  have hd0 : ∀ y : Fin NV, (y : ℕ) < 27 → (decide (vT = y) || decide (WGV = y)) = false := by
    decide
  refine zsl_runs _ Z (by simp [wgHS, zok]) ⟨⟨rfl, rfl, fun y hy =>
    zsl_v_frame (wgHS bF) y (hd0 y (by omega)) Z⟩, ?_⟩
  simp +decide [wgHS, zsl, hL, WGV]

theorem mw_runs (wg : ℕ) (hwg : (wg : ℤ) < 2 ^ (w - 1)) (Z : ZS) (hW : Z.v WGV = wg) :
    ZRuns E w mwHS Z (zcost (.setc vMW 1 : HS) + (wg * (1 + 7) + 12))
      (fun Z' => Fr23 Z Z' ∧ Z'.v WGV = wg ∧ Z'.v vMW = 2 ^ wg) := by
  let Inv : ℕ → ZS → Prop := fun k Z' => Fr23 Z Z' ∧ Z'.v WGV = wg ∧ Z'.v vMW = 2 ^ k
  have H1 : ZRuns E w (.setc vMW 1) Z (zcost (.setc vMW 1 : HS)) (Inv 0) := by
    refine zsl_runs (.setc vMW 1) Z trivial ⟨⟨rfl, rfl, fun y hy => ?_⟩, ?_, ?_⟩
    · simp only [zsl]; rw [setv_ne' _ _ _ _ (by show (y : ℕ) ≠ 28; omega)]
    · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]; exact hW
    · simp [zsl]
  refine (ZRuns.seq H1 (fun Z1 h1 => zfor vI5 WGV vCV5 vONE5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ wg 1 hwg Inv
      (by
        rintro k Z' x u hx ⟨hF, hg, hm⟩
        have hx' : (x : ℕ) = 33 ∨ (x : ℕ) = 35 ∨ (x : ℕ) = 36 := by
          rcases hx with rfl | rfl | rfl <;> decide
        refine ⟨⟨hF.1, hF.2.1, fun y hy => ?_⟩, ?_, ?_⟩
        · rw [setv_ne' _ _ _ _ (by omega)]; exact hF.2.2 y hy
        · rw [setv_ne' _ _ _ _ (by show 39 ≠ (x : ℕ); omega)]; exact hg
        · rw [setv_ne' _ _ _ _ (by show 28 ≠ (x : ℕ); omega)]; exact hm)
      (by
        rintro k - Z' ⟨hF, hg, hm⟩ - - -
        refine zsl_runs (.add vMW vMW vMW) Z' trivial ⟨⟨⟨hF.1, hF.2.1, fun y hy => ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
        · simp only [zsl]; rw [setv_ne' _ _ _ _ (by show (y : ℕ) ≠ 28; omega)]; exact hF.2.2 y hy
        · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]; exact hg
        · simp [zsl, hm, pow_succ]; ring
        · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]
        · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]
        · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)])
      Z1 h1 (by rw [h1.2.1]))).mono le_rfl (fun Z' h => h.1)

end stages

end RS3_QR5

namespace RS3_QR5

attribute [local irreducible] RecoveryStorage3SUM.QR.QCtx.W RecoveryStorage3SUM.QR.QCtx.ws
  RecoveryStorage3SUM.QR.QCtx.gb B0X

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

section img
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : ℕ)

def IM (wg : ℕ) (ws : List ℤ) (k : ℕ) (Z : ZS) : Prop :=
  ∀ z : ℤ, InGr wg z → Z.e (B0X X j + X.ub * zig z) =
    if 0 ≤ z ∧ z < k then ws.getD z.toNat 0 % 2 ^ wg else 0

theorem B0X_cell (m : ℕ) : B0X X j + X.ub * m = X.cell (X.gRun j + 1) m := by
  unfold B0X QCtx.cell; ring

theorem im_zero (hj : j < X.JJ) (wg : ℕ) (ws : List ℤ) {Z : ZS}
    (hM : MemOK X Rl runs dr (X.gRun j + 1) Z.e Z.a) : IM X j wg ws 0 Z := by
  intro z _
  rw [if_neg (by omega), B0X_cell]
  exact hM.2.2.2.2.2.2.1 (X.gRun j + 1) le_rfl (by have := gRun_lt X hj; omega) _

theorem im_step {wg : ℕ} {ws : List ℤ} (k : ℕ) (hk : InGr wg (k : ℤ)) {Z Z' : ZS} (u : ℤ)
    (h : IM X j wg ws k Z)
    (he : ∀ n, Z'.e n = if n = B0X X j + X.ub * zig (k : ℤ) then u else Z.e n)
    (hu : u = ws.getD k 0 % 2 ^ wg) : IM X j wg ws (k + 1) Z' := by
  have hU : 1 ≤ X.ub := by have := ub_ge X; omega
  intro z hz
  rw [he]
  by_cases h1 : B0X X j + X.ub * zig z = B0X X j + X.ub * zig (k : ℤ)
  · have hzk : z = k := zig_inj' (Nat.eq_of_mul_eq_mul_left (n := X.ub) (by omega) (Nat.add_left_cancel h1))
    subst hzk
    rw [if_pos h1, if_pos ⟨by positivity, by push_cast; omega⟩, hu]; simp
  · rw [if_neg h1, h z hz]
    have hzk : z ≠ k := fun e => h1 (by rw [e])
    by_cases h2 : 0 ≤ z ∧ z < k
    · rw [if_pos h2, if_pos ⟨h2.1, by push_cast; omega⟩]
    · rw [if_neg h2, if_neg (by push_cast; omega)]

end img

theorem storedWords_mul (W w : ℕ) (hw : 0 < w) : storedWords w (W * w) = W := by
  unfold storedWords
  have : W * w + w - 1 = (w - 1) + w * W := by
    rw [Nat.mul_comm]; omega
  rw [this, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega)]; simp

theorem Z0_query (X : QCtx) (hw : 0 < X.w) (q : ℕ) :
    X.Z0.e (X.W + 1 + q) = (BitVec.ofInt X.w (X.qi.getD q 0)).toInt := by
  show (X.m0 ((X.W + 1 + q : ℕ) : ℤ)).toInt = _
  have hsl : storedWords X.w (storedLength X.mP) = X.W := by
    unfold storedLength QCtx.W QCtx.ws; rw [X.hsto.1]; exact storedWords_mul _ _ hw
  unfold QCtx.m0 queryMemory
  rw [if_neg (by omega), if_neg (by omega), hsl, if_neg (by push_cast; omega)]
  congr 3
  simp only [Int.toNat_natCast]; omega

theorem bmod_mod (v : ℤ) {w wg : ℕ} (h : wg ≤ w) :
    (BitVec.ofInt w v).toInt % 2 ^ wg = v % 2 ^ wg := by
  rw [BitVec.toInt_ofInt]
  have hd : (2:ℤ) ^ wg ∣ ((2 ^ w : ℕ) : ℤ) := by push_cast; exact pow_dvd_pow 2 h
  rw [← Int.emod_emod_of_dvd _ hd, Int.bmod_emod, Int.emod_emod_of_dvd _ hd]

theorem qi_getD (X : QCtx) (k : ℕ) (hk : k < X.as'.length + X.bs'.length) (p : ℤ) :
    X.qi.getD (k + 3) 0 = (p :: (X.as'.length : ℤ) :: (X.bs'.length : ℤ) :: (X.as' ++ X.bs')).getD
      (k + 3) 0 := by
  unfold QCtx.qi queryInput
  simp only [List.getD_cons_succ]
  exact List.getD_append _ _ _ _ (by simp; omega)

theorem cpPre_sem (Z : ZS) : (zsl cpPre Z).v vVL = Z.e (Z.v vQB + (Z.v vI5 + 3)).toNat ∧
    (zsl cpPre Z).v vAD = Z.v vI5 + 3 ∧ (zsl cpPre Z).e = Z.e := by
  simp only [cpPre, seqs, zsl, ZS.setv_v, ZS.setv_e, vT, vAD, vVL, vI5, vQB, Fin.reduceEq, if_true, if_false]
  exact ⟨trivial, trivial, trivial⟩
theorem cpPre_zok {w : ℕ} (Z : ZS) (h0 : 0 ≤ Z.v vQB + (Z.v vI5 + 3))
    (h1 : Z.v vQB + (Z.v vI5 + 3) < 2 ^ (w - 1)) : zok w cpPre Z := by
  simp only [cpPre, seqs, zok, zsl, ZS.setv_v, vT, vAD, vVL, vI5, vQB, Fin.reduceEq, if_true, if_false, true_and, and_true]
  exact ⟨h0, h1⟩
theorem cpPost_sem (Z : ZS) (n : ℕ) : (zsl cpPost Z).e n =
    if n = ((Z.v vAD + Z.v vAD) * Z.v vUB + Z.v vB0).toNat then Z.v vVL else Z.e n := by
  simp only [cpPost, seqs, zsl, ZS.setv_v, ZS.sete_e, ZS.setv_e, ZS.sete_v, vB0, vAD, vVL, vUB, Fin.reduceEq, if_true, if_false]
theorem cpPost_zok {w : ℕ} (Z : ZS) (h0 : 0 ≤ (Z.v vAD + Z.v vAD) * Z.v vUB + Z.v vB0)
    (h1 : (Z.v vAD + Z.v vAD) * Z.v vUB + Z.v vB0 < 2 ^ (w - 1)) : zok w cpPost Z := by
  simp only [cpPost, seqs, zok, zsl, ZS.setv_v, vB0, vAD, vVL, vUB, Fin.reduceEq, if_true, if_false, true_and, and_true]
  exact ⟨h0, h1⟩
theorem w0_sem (Z : ZS) (n : ℕ) : (zsl w0HS Z).e n =
    if n = (Z.v vY0 + Z.v vUB + Z.v vUB).toNat then Z.v vNB else if n = (Z.v vY0).toNat then Z.v vNA
    else if n = (Z.v vB0).toNat then Z.a aPR (Z.v vJ).toNat else Z.e n := by
  simp only [w0HS, seqs, zsl, ZS.setv_v, ZS.sete_e, ZS.setv_e, ZS.sete_v, ZS.setv_a, ZS.sete_a, vB0, vAD, vVL, vUB, vY0, vNA, vNB, vJ, Fin.reduceEq, if_true, if_false]
theorem w0_zok {w : ℕ} (Z : ZS) (h0 : 0 ≤ Z.v vJ) (h1 : Z.v vJ < 2 ^ (w - 1)) (h2 : Win w (Z.v vJ).toNat)
    (h3 : 0 ≤ Z.v vB0) (h4 : Z.v vB0 < 2 ^ (w - 1)) (h5 : 0 ≤ Z.v vY0) (h6 : Z.v vY0 + Z.v vUB + Z.v vUB < 2 ^ (w - 1))
    (h7 : 0 ≤ Z.v vUB) : zok w w0HS Z := by
  simp only [w0HS, seqs, zok, zsl, ZS.setv_v, ZS.sete_v, vB0, vAD, vVL, vUB, vY0, vNA, vNB, vJ, Fin.reduceEq, if_true, if_false, true_and, and_true]
  refine ⟨⟨h0, h1, h2⟩, ⟨h3, h4⟩, ⟨h5, by linarith⟩, by linarith, h6⟩

section st
variable {E : Env} (X : QCtx) (Rl : List ℤ)
  (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : ℕ)

def gws (p : ℕ) : List ℤ := (p : ℤ) :: (X.as'.length : ℤ) :: (X.bs'.length : ℤ) :: (X.as' ++ X.bs')

theorem set_runs (Z : ZS) (hV : VarsOK X Rl (X.gRun j + 1) Z) :
    ZRuns E X.w setHS Z (zcost setHS) (fun Z' => Fr23 Z Z' ∧ Z'.v WGV = Z.v WGV ∧
      Z'.v vMW = Z.v vMW ∧ Z'.v vB0 = B0X X j ∧ Z'.v vS0 = 0 ∧ Z'.v vLN = 0 ∧
      Z'.v vY0 = ((B0X X j + 2 * X.ub : ℕ) : ℤ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, h14, h15⟩ := hV
  have hd : ∀ y : Fin NV, ((y : ℕ) < 23 ∨ 27 ≤ (y : ℕ)) → setHS.wv y = false := by decide
  refine zsl_runs _ Z (by simp [setHS, seqs, zok]) ⟨⟨rfl, rfl, fun y hy =>
    zsl_v_frame _ y (hd y (by omega)) Z⟩, zsl_v_frame _ _ (hd _ (by decide)) Z,
    zsl_v_frame _ _ (hd _ (by decide)) Z, ?_, ?_, ?_, ?_⟩
  · simp +decide [setHS, seqs, zsl, h13, h15, B0X]
  · simp +decide [setHS, seqs, zsl]
  · simp +decide [setHS, seqs, zsl]
  · simp +decide [setHS, seqs, zsl, h13, h14, h15, B0X]; ring

theorem IM_congr {wg : ℕ} {ws : List ℤ} {k : ℕ} {Z Z' : ZS} (he : Z'.e = Z.e)
    (h : IM X j wg ws k Z) : IM X j wg ws k Z' := by
  intro z hz; rw [he]; exact h z hz

end st

end RS3_QR5

namespace RS3_QR5

attribute [local irreducible] RecoveryStorage3SUM.QR.QCtx.W RecoveryStorage3SUM.QR.QCtx.ws
  RecoveryStorage3SUM.QR.QCtx.gb B0X RecoveryStorage3SUM.QR.QCtx.ub
  RecoveryStorage3SUM.QR.QCtx.gRun

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

section st
variable {E : Env} (X : QCtx) (Rl : List ℤ)
  (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : ℕ)

theorem w0_runs (hj : j < X.JJ) (wg p : ℕ) (hp : (runs ⟨j, hj⟩).1 = p) (hwg : 1 ≤ wg)
    (hpw : p < 2 ^ wg) (hla : X.as'.length < 2 ^ wg) (hlb : X.bs'.length < 2 ^ wg)
    (h3 : (3 : ℤ) ≤ 2 ^ (wg - 1)) (hwin : Win X.w j)
    (hτ : ((B0X X j + 4 * X.ub : ℕ) : ℤ) < 2 ^ (X.w - 1)) (Z : ZS)
    (hB : BkInv X Rl runs dr j Z) (hP : Z.v vB0 = B0X X j ∧ Z.v vS0 = 0 ∧ Z.v vLN = 0 ∧
      Z.v vY0 = ((B0X X j + 2 * X.ub : ℕ) : ℤ)) (hWG : Z.v WGV = wg) (hMW : Z.v vMW = 2 ^ wg) :
    ZRuns E X.w w0HS Z (zcost w0HS) (fun Z' => Jf X Rl runs dr j Z' ∧ Z'.v WGV = wg ∧
      Z'.v vMW = 2 ^ wg ∧ IM X j wg (gws X p) 3 Z') := by
  obtain ⟨hV, hM, hS, hA, hJ, hO, hBk⟩ := hB
  obtain ⟨-, -, -, h4, h5, -, -, -, -, -, -, -, -, h14, -⟩ := id hV
  obtain ⟨hb0, hs0, hl0, hy0⟩ := hP
  have hPR : Z.a aPR j = p := by rw [← hp]; exact hM.2.1 ⟨j, hj⟩
  have hwin' := hwin
  unfold Win at hwin'
  have hjw : (j : ℤ) < 2 ^ (X.w - 1) := by
    have h' : ((100 + 32 * j + 32 : ℕ) : ℤ) ≤ 2 ^ (X.w - 1) := by exact_mod_cast hwin'
    push_cast at h'; linarith
  have hτ' : (B0X X j : ℤ) + 4 * X.ub < 2 ^ (X.w - 1) := by exact_mod_cast hτ
  have hd : ∀ y : Fin NV, ((y : ℕ) < 27 ∨ (y : ℕ) = 28 ∨ 39 ≤ (y : ℕ)) → w0HS.wv y = false := by decide
  have hok : zok X.w w0HS Z := w0_zok Z (by simp only [hJ]; exact Int.natCast_nonneg _) (by simp only [hJ]; exact hjw)
    (by rw [hJ, Int.toNat_natCast]; exact hwin) (by simp only [hb0]; exact Int.natCast_nonneg _)
    (by simp only [hb0]; have : (0:ℤ) ≤ X.ub := Int.natCast_nonneg _
        linarith) (by simp only [hy0]; exact Int.natCast_nonneg _)
    (by simp only [hy0, h14]; push_cast; linarith) (by simp only [h14]; exact Int.natCast_nonneg _)
  have e1 : (((B0X X j + 2 * X.ub : ℕ) : ℤ) + X.ub + X.ub).toNat =
      B0X X j + X.ub * zig ((2 : ℕ) : ℤ) := by rw [zig_nat]; omega
  have e2 : (((B0X X j + 2 * X.ub : ℕ) : ℤ)).toNat = B0X X j + X.ub * zig ((1 : ℕ) : ℤ) := by
    rw [zig_nat]; omega
  have e3 : ((B0X X j : ℕ) : ℤ).toNat = B0X X j + X.ub * zig ((0 : ℕ) : ℤ) := by
    rw [zig_nat]; omega
  have he : ∀ n, (zsl w0HS Z).e n = if n = B0X X j + X.ub * zig ((2 : ℕ) : ℤ) then
      (X.bs'.length : ℤ) else if n = B0X X j + X.ub * zig ((1 : ℕ) : ℤ) then (X.as'.length : ℤ)
      else if n = B0X X j + X.ub * zig ((0 : ℕ) : ℤ) then (p : ℤ) else Z.e n := by
    intro n
    rw [w0_sem, hy0, h14, e1, e2, hb0, e3, hJ, Int.toNat_natCast, h4, h5, hPR]
  have hpos : (0:ℤ) < 2 ^ (wg - 1) := by positivity
  have hIM : IM X j wg (gws X p) 3 (zsl w0HS Z) := by
    have i0 := im_zero X Rl runs dr j hj wg (gws X p) hM
    have i1 := im_step X j 0 (by constructor <;> push_cast <;> linarith) (Z' := Z.sete _ p) p i0
      (fun n => ZS.sete_e _ _ _ _)
      (by simp [gws, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hpw : (p : ℤ) < 2 ^ wg)])
    have i2 := im_step X j 1 (by constructor <;> push_cast <;> linarith)
      (Z' := (Z.sete _ p).sete _ (X.as'.length : ℤ)) _ i1 (fun n => ZS.sete_e _ _ _ _)
      (by simp [gws, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hla : (X.as'.length : ℤ) < 2 ^ wg)])
    have i3 := im_step X j 2 (by constructor <;> push_cast <;> linarith)
      (Z' := ((Z.sete _ p).sete _ (X.as'.length : ℤ)).sete _ (X.bs'.length : ℤ)) _ i2
      (fun n => ZS.sete_e _ _ _ _)
      (by simp [gws, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlb : (X.bs'.length : ℤ) < 2 ^ wg)])
    refine IM_congr X j ?_ i3
    funext n; rw [he]; simp only [ZS.sete_e]
  refine zsl_runs _ Z hok ⟨?_, ?_, ?_, hIM⟩
  · refine jf_fr X Rl runs dr j hj (Z := Z) ⟨bkInv_jm X Rl runs dr j hj ⟨hV, hM, hS, hA, hJ, hO, hBk⟩,
      hb0, hs0, hl0, hy0⟩ (fun y hy => zsl_v_frame _ y (hd y (by omega)) Z)
      (fun t _ => zsl_a_frame _ t (by revert t; decide) Z) ?_
    intro n hn
    rw [he, if_neg (fun h => hn _ (h.trans (B0X_cell X j _))),
      if_neg (fun h => hn _ (h.trans (B0X_cell X j _))),
      if_neg (fun h => hn _ (h.trans (B0X_cell X j _)))]
  · rw [zsl_v_frame _ _ (hd _ (by decide)) Z, hWG]
  · rw [zsl_v_frame _ _ (hd _ (by decide)) Z, hMW]

end st

end RS3_QR5

namespace RS3_QR5

attribute [local irreducible] RecoveryStorage3SUM.QR.QCtx.W RecoveryStorage3SUM.QR.QCtx.ws
  RecoveryStorage3SUM.QR.QCtx.gb B0X RecoveryStorage3SUM.QR.QCtx.ub
  RecoveryStorage3SUM.QR.QCtx.gRun

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

section st
variable {E : Env} (X : QCtx) (Rl : List ℤ)
  (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : ℕ)

def cpCost : ℕ := zcost cpPre + (1 + zcost cpPost)

theorem cp_runs (hj : j < X.JJ) (wg p : ℕ) (hwg : 1 ≤ wg) (hwgw : wg < X.w)
    (hlen : ((3 + X.as'.length + X.bs'.length : ℕ) : ℤ) ≤ 2 ^ (wg - 1))
    (hgb : (X.gb : ℤ) < 2 ^ (X.w - 1))
    (hτ : ∀ z, InGr wg z → ((B0X X j + X.ub * zig z : ℕ) : ℤ) < 2 ^ (X.w - 1)) (Z : ZS)
    (h0 : Jf X Rl runs dr j Z ∧ Z.v WGV = wg ∧ Z.v vMW = 2 ^ wg ∧ IM X j wg (gws X p) 3 Z) :
    ZRuns E X.w cpHS Z (zcost (.add vN5 vNA vNB : HS) +
      ((X.as'.length + X.bs'.length) * (cpCost + 7) + 12))
      (fun Z' => Jf X Rl runs dr j Z' ∧ Z'.v WGV = wg ∧
        IM X j wg (gws X p) (3 + X.as'.length + X.bs'.length) Z') := by
  have hw : 0 < X.w := by omega
  set N := X.as'.length + X.bs'.length with hNdef
  let Inv : ℕ → ZS → Prop := fun k Z' => Jf X Rl runs dr j Z' ∧ Z'.v WGV = wg ∧
    Z'.v vMW = 2 ^ wg ∧ IM X j wg (gws X p) (3 + k) Z'
  have hW' : WGV = (39 : Fin NV) := rfl
  have hwgl : (2:ℤ) ^ (wg - 1) < 2 ^ (X.w - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hN : (N : ℤ) < 2 ^ (X.w - 1) := by
    have : ((3 + N : ℕ) : ℤ) ≤ 2 ^ (wg - 1) := by rw [hNdef]; push_cast at hlen ⊢; linarith
    push_cast at this; linarith
  obtain ⟨hJf, hg, hm, hI⟩ := h0
  have hV := hJf.1.1
  obtain ⟨-, -, -, h4, h5, -, -, -, -, -, -, -, -, -, -⟩ := hV
  have H1 : ZRuns E X.w (.add vN5 vNA vNB : HS) Z (zcost (.add vN5 vNA vNB : HS))
      (fun Z1 => Inv 0 Z1 ∧ Z1.v vN5 = N) := by
    refine zsl_runs (.add vN5 vNA vNB) Z trivial ⟨⟨jf_fr X Rl runs dr j hj hJf (fun y hy => ?_) (fun _ _ => rfl)
      (fun _ _ => rfl), ?_, ?_, hI⟩, ?_⟩
    · simp only [zsl]; rw [setv_ne' _ _ _ _ (by show (y : ℕ) ≠ 34; omega)]
    · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]; exact hg
    · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]; exact hm
    · simp [zsl, h4, h5, hNdef]
  refine (ZRuns.seq H1 (fun Z1 h1 => (zfor vI5 vN5 vCV5 vONE5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) cpBody N cpCost hN Inv ?_ ?_ Z1 h1.1 h1.2).mono le_rfl
    (fun Z' h => ⟨h.1.1, h.1.2.1, by have := h.1.2.2.2; rwa [← Nat.add_assoc] at this⟩))).mono
    le_rfl (fun _ h => h)
  · rintro k Z' x u hx ⟨hJ', hg', hm', hI'⟩
    have hx' : (x : ℕ) = 33 ∨ (x : ℕ) = 35 ∨ (x : ℕ) = 36 := by
      rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨jf_fr X Rl runs dr j hj hJ' (fun y hy => setv_ne' _ _ _ _ (by omega)) (fun _ _ => rfl)
      (fun _ _ => rfl), ?_, ?_, hI'⟩
    · rw [setv_ne' _ _ _ _ (by show 39 ≠ (x : ℕ); omega)]; exact hg'
    · rw [setv_ne' _ _ _ _ (by show 28 ≠ (x : ℕ); omega)]; exact hm'
  · rintro k hk Z' ⟨hJ', hg', hm', hI'⟩ hi hone hn
    have hV' := hJ'.1.1
    obtain ⟨-, -, hQB, -, -, -, -, -, -, -, -, -, -, h14, -⟩ := hV'
    have hb0 := hJ'.2.1
    have hmem := hJ'.1.2.1.1
    have hsrc : X.W + 1 + (k + 3) < X.gb := by unfold QCtx.gb; omega
    have hsw : ((X.W + 1 + (k + 3) : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
      have : ((X.W + 1 + (k + 3) : ℕ) : ℤ) < X.gb := by exact_mod_cast hsrc
      linarith
    have hkg : InGr wg ((k + 3 : ℕ) : ℤ) := by
      constructor
      · have : (0:ℤ) < 2 ^ (wg - 1) := by positivity
        push_cast; linarith
      · push_cast at hlen ⊢; omega
    have hval : Z'.e (X.W + 1 + (k + 3)) % 2 ^ wg = (gws X p).getD (k + 3) 0 % 2 ^ wg := by
      rw [hmem _ (by omega) hsrc, Z0_query X hw, bmod_mod _ hwgw.le, qi_getD X k hk]; rfl
    obtain ⟨s1, s2, s3⟩ := cpPre_sem Z'
    have hd : ∀ y : Fin NV, ((y : ℕ) < 27 ∨ (y : ℕ) = 28 ∨ (y : ℕ) = 33 ∨ (y : ℕ) = 34 ∨
        (y : ℕ) = 36 ∨ (y : ℕ) = 39) → cpPre.wv y = false ∧ cpPost.wv y = false ∧ y ≠ vVL := by
      decide
    have f1 : ∀ y : Fin NV, cpPre.wv y = false → (zsl cpPre Z').v y = Z'.v y :=
      fun y h => zsl_v_frame _ y h Z'
    have hpre1 : (zsl cpPre Z').v vVL = Z'.e (X.W + 1 + (k + 3)) := by
      rw [s1, hQB, hi, show ((X.W : ℤ) + 1 + ((k : ℤ) + 3)).toNat = X.W + 1 + (k + 3) by omega]
    have hpreM : (zsl cpPre Z').v vMW = 2 ^ wg := by rw [f1 _ (by decide)]; exact hm'
    have hpreAD : (zsl cpPre Z').v vAD = k + 3 := by rw [s2, hi]
    have hpreB0 : (zsl cpPre Z').v vB0 = B0X X j := by rw [f1 _ (by decide)]; exact hb0
    have hpreUB : (zsl cpPre Z').v RecoveryStorage3SUM.QR.vUB = X.ub := by
      rw [f1 _ (by decide)]; exact h14
    generalize hZ1 : zsl cpPre Z' = Z1 at hpre1 hpreM hpreAD hpreB0 hpreUB s3
    have q5 : (Z1.setv vVL (Z1.v vVL % 2 ^ wg)).e = Z'.e := s3
    have haddr : ((Z1.setv vVL (Z1.v vVL % 2 ^ wg)).v vAD + (Z1.setv vVL (Z1.v vVL % 2 ^ wg)).v vAD)
        * (Z1.setv vVL (Z1.v vVL % 2 ^ wg)).v RecoveryStorage3SUM.QR.vUB +
        (Z1.setv vVL (Z1.v vVL % 2 ^ wg)).v vB0 =
        ((B0X X j + X.ub * zig ((k + 3 : ℕ) : ℤ) : ℕ) : ℤ) := by
      rw [setv_ne' _ _ _ _ (by decide), setv_ne' _ _ _ _ (by decide), setv_ne' _ _ _ _ (by decide),
        hpreAD, hpreUB, hpreB0, zig_nat]; push_cast; ring
    have q4 : (Z1.setv vVL (Z1.v vVL % 2 ^ wg)).v vVL = Z1.v vVL % 2 ^ wg := by simp
    generalize hZ2 : Z1.setv vVL (Z1.v vVL % 2 ^ wg) = Z2 at q5 haddr q4
    have he3 : ∀ n, (zsl cpPost Z2).e n = if n = B0X X j + X.ub * zig ((k + 3 : ℕ) : ℤ) then
        Z1.v vVL % 2 ^ wg else Z'.e n := by
      intro n; rw [cpPost_sem, haddr, Int.toNat_natCast, q4, q5]
    have hfr : ∀ y : Fin NV, ((y : ℕ) < 27 ∨ (y : ℕ) = 28 ∨ (y : ℕ) = 33 ∨ (y : ℕ) = 34 ∨
        (y : ℕ) = 36 ∨ (y : ℕ) = 39) → (zsl cpPost Z2).v y = Z'.v y := by
      intro y hy
      obtain ⟨d1, d2, d3⟩ := hd y hy
      rw [zsl_v_frame _ y d2, ← hZ2, ZS.setv_v, if_neg d3, ← hZ1, f1 y d1]
    have hfa : ∀ t, (zsl cpPost Z2).a t = Z'.a t := by
      intro t
      rw [zsl_a_frame _ t (by revert t; decide), ← hZ2, ZS.setv_a, ← hZ1,
        zsl_a_frame _ t (by revert t; decide)]
    refine ZRuns.seq (zsl_runs cpPre Z' (cpPre_zok Z' (by simp only [hQB, hi]; omega)
      (by simp only [hQB, hi]; push_cast at hsw; linarith)) (P := fun Z1' => Z1' = Z1) hZ1)
      (fun Z1' h1 => ?_)
    subst h1
    refine ZRuns.seq (zumodM hwgw vVL vVL vMW Z1' hpreM) (fun Z2' h2 => ?_)
    rw [hZ2] at h2
    subst h2
    refine zsl_runs cpPost Z2' (cpPost_zok Z2' (by simp only [haddr]; exact Int.natCast_nonneg _)
      (by simp only [haddr]; exact hτ _ hkg)) ⟨⟨?_, ?_, ?_, ?_⟩, hfr _ (by decide), hfr _ (by decide),
      hfr _ (by decide)⟩
    · exact jf_fr X Rl runs dr j hj hJ' (fun y hy => hfr y (by omega)) (fun t _ => hfa t)
        (fun n hn => by rw [he3, if_neg (fun h => hn _ (h.trans (B0X_cell X j _)))])
    · rw [hfr _ (by decide)]; exact hg'
    · rw [hfr _ (by decide)]; exact hm'
    · have := im_step X j (k + 3) hkg (Z := Z') (Z' := zsl cpPost Z2') _
        (by simpa [Nat.add_comm] using hI') he3 (by rw [hpre1, hval])
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this

end st

end RS3_QR5

namespace RS3_QR5

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RS3_RR.N.A

theorem τPW_zz (B0 U : ℕ) (z : ℤ) : τPW B0 0 0 (B0 + 2 * U) B0 U z = B0 + U * zig z := by
  unfold τPW
  split_ifs with h1 h2 h3
  · subst h1; simp [zig]
  · omega
  · have : z = 1 := by simpa using h3
    subst this; simp [zig]; ring
  · rfl

theorem zig_le'' {wa : ℕ} (hwa : 1 ≤ wa) {z : ℤ} (hz : InGr wa z) : (zig z : ℤ) ≤ 2 ^ wa := by
  obtain ⟨h1, h2⟩ := hz
  have e : (2:ℤ) ^ wa = 2 * 2 ^ (wa - 1) := by rw [← pow_succ']; congr 1; omega
  have : (zig z : ℤ) = if 0 ≤ z then 2 * z else -2 * z - 1 := by unfold zig; split_ifs <;> omega
  rw [this]; split_ifs <;> omega

theorem zig_inj'' {a b : ℤ} (h : zig a = zig b) : a = b := by
  unfold zig at h; split_ifs at h <;> omega

section ctx
variable {E : Env} {wh wg : ℕ} {J : ZS → Prop} {B0 U : ℕ}

theorem trF_spec (hwg : 1 ≤ wg) (hW : 2 * wg + 2 ≤ wh)
    (hJp : ∀ Z, J Z → Z.v vB0 = B0 ∧ Z.v vS0 = 0 ∧ Z.v vLN = 0 ∧ Z.v vY0 = (B0 + 2 * U : ℕ) ∧
      Z.v RecoveryStorage3SUM.QR.vUB = U) :
    ∀ Z z, J Z → InGr wg z → Z.v TIN = z →
      ZRuns E wh trF Z 40 (fun Z' => Z'.v TOUT = ((B0 + U * zig z : ℕ) : ℤ) ∧ Agr Z Z' ∧
        Z'.v TV = Z.v TV) := by
  intro Z z hJ hz hin
  obtain ⟨h1, h2, h3, h4, h5⟩ := hJp Z hJ
  refine (trPW_spec' (E := E) hW hwg (by decide) (X0 := B0) (S0 := 0) (LN := 0) (Y0 := B0 + 2 * U)
    (B0 := B0) (U := U) (by push_cast; positivity) Z z h1 (by rw [h2]; rfl) (by rw [h3]; rfl) h4 h1
    h5 hz hin).mono le_rfl ?_
  rintro Z' ⟨e1, e2, e3⟩
  exact ⟨by rw [e1, τPW_zz], e2, e3⟩

def fCtx (E : Env) (wh wg : ℕ) (J : ZS → Prop) (B0 U : ℕ) (hwg : 1 ≤ wg) (hW : 2 * wg + 2 ≤ wh)
    (hU : 1 ≤ U) (hA : (B0 : ℤ) + U * 2 ^ wg < 2 ^ (wh - 1))
    (hJp : ∀ Z, J Z → Z.v vB0 = B0 ∧ Z.v vS0 = 0 ∧ Z.v vLN = 0 ∧ Z.v vY0 = (B0 + 2 * U : ℕ) ∧
      Z.v RecoveryStorage3SUM.QR.vUB = U)
    (jframe : ∀ Z Z', J Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) →
      (∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t) → Z'.e = Z.e → J Z')
    (hJw : ∀ Z z (u : ℤ), J Z → InGr wg z → J (Z.sete (B0 + U * zig z) u)) : N.A.ICtx where
  E := E
  wh := wh
  wg := wg
  wa := wg
  J := J
  img := fun Z z => Z.e (B0 + U * zig z)
  rdB := rdT trF
  wrB := wrT trF
  cT := 42
  evB := .setc EOUT 0
  cE := 2
  cnB := cnZero
  cN := 2
  ωc := fun _ => 0
  Ng := 0
  fg := fun _ => 0
  hwg := hwg
  hwa := le_rfl
  hW := hW
  hcT := by decide
  img_fr := fun Z Z' _ he => by simp only [he]
  jframe := jframe
  rd := by
    have hb : ∀ z, InGr wg z → ((B0 + U * zig z : ℕ) : ℤ) < 2 ^ (wh - 1) := by
      intro z hz
      have := zig_le'' hwg hz
      have h2 : (U : ℤ) * zig z ≤ U * 2 ^ wg := mul_le_mul_of_nonneg_left this (by positivity)
      push_cast; linarith
    exact rdT_spec (τ := fun z => B0 + U * zig z) (trF_spec hwg hW hJp) hb
  wr := by
    have hb : ∀ z, InGr wg z → ((B0 + U * zig z : ℕ) : ℤ) < 2 ^ (wh - 1) := by
      intro z hz
      have := zig_le'' hwg hz
      have h2 : (U : ℤ) * zig z ≤ U * 2 ^ wg := mul_le_mul_of_nonneg_left this (by positivity)
      push_cast; linarith
    exact wrT_spec (τ := fun z => B0 + U * zig z) (trF_spec hwg hW hJp) hb
      (fun z z' _ _ h => zig_inj'' (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)))
      (fun Z Z' hJ hv ha he => jframe Z Z' hJ hv (fun t _ => by rw [ha]) he) hJw
  ev := by
    intro Z x hJ _ _ _
    have hfr : ∀ y : Fin NV, (y : ℕ) < 40 → (Z.setv EOUT 0).v y = Z.v y := fun y hy => by
      simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; exact absurd hy (by decide))]
    refine (zsl_runs (.setc EOUT 0) Z trivial ⟨?_, fun y _ _ hy => ?_, fun t _ => rfl,
      fun z _ => rfl, jframe Z _ hJ hfr (fun _ _ => rfl) rfl⟩).mono
      (by simp [zcost, cC_0]) (fun _ h => h)
    · simp [zsl, evalV]
    · simp only [zsl, ZS.setv_v]; rw [if_neg hy]
  cn := cnZero_cn (fun Z z => Z.e (B0 + U * zig z)) J (fun Z Z' _ he => by simp only [he])
    (fun Z Z' hJ hv ha he => jframe Z Z' hJ hv (fun t _ => by rw [ha]) he)

theorem interp_runs (hwg : 1 ≤ wg) (hW : 2 * wg + 2 ≤ wh) (hU : 1 ≤ U)
    (hA : (B0 : ℤ) + U * 2 ^ wg < 2 ^ (wh - 1))
    (hJp : ∀ Z, J Z → Z.v vB0 = B0 ∧ Z.v vS0 = 0 ∧ Z.v vLN = 0 ∧ Z.v vY0 = (B0 + 2 * U : ℕ) ∧
      Z.v RecoveryStorage3SUM.QR.vUB = U)
    (jframe : ∀ Z Z', J Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) →
      (∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t) → Z'.e = Z.e → J Z')
    (hJw : ∀ Z z (u : ℤ), J Z → InGr wg z → J (Z.sete (B0 + U * zig z) u))
    (hops : ∀ I ∈ mainHS.prog, OpsOK wg I) (hwin : Win wh mainHS.prog.length) {t : ℕ}
    (htb : (t : ℤ) ≤ 2 ^ (wh - 2)) {mg mg' : ℤ → BitVec wg}
    (hrun : oexec 0 (fun _ => 0) mainHS.prog (fun _ => 0) t 0 0 mg = some mg') {Zs : ZS}
    (hJ : J Zs) (hG : ∀ z, InGr wg z → Zs.e (B0 + U * zig z) = ((mg z).toNat : ℤ))
    (hWG : Zs.v WGV = wg) :
    ZRuns E wh (interpA fblk mainHS.prog) Zs
      (N.setupNCost wg mainHS.prog + (t * (3 * 42 + 2 + 2 + 245) + 5))
      (fun Z' => J Z' ∧ ∀ z, InGr wg z → Z'.e (B0 + U * zig z) = ((mg' z).toNat : ℤ)) := by
  intro c
  obtain ⟨gf, -, H⟩ := interpA_run (fCtx E wh wg J B0 U hwg hW hU hA hJp jframe hJw) mainHS.prog
    hops hwin htb hrun hJ hG hWG c
  unfold ZRC at H
  exact H.mono le_rfl (fun A' c' ⟨Z', hA', hc, _, hi, hj⟩ => ⟨hc, Z', hA', hj, hi⟩)

end ctx

end RS3_QR5

namespace RS3_QR5

attribute [local irreducible] RecoveryStorage3SUM.QR.QCtx.W RecoveryStorage3SUM.QR.QCtx.ws
  RecoveryStorage3SUM.QR.QCtx.gb B0X

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

section pre
variable {E : Env} (X : QCtx) (Rl : List ℤ)
  (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : ℕ)

noncomputable def preCost (bF wg : ℕ) : ℕ :=
  (zcost lgPre + (X.lgn * (zcost lgBody + 5) + 5)) + (zcost (wgHS bF) +
    ((zcost (.setc vMW 1 : HS) + (wg * (1 + 7) + 12)) + (zcost setHS + (zcost w0HS +
    (zcost (.add vN5 vNA vNB : HS) + ((X.as'.length + X.bs'.length) * (cpCost + 7) + 12))))))

theorem pre_runs (hj : j < X.JJ) (bF wg p : ℕ) (hwgd : wg = bF * X.lgn)
    (hp : (runs ⟨j, hj⟩).1 = p) (hwg : 1 ≤ wg) (hwgw : wg < X.w)
    (hn : ((X.n : ℤ) + 2) < 2 ^ (X.w - 1)) (hwgl : (wg : ℤ) < 2 ^ (X.w - 1))
    (hpw : p < 2 ^ wg) (hla : X.as'.length < 2 ^ wg) (hlb : X.bs'.length < 2 ^ wg)
    (h3 : (3 : ℤ) ≤ 2 ^ (wg - 1))
    (hlen : ((3 + X.as'.length + X.bs'.length : ℕ) : ℤ) ≤ 2 ^ (wg - 1))
    (hwin : Win X.w j) (hgb : (X.gb : ℤ) < 2 ^ (X.w - 1))
    (hτ4 : ((B0X X j + 4 * X.ub : ℕ) : ℤ) < 2 ^ (X.w - 1))
    (hτ : ∀ z, InGr wg z → ((B0X X j + X.ub * zig z : ℕ) : ℤ) < 2 ^ (X.w - 1))
    (Z : ZS) (hB : BkInv X Rl runs dr j Z) :
    ZRuns E X.w (preHS bF) Z (preCost X bF wg) (fun Z' => Jf X Rl runs dr j Z' ∧ Z'.v WGV = wg ∧
      IM X j wg (gws X p) (3 + X.as'.length + X.bs'.length) Z') := by
  have hw : 0 < X.w := by omega
  refine ZRuns.seq (lg_runs hw X.n hn Z hB.1.1) (fun Z1 h1 => ?_)
  obtain ⟨hF1, hL1⟩ := h1
  have hB1 := bkInv_fr X Rl runs dr j hB hF1.2.2 hF1.1 hF1.2.1
  refine ZRuns.seq (wg_runs bF X.lgn Z1 hL1) (fun Z2 h2 => ?_)
  obtain ⟨hF2, hW2⟩ := h2
  have hB2 := bkInv_fr X Rl runs dr j hB1 hF2.2.2 hF2.1 hF2.2.1
  refine ZRuns.seq (mw_runs wg hwgl Z2 (by rw [hW2, hwgd])) (fun Z3 h3' => ?_)
  obtain ⟨hF3, hW3, hM3⟩ := h3'
  have hB3 := bkInv_fr X Rl runs dr j hB2 hF3.2.2 hF3.1 hF3.2.1
  refine ZRuns.seq (set_runs X Rl j Z3 hB3.1) (fun Z4 h4 => ?_)
  obtain ⟨hF4, hW4, hM4, p1, p2, p3, p4⟩ := h4
  have hB4 := bkInv_fr X Rl runs dr j hB3 hF4.2.2 hF4.1 hF4.2.1
  refine ZRuns.seq (w0_runs X Rl runs dr j hj wg p hp hwg hpw hla hlb h3 hwin hτ4 Z4 hB4
    ⟨p1, p2, p3, p4⟩ (hW4.trans hW3) (hM4.trans hM3)) (fun Z5 h5 => ?_)
  exact cp_runs X Rl runs dr j hj wg p hwg hwgw hlen hgb hτ Z5 h5

end pre

end RS3_QR5

namespace RS3_QR5

attribute [local irreducible] RecoveryStorage3SUM.QR.QCtx.W RecoveryStorage3SUM.QR.QCtx.ws
  RecoveryStorage3SUM.QR.QCtx.gb B0X

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

theorem opsOK_main (wg : ℕ) (h : opBoundQ mainHS.prog ≤ wg) : ∀ I ∈ mainHS.prog, OpsOK wg I := by
  intro I hI
  apply OpsOK_of_opsz
  have h1 : opAbsQ I ≤ (mainHS.prog.map opAbsQ).sum := List.le_sum_of_mem (List.mem_map_of_mem hI)
  have h2 : opsz I = opAbsQ I := by
    rcases I with I | ⟨i, j⟩
    · cases I <;> rfl
    · rfl
  unfold opBoundQ at h; omega

theorem prog_len : mainHS.prog.length ≤ 100000 := by decide +kernel

theorem loadWords_IM {wg : ℕ} (ws : List ℤ) (z : ℤ) :
    (((loadWords wg ws z).toNat : ℕ) : ℤ) =
      if 0 ≤ z ∧ z < ws.length then ws.getD z.toNat 0 % 2 ^ wg else 0 := by
  unfold loadWords
  split_ifs with h1 h2 h2
  · omega
  · simp
  · rw [BitVec.toNat_ofInt]; push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem varsOK_gk (X : QCtx) (Rl : List ℤ) (g : ℕ) (Z : ZS) (h : VarsOK X Rl g Z)
    (hone : Z.v vONE = 1) : VarsOK X Rl (g + 1) (Z.setv vGK (Z.v vGK + Z.v vONE)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp +decide only [ZS.setv_v, if_false, if_true] <;> first | assumption | (rw [h15, hone]; push_cast; ring)

theorem prime_range (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) :
    X.cfg.n0 < X.as.length ∧ X.Rp ≤ (runs j).1 ∧ (runs j).1 < 2 * X.Rp ∧ (runs j).1.Prime := by
  have hwf := X.hwf
  rw [hst] at hwf
  obtain ⟨h0, -, -, -, h5, -⟩ := hwf
  have := h5 j
  unfold passingAttemptsP attemptSpaceP primeSpaceP at this
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at this
  exact ⟨h0, this.1.1.1.1, this.1.1.1.2, this.1.1.2⟩

theorem len_le_a (X : QCtx) : X.as'.length ≤ X.n := by
  have h1 := List.toFinset_card_of_nodup X.hq.as'_nodup
  have h2 : X.as'.toFinset ⊆ X.as.toFinset := fun a ha =>
    List.mem_toFinset.2 (X.hq.as'_subset a (List.mem_toFinset.1 ha))
  have h3 := Finset.card_le_card h2
  have h4 := List.toFinset_card_le X.as
  rw [X.hleg.as_length] at h4; omega

theorem len_le_b (X : QCtx) : X.bs'.length ≤ X.n := by
  have h1 := List.toFinset_card_of_nodup X.hq.bs'_nodup
  have h2 : X.bs'.toFinset ⊆ X.bs.toFinset := fun a ha =>
    List.mem_toFinset.2 (X.hq.bs'_subset a (List.mem_toFinset.1 ha))
  have h3 := Finset.card_le_card h2
  have h4 := List.toFinset_card_le X.bs
  rw [X.hleg.bs_length] at h4; omega

theorem rp_le (X : QCtx) (hc : 0 < X.cfg.c) (hac : 2 * X.cfg.a ≤ X.cfg.c) (h1 : 1 ≤ X.as.length) :
    X.Rp ≤ X.n ^ 2 * X.lgn ^ 3 := by
  have := (RecoveryStorage3SUM.Variant.asymp_roots X.cfg.a X.cfg.c X.as.length hc hac h1).2.2.2.2.2.2
  have h' : RecoveryStorage3SUM.Variant.rootP X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) ≤
      X.as.length ^ 2 := by exact_mod_cast this
  unfold QCtx.Rp RecoveryStorage3SUM.Variant.Cfg.Rp
  rw [X.hleg.as_length] at h' ⊢
  exact Nat.mul_le_mul_right _ h'

theorem arithW (n L w wg bF bQ gb ub B0 j : ℕ) (hL : L = Nat.log 2 (n + 2) + 1) (hwg : wg = bF * L)
    (hbF : 200 ≤ bF) (hw : (16 * bQ + 16 * bF + 128) * L ≤ w)
    (hA : (gb + ub) * 2 ^ (8 * (bQ + bF) * L) < 2 ^ (w - 2)) (hub : 5 ≤ ub) (hB0 : B0 ≤ gb + ub)
    (hj : j < ub) :
    n + 2 < 2 ^ L ∧ L ≤ n + 2 ∧ n + 2 < 2 ^ (w - 1) ∧ wg < 2 ^ (w - 1) ∧ wg < w ∧ 2 * wg + 2 ≤ w ∧
    5 * L + 1 ≤ wg - 1 ∧ 100 + 32 * j + 32 ≤ 2 ^ (w - 1) ∧ 100 + 32 * 100000 + 32 ≤ 2 ^ (w - 1) ∧
    gb < 2 ^ (w - 1) ∧ B0 + 4 * ub < 2 ^ (w - 1) ∧ B0 + ub * 2 ^ wg < 2 ^ (w - 1) ∧
    2 ^ (10 * L + 20) ≤ 2 ^ (w - 2) := by
  have hL1 : 1 ≤ L := by omega
  have hn : n + 2 < 2 ^ L := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hLn : L ≤ n + 2 := by have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega); omega
  have e1 : (16 * bQ + 16 * bF + 128) * L = 16 * (bQ * L) + 16 * (bF * L) + 128 * L := by ring
  have e2 : 8 * (bQ + bF) * L = 8 * (bQ * L) + 8 * (bF * L) := by ring
  have h200 : 200 * L ≤ bF * L := Nat.mul_le_mul_right _ hbF
  rw [e2] at hA
  rw [e1] at hw
  subst hwg
  have hw2 : 2 ≤ w := by omega
  have hpw : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    rw [show w - 1 = (w - 2) + 1 by omega, pow_succ]; ring
  have hAK : (gb + ub) * 2 ^ 8 ≤ (gb + ub) * 2 ^ (8 * (bQ * L) + 8 * (bF * L)) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hKpos : 2 ^ (8 * (bQ * L) + 8 * (bF * L)) ≤ (gb + ub) * 2 ^ (8 * (bQ * L) + 8 * (bF * L)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hwgK : 2 ^ (bF * L) ≤ 2 ^ (8 * (bQ * L) + 8 * (bF * L)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLw : 2 ^ L ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwgw : 2 ^ (bF * L) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwg2 : bF * L < 2 ^ (bF * L) := Nat.lt_two_pow_self
  have h22 : 2 ^ 22 ≤ 2 ^ (8 * (bQ * L) + 8 * (bF * L)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h10 : 2 ^ (10 * L + 20) ≤ 2 ^ (8 * (bQ * L) + 8 * (bF * L)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hub2 : ub * 2 ^ (bF * L) ≤ (gb + ub) * 2 ^ (8 * (bQ * L) + 8 * (bF * L)) := Nat.mul_le_mul (by omega) hwgK
  refine ⟨hn, hLn, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega⟩

theorem arithP (n L p Rp H kp : ℕ) (hn : n + 2 < 2 ^ L) (hLn : L ≤ n + 2) (hp : p < 2 * Rp)
    (hR : Rp ≤ n ^ 2 * L ^ 3) :
    p < 2 ^ (5 * L + 1) ∧ p ≤ max H 2 * (n + 2) ^ max kp 5 ∧
    100000 * (n + p * (Nat.log 2 (p + 1) + 1)) ≤ 2 ^ (10 * L + 20) := by
  have h1 : n ^ 2 * L ^ 3 ≤ (n + 2) ^ 5 := by
    calc n ^ 2 * L ^ 3 ≤ (n + 2) ^ 2 * (n + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hLn _)
      _ = (n + 2) ^ 5 := by ring
  have h2 : (n + 2) ^ 5 < 2 ^ (5 * L) := by
    rw [show 2 ^ (5 * L) = (2 ^ L) ^ 5 by rw [← pow_mul, mul_comm]]
    exact Nat.pow_lt_pow_left hn (by norm_num)
  have hp5 : p < 2 ^ (5 * L + 1) := by rw [pow_succ]; omega
  have hpH : p ≤ max H 2 * (n + 2) ^ max kp 5 := by
    have h3 : (n + 2) ^ 5 ≤ (n + 2) ^ max kp 5 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have h4 := Nat.mul_le_mul (le_max_right H 2) h3
    omega
  have hlog : Nat.log 2 (p + 1) + 1 ≤ 2 ^ (5 * L + 1) := by
    have := Nat.log_lt_self 2 (show p + 1 ≠ 0 by omega); omega
  have hpp : p * (Nat.log 2 (p + 1) + 1) ≤ 2 ^ (5 * L + 1) * 2 ^ (5 * L + 1) :=
    Nat.mul_le_mul (by omega) hlog
  have e : 2 ^ (5 * L + 1) * 2 ^ (5 * L + 1) * 2 ^ 18 = 2 ^ (10 * L + 20) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hL5 : 2 ^ L ≤ 2 ^ (5 * L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hone : 1 ≤ 2 ^ (5 * L + 1) := Nat.one_le_two_pow
  have hnL : 2 ^ (5 * L + 1) ≤ 2 ^ (5 * L + 1) * 2 ^ (5 * L + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨hp5, hpH, ?_⟩
  omega

theorem arithC {c0 K0 Y bF L A F t SN wg zl zb zw zs zset zw0 zad cp zgk : ℕ} (hL : 1 ≤ L)
    (hwg : wg = bF * L) (hc0 : zl + zb + zw + zs + zset + zw0 + zad + cp + zgk + 100 ≤ c0)
    (hY : Y = 100001 * (10 * bF + 1000200)) (hK0 : c0 + 8 * bF + Y + 400 ≤ K0)
    (hSN : SN ≤ 100001 * (10 * wg + 1000200)) (ht : t ≤ F) :
    (zl + (L * (zb + 5) + 5)) + (zw + ((zs + (wg * (1 + 7) + 12)) + (zset + (zw0 + (zad +
      (A * (cp + 7) + 12)))))) + (SN + (t * (3 * 42 + 2 + 2 + 245) + 5) + zgk) ≤
      K0 * (A + L + 1 + F) := by
  subst hwg hY
  have f1 : A * (cp + 7) ≤ K0 * A := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have g1 : L * (zb + 5) ≤ c0 * L := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have g2 : 10 * (bF * L) + 1000200 ≤ (10 * bF + 1000200) * L := by
    have : 1000200 ≤ 1000200 * L := Nat.le_mul_of_pos_right _ hL
    rw [add_mul]; linarith
  have g3 : SN ≤ 100001 * (10 * bF + 1000200) * L := by
    rw [mul_assoc]; exact hSN.trans (Nat.mul_le_mul_left _ g2)
  have g4 : (c0 + 8 * bF + 100001 * (10 * bF + 1000200) + 400) * L ≤ K0 * L := Nat.mul_le_mul_right _ hK0
  have f3 : t * (3 * 42 + 2 + 2 + 245) ≤ K0 * F := by
    have : 400 * F ≤ K0 * F := Nat.mul_le_mul_right _ (by omega)
    omega
  have e : K0 * (A + L + 1 + F) = K0 * A + K0 * L + K0 + K0 * F := by ring
  rw [e]; nlinarith [f1, g1, g3, g4, f3]

theorem t_le (X : QCtx) (p la lb : ℕ) (hp : 1 ≤ p) (hp2 : p ≤ 2 * X.Rp) (ha : la ≤ X.n)
    (hb : lb ≤ X.n) : mainCost p la lb + 1 ≤ fftSteps X := by
  have h := time_bound X.n p la lb hp ha hb
  have hpr : (p : ℝ) ≤ 2 * (X.Rp : ℝ) := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hlog : Real.log ((p : ℝ) + 1) ≤ Real.log (2 * (X.Rp : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl0 : 0 ≤ Real.log ((p : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hm : (p : ℝ) * Real.log ((p : ℝ) + 1) ≤ 2 * (X.Rp : ℝ) * Real.log (2 * (X.Rp : ℝ) + 1) :=
    mul_le_mul hpr hlog hl0 (by linarith)
  unfold fftSteps
  have h2 : ((mainCost p la lb + 1 : ℕ) : ℝ) ≤
      (300000 : ℝ) * ((X.n : ℝ) + 2 * (X.Rp : ℝ) * Real.log (2 * (X.Rp : ℝ) + 1)) := by linarith
  exact Nat.cast_le.1 (h2.trans (Nat.le_ceil _))

def c0Q (bF : ℕ) : ℕ := zcost lgPre + zcost lgBody + zcost (wgHS bF) + zcost (.setc vMW 1 : HS) +
  zcost setHS + zcost w0HS + zcost (.add vN5 vNA vNB : HS) + cpCost + zcost (.add vGK vGK vONE : HS) + 100

def kz (bF : ℕ) : ℕ := c0Q bF + 8 * bF + 100001 * (10 * bF + 1000200) + 400

end RS3_QR5

namespace RS3_QR5

attribute [local irreducible] RecoveryStorage3SUM.QR.QCtx.W RecoveryStorage3SUM.QR.QCtx.ws
  RecoveryStorage3SUM.QR.QCtx.gb B0X

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

theorem main_fft (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ)
      (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ j < X.JJ, ∀ Z : ZS, BkInv X Rl runs dr j Z →
        ZRuns E X.w ph Z (k₀ * shFft X) (CgInv X Rl runs dr j) := by
  refine ⟨fftCode S.G.bF, fftCode_coinFree _, fftCode_evalFree _, kz S.G.bF, ?_⟩
  intro X hXS E Rl runs dr hst j hj Z hB
  have hfit := addr_fit S hS X hXS Rl runs dr hst
  subst hXS
  unfold QSt.OK at hS
  obtain ⟨hc, hac, -, -, -, -, -, hbFF, hb0⟩ := hS
  obtain ⟨hn0, hRp1, hRp2, hpr⟩ := prime_range X Rl runs dr hst ⟨j, hj⟩
  have hn1 : 1 ≤ X.as.length := by omega
  have hRp := rp_le X hc hac hn1
  have hla := len_le_a X
  have hlb := len_le_b X
  have hbF200 : 200 ≤ X.S.G.bF := le_trans (by unfold bFF; omega) hbFF
  have hwL : (16 * X.S.G.bQ + 16 * X.S.G.bF + 128) * X.lgn ≤ X.w := by
    have : 16 * X.S.G.bQ + 16 * X.S.G.bF + 128 ≤ X.S.b := le_trans (by unfold b0; omega) hb0
    exact Nat.mul_le_mul_right _ this
  have hA : (X.gb + X.ub) * 2 ^ (8 * (X.S.G.bQ + X.S.G.bF) * X.lgn) < 2 ^ (X.w - 2) := by
    exact_mod_cast hfit
  have hgr := gRun_lt X hj
  have hB0 : B0X X j ≤ X.gb + X.ub := by unfold B0X; omega
  have hjub : j < X.ub := by
    have : j ≤ j * (2 + X.cs.length * X.KK * X.LL) := Nat.le_mul_of_pos_right _ (by omega)
    unfold QCtx.gRun at hgr; omega
  obtain ⟨hnL, hLn, F1, F2, F3, F4, F5, F8, F9, F10, F11, F12, F13⟩ :=
    arithW X.n X.lgn X.w (X.S.G.bF * X.lgn) X.S.G.bF X.S.G.bQ X.gb X.ub (B0X X j) j rfl rfl hbF200
      hwL hA (ub_ge X) hB0 hjub
  obtain ⟨G1, G2, G3⟩ := arithP X.n X.lgn _ X.Rp X.H X.kp hnL hLn hRp2 hRp
  set wg := X.S.G.bF * X.lgn with hwgdef
  set p := (runs ⟨j, hj⟩).1 with hpdef
  have hp1 : 1 ≤ p := hpr.one_lt.le
  have hL1 : 1 ≤ X.lgn := by unfold QCtx.lgn; omega
  have hwg1 : 1 ≤ wg := Nat.mul_pos (by omega) hL1
  have hpw2 : p < 2 ^ (wg - 1) := lt_of_lt_of_le G1 (Nat.pow_le_pow_right (by norm_num) F5)
  have hpow1 : 2 ^ (wg - 1) * 2 = 2 ^ wg := by rw [← pow_succ]; congr 1; omega
  have hL2 : 2 ^ (X.lgn + 1) ≤ 2 ^ (wg - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL2' : 2 ^ (X.lgn + 1) = 2 ^ X.lgn * 2 := pow_succ _ _
  have h4 : 4 ≤ 2 ^ (wg - 1) := le_trans (by norm_num : 4 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨m, hm, hmc⟩ := fft_guest X.H X.kp X.S.G.bF hbFF X.n p X.as' X.bs' hp1 G2 hla hlb
    X.hq.as'_nodup X.hq.bs'_nodup (fun a ha => X.hleg.as_bounded a (X.hq.as'_subset a ha))
    (fun b hb => X.hleg.bs_bounded b (X.hq.bs'_subset b hb)) 0 (fun _ => 0) (fun _ => 0)
  have ht := t_le X p _ _ hp1 (by omega) hla hlb
  have hops := opsOK_main wg (by
    unfold bFF at hbFF
    have : X.S.G.bF ≤ wg := Nat.le_mul_of_pos_right _ (by omega)
    omega)
  have hmc' := mainCost_le X.n p X.as'.length X.bs'.length hp1 hla hlb
  have hτ : ∀ z, InGr wg z → ((B0X X j + X.ub * zig z : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    intro z hz
    have h1 : zig z ≤ 2 ^ wg := by exact_mod_cast zig_le' hwg1 hz
    have h2 := Nat.mul_le_mul_left X.ub h1
    exact_mod_cast (show B0X X j + X.ub * zig z < 2 ^ (X.w - 1) by omega)
  have hlenG : (gws X p).length = 3 + X.as'.length + X.bs'.length := by
    simp [gws]; omega
  unfold fftCode
  refine ZRuns.seq' (pre_runs X Rl runs dr j hj X.S.G.bF wg p rfl rfl hwg1 F3 (by exact_mod_cast F1)
    (by exact_mod_cast F2) (by omega) (by omega) (by omega)
    (by exact_mod_cast (show 3 ≤ 2 ^ (wg - 1) by omega))
    (by exact_mod_cast (show 3 + X.as'.length + X.bs'.length ≤ 2 ^ (wg - 1) by omega))
    F8 (by exact_mod_cast F10) (by exact_mod_cast F11) hτ Z hB) (fun Z1 h1 => ZRuns.seq
    (interp_runs (E := E) (wh := X.w) (wg := wg) (J := Jf X Rl runs dr j) (B0 := B0X X j)
      (U := X.ub) hwg1 F4 (by have := ub_ge X; omega) (by exact_mod_cast F12)
      (fun Z h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
      (fun Z Z' h hv ha he => jf_fr X Rl runs dr j hj h (fun y hy => hv y (by omega)) ha
        (fun n _ => by rw [he]))
      (fun Z z u h hz => jf_fr X Rl runs dr j hj h (fun _ _ => rfl) (fun _ _ => rfl)
        (fun n hn => by
          rw [ZS.sete_e, if_neg]
          intro e; exact hn _ (e.trans (B0X_cell X j _))))
      hops (by show 100 + 32 * _ + 32 ≤ _; have := prog_len; omega)
      (by exact_mod_cast (show mainCost p X.as'.length X.bs'.length + 1 ≤ 2 ^ (X.w - 2) by omega))
      hm h1.1 (fun z hz => by
        rw [h1.2.2 z hz]
        have := loadWords_IM (wg := wg) (gws X p) z
        rw [hlenG] at this
        exact this.symm)
      h1.2.1)
    (fun Z2 h2 => zsl_runs (.add vGK vGK vONE) Z2 trivial ?_)) ?_
  · obtain ⟨⟨hV, hM, hS', hAA, hJ, hO, hBk⟩, -, -, -, -⟩ := h2.1
    refine ⟨varsOK_gk X Rl _ Z2 hV hO, hM, hS', hAA, ?_, ?_, hBk, ?_⟩
    · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]; exact hJ
    · simp only [zsl]; rw [setv_ne' _ _ _ _ (by decide)]; exact hO
    · intro h r hr
      have hr' : r < p := hr
      have hz : InGr wg (r : ℤ) := ⟨by
        have : (0 : ℤ) ≤ 2 ^ (wg - 1) := by positivity
        omega, by exact_mod_cast hr'.trans hpw2⟩
      have := h2.2 r hz
      rw [zig_nat, B0X_cell] at this
      show Z2.e _ = _
      rw [this]; exact congrArg (fun k : ℕ => (k : ℤ)) (hmc r hr')
  · have hSN : N.setupNCost wg mainHS.prog ≤ 100001 * (10 * wg + 1000200) := by
      have := N.A.setupA_cost wg wg le_rfl mainHS.prog hops
      have hl := prog_len
      exact this.trans (Nat.mul_le_mul (by omega) (by omega))
    unfold preCost shFft kz
    exact arithC (c0 := c0Q X.S.G.bF) (by omega) rfl le_rfl rfl le_rfl hSN ht

end RS3_QR5


open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ j < X.JJ, ∀ Z : ZS, BkInv X Rl runs dr j Z →
        ZRuns E X.w ph Z (k₀ * shFft X) (CgInv X Rl runs dr j) :=
  RS3_QR5.main_fft S hS
