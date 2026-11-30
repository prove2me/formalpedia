-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.fn_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:43:54.075147+00:00
-- url     : https://prove2.me/submissions/da7aad5a-7b9a-4980-abd5-ec49d80811df

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR
import Definitions.hex_0d.hex_6d.Def_RecoveryStorage3SUM_I1U3
import Theorems.hex_1e.hex_3d.Thm_RecoveryStorage3SUM_PR_fn_eval
import Theorems.hex_90.hex_f9.Thm_RecoveryStorage3SUM_PR_fn_tb
import Theorems.hex_66.hex_bf.Thm_RecoveryStorage3SUM_PR_fn_stored
import Theorems.hex_f3.hex_44.Thm_RecoveryStorage3SUM_PR_fn_entry


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

def Fr (W : List (Fin NV)) (Zs Z : ZS) : Prop :=
  (∀ y, y ∉ W → Z.v y = Zs.v y) ∧ Z.a = Zs.a ∧ Z.e = Zs.e

theorem Fr.refl (W : List (Fin NV)) (Z : ZS) : Fr W Z Z := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Fr.trans {W1 W2 : List (Fin NV)} {Z1 Z2 Z3 : ZS} (h1 : Fr W1 Z1 Z2) (h2 : Fr W2 Z2 Z3) :
    Fr (W1 ++ W2) Z1 Z3 :=
  ⟨fun y hy => by
      rw [List.mem_append, not_or] at hy
      rw [h2.1 y hy.2, h1.1 y hy.1], by rw [h2.2.1, h1.2.1], by rw [h2.2.2, h1.2.2]⟩

theorem Fr.mono {W W' : List (Fin NV)} {Z1 Z2 : ZS} (hW : ∀ y ∈ W, y ∈ W') (h : Fr W Z1 Z2) :
    Fr W' Z1 Z2 := ⟨fun y hy => h.1 y (fun h' => hy (hW y h')), h.2.1, h.2.2⟩

theorem Fr.setv {W : List (Fin NV)} {Zs Z : ZS} (h : Fr W Zs Z) (x : Fin NV) (hx : x ∈ W)
    (u : ℤ) : Fr W Zs (Z.setv x u) :=
  ⟨fun y hy => by
      rw [ZS.setv_v, if_neg (by rintro rfl; exact hy hx)]; exact h.1 y hy, h.2.1, h.2.2⟩

theorem Fr.setv' {W : List (Fin NV)} {Zs : ZS} (x : Fin NV) (hx : x ∈ W) (u : ℤ) :
    Fr W Zs (Zs.setv x u) := (Fr.refl W Zs).setv x hx u

section
variable {E : Env} {w : ℕ}

def logHS (src dst pw cnd one : Fin NV) : HS :=
  .seq (seqs [.setc dst 0, .setc pw 1, .setc one 1, .add cnd pw pw, .sub cnd cnd src,
      .sub cnd cnd one])
    (.loop cnd (seqs [.add pw pw pw, .add dst dst one, .add cnd pw pw, .sub cnd cnd src,
      .sub cnd cnd one]))

theorem logHS_free (src dst pw cnd one : Fin NV) :
    (logHS src dst pw cnd one).EvalFree ∧ (logHS src dst pw cnd one).CoinFree := by
  constructor <;> simp [logHS, seqs, HS.EvalFree, HS.CoinFree]

theorem logHS_run (src dst pw cnd one : Fin NV) (h1 : src ≠ dst) (h2 : src ≠ pw)
    (h3 : src ≠ cnd) (h4 : src ≠ one) (h5 : dst ≠ pw) (h6 : dst ≠ cnd) (h7 : dst ≠ one)
    (h8 : pw ≠ cnd) (h9 : pw ≠ one) (h10 : cnd ≠ one)
    (hw : 2 ≤ w) (Z : ZS) (x : ℕ) (hx : Z.v src = x) (hx1 : 1 ≤ x)
    (hxw : 4 * (x : ℤ) < 2 ^ (w - 1)) :
    ZRuns E w (logHS src dst pw cnd one) Z (10 * Nat.log 2 x + 30)
      (fun Z' => Z'.v dst = Nat.log 2 x ∧ Fr [dst, pw, cnd, one] Z Z') := by
  have hw0 : 0 < w := by omega
  have hpos : (0:ℤ) < 2 ^ (w - 1) := by positivity
  set L := Nat.log 2 x with hL
  have hxL : 2 ^ L ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hxL' : x < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  let Inv : ZS → Prop := fun Y => ∃ j : ℕ, j ≤ L ∧ Y.v dst = j ∧ Y.v pw = 2 ^ j ∧
    Y.v one = 1 ∧ Y.v cnd = 2 * 2 ^ j - x - 1 ∧ Fr [dst, pw, cnd, one] Z Y
  have hpre : ZRuns E w (seqs [.setc dst 0, .setc pw 1, .setc one 1, .add cnd pw pw,
      .sub cnd cnd src, .sub cnd cnd one]) Z 20 Inv := by
    refine (zsl_runs _ Z (by simp [seqs, zok]) ?_).mono (by simp [seqs, zcost, cC_0, cC_1])
      (fun _ h => h)
    refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
    · simp [seqs, zsl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm]
    · simp [seqs, zsl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm]
    · simp [seqs, zsl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm]
    · simp [seqs, zsl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm, hx]
    · refine ⟨fun y hy => ?_, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp [seqs, zsl, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
  refine ZRuns.seq' hpre (fun Z1 hI1 => ?_) (k2 := L * 10 + 5) (by omega)
  have hw' := zwhile (E := E) (w := w) cnd (seqs [.add pw pw pw, .add dst dst one, .add cnd pw pw,
      .sub cnd cnd src, .sub cnd cnd one]) Inv (fun Y => L - (Y.v dst).toNat) 5
    (by
      rintro Y ⟨j, hj, hd, hp, ho, hc, -⟩
      rw [hc]
      have : (2:ℤ) ^ j ≤ x := by exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hj).trans hxL
      have : (0:ℤ) < 2 ^ j := by positivity
      exact toInt_iv' hw0 (by linarith) (by linarith))
    (by
      rintro Y ⟨j, hj, hd, hp, ho, hc, hfr⟩ hneg
      have hjL : j < L := by
        by_contra hcon
        have hLj : L = j := by omega
        have h' : x < 2 ^ (j + 1) := hLj ▸ hxL'
        have : (x : ℤ) < 2 * 2 ^ j := by
          rw [pow_succ] at h'
          have h'' : (x : ℤ) < 2 ^ j * 2 := by exact_mod_cast h'
          linarith
        omega
      have hsrc : Y.v src = x := by
        rw [hfr.1 src (by simp [h1, h2, h3, h4]), hx]
      refine (zsl_runs _ Y (by simp [seqs, zok]) ?_).mono (by simp [seqs, zcost]) (fun _ h => h)
      refine ⟨⟨j + 1, hjL, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [seqs, zsl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm, hd, ho]
      · simp [seqs, zsl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm, hp, pow_succ]; ring
      · simp [seqs, zsl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm, ho]
      · simp [seqs, zsl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm, hp, hsrc, ho, pow_succ]; ring
      · refine ⟨fun y hy => ?_, by simpa [seqs, zsl] using hfr.2.1,
          by simpa [seqs, zsl] using hfr.2.2⟩
        have hy' := hy
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
        simp only [seqs, zsl, ZS.setv_v, if_neg hy'.1, if_neg hy'.2.1, if_neg hy'.2.2.1,
          if_neg hy'.2.2.2]
        exact hfr.1 y hy
      · simp only [seqs, zsl, ZS.setv_v, if_neg h6.symm, if_neg h7.symm, if_true,
          if_neg h5.symm]
        rw [hd, ho]; omega)
  refine (hw' Z1 hI1).mono ?_ ?_
  · obtain ⟨j, hj, hd, -⟩ := hI1
    rw [hd]; simp only [Int.toNat_natCast]
    have : (L - j) * (5 + 5) + 5 ≤ L * 10 + 5 := by
      have := Nat.sub_le L j; nlinarith
    exact this
  · rintro Y ⟨⟨j, hj, hd, hp, ho, hc, hfr⟩, hnn⟩
    refine ⟨?_, ?_⟩
    · rw [hd]; congr 1
      by_contra hne
      have hjL : j < L := lt_of_le_of_ne hj hne
      have : 2 ^ (j + 1) ≤ x := (Nat.pow_le_pow_right (by norm_num) hjL).trans hxL
      have : (2 : ℤ) * 2 ^ j ≤ x := by rw [pow_succ] at this; exact_mod_cast (by omega)
      omega
    · exact hfr

def powHS (k d i cv one : Fin NV) : HS := .seq (.setc d 1) (forLoop i k cv one (.add d d d))

theorem powHS_free (k d i cv one : Fin NV) :
    (powHS k d i cv one).EvalFree ∧ (powHS k d i cv one).CoinFree := by
  constructor <;> simp [powHS, forLoop, HS.EvalFree, HS.CoinFree]

theorem powHS_run (k d i cv one : Fin NV) (h1 : k ≠ d) (h2 : k ≠ i) (h3 : k ≠ cv) (h4 : k ≠ one)
    (h5 : d ≠ i) (h6 : d ≠ cv) (h7 : d ≠ one) (h8 : i ≠ cv) (h9 : i ≠ one) (h10 : cv ≠ one)
    (Z : ZS) (K : ℕ) (hk : Z.v k = K) (hK : (K : ℤ) < 2 ^ (w - 1)) :
    ZRuns E w (powHS k d i cv one) Z (8 * K + 16)
      (fun Z' => Z'.v d = 2 ^ K ∧ Fr [d, i, cv, one] Z Z') := by
  have hc1 : cC 1 = 4 := cC_1
  refine ZRuns.seq' (k1 := 4) (zsl_runs (.setc d 1) Z trivial (P := fun Z' => Z' = Z.setv d 1)
    rfl |>.mono (by simp [zcost, cC_1]) (fun _ h => h)) (fun Z1 h1' => ?_) (k2 := 8 * K + 12)
    (by omega)
  subst h1'
  have hz := zfor (E := E) (w := w) i k cv one h2.symm h8 h9 h3 h4 h10 (.add d d d) K 1 hK
    (fun j Y => Y.v d = 2 ^ j ∧ Fr [d, i, cv, one] Z Y)
    (by
      rintro j Y x u hx ⟨hd, hfr⟩
      refine ⟨?_, hfr.setv x (by rcases hx with rfl | rfl | rfl <;> simp) u⟩
      have hxd : d ≠ x := by rcases hx with rfl | rfl | rfl <;> assumption
      simp [ZS.setv_v, hxd, hd])
    (by
      rintro j hj Y ⟨hd, hfr⟩ _ _ _
      refine zsl_runs (.add d d d) Y trivial ?_
      refine ⟨⟨?_, hfr.setv d (by simp) _⟩, ?_, ?_, ?_⟩
      · simp [zsl, hd, pow_succ]; ring
      · simp [zsl, h5.symm]
      · simp [zsl, h1]
      · simp [zsl, h7.symm])
  refine (hz _ ⟨by simp, Fr.setv' d (by simp) 1⟩ (by simp [h1, hk])).mono
    (by omega) (fun Y ⟨⟨hd, hfr⟩, _⟩ => ⟨hd, hfr⟩)

end

end RS3_PR9


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RS3_RR.N.A RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg iroot rootP)

lemma iroot_pow_le (x v : ℕ) (hv : 0 < v) : iroot x v ^ v ≤ x := by
  unfold iroot
  exact Nat.findGreatest_spec (P := fun r => r ^ v ≤ x) (Nat.zero_le x)
    (by simp [Nat.pos_iff_ne_zero.mp hv])

lemma le_iroot (x v r : ℕ) (hv : 0 < v) (h : r ^ v ≤ x) : r ≤ iroot x v := by
  unfold iroot
  refine Nat.le_findGreatest (P := fun r => r ^ v ≤ x) ?_ h
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  · exact le_trans (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hv) r) h

lemma selfmap (X B R : Finset ℤ) (p : ℕ) (hp : 0 < p) :
    IsSelfMap (2 * p) (paddedMap X B R p) := by
  intro x _
  have hres : ∀ z : ℤ, residue p z < p := by
    intro z
    unfold residue
    have h0 : 0 ≤ z % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have h1 : z % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
    omega
  unfold paddedMap
  have h1 : x % p < p := Nat.mod_lt _ hp
  split
  · split_ifs
    all_goals first
      | omega
      | exact lt_of_lt_of_le (hres _) (by omega : p ≤ 2 * p)
  · omega

lemma T_le_n (cfg : VCfg) (hac : 2 * cfg.a ≤ cfg.c) (hc : 0 < cfg.c) (n : ℕ) (hn : 1 ≤ n) :
    cfg.T n ≤ n := by
  unfold RecoveryStorage3SUM.Variant.Cfg.T
  refine max_le hn ?_
  have h := iroot_pow_le (n ^ (2 * cfg.a)) cfg.c hc
  have h2 : n ^ (2 * cfg.a) ≤ n ^ cfg.c := Nat.pow_le_pow_right hn hac
  unfold rootP
  exact (Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.mp hc)).mp (le_trans h h2)

lemma n_le_Rp (cfg : VCfg) (hc : 0 < cfg.c) (n : ℕ) (hn : 1 ≤ n) : n ≤ cfg.Rp n := by
  unfold RecoveryStorage3SUM.Variant.Cfg.Rp rootP
  have h1 : n ≤ iroot (n ^ (3 * cfg.c + 2 * cfg.a)) (2 * cfg.c) :=
    le_iroot _ _ _ (by omega) (Nat.pow_le_pow_right hn (by omega))
  have h2 : 1 ≤ lg n ^ 3 := Nat.one_le_pow _ _ (RecoveryStorage3SUM.Variant.Cfg.lg_pos n)
  nlinarith

lemma T_pos (cfg : VCfg) (n : ℕ) : 1 ≤ cfg.T n := le_max_left _ _

theorem natAbs_inGr {wa : ℕ} {i : ℤ} (h : i.natAbs < 2 ^ (wa - 1)) : InGr wa i := by
  have h' : (i.natAbs : ℤ) < 2 ^ (wa - 1) := by exact_mod_cast h
  constructor <;> cases Int.natAbs_eq i <;> omega

theorem opsOK_of (P : List OInstr) (wa : ℕ) (h : opBound P ≤ 2 ^ (wa - 1)) :
    ∀ I ∈ P, OpsOK wa I := by
  intro I hI
  have h1 : opAbs I ≤ (P.map opAbs).sum := List.le_sum_of_mem (List.mem_map_of_mem hI)
  have h2 : opAbs I < 2 ^ (wa - 1) := by unfold opBound at h; omega
  rcases I with ⟨I⟩ | ⟨i, j⟩
  · cases I <;> simp only [opAbs, OpsOK] at h2 ⊢ <;>
      first
      | trivial
      | exact natAbs_inGr (by omega)
      | exact ⟨natAbs_inGr (by omega), natAbs_inGr (by omega)⟩
      | exact ⟨natAbs_inGr (by omega), natAbs_inGr (by omega), natAbs_inGr (by omega)⟩
  · simp only [opAbs, OpsOK] at h2 ⊢
    exact ⟨natAbs_inGr (by omega), natAbs_inGr (by omega)⟩

theorem ww_lt (b N : ℕ) (hb : 2 ≤ b) : N + 2 < 2 ^ (wordWidth b N - 1) := by
  unfold wordWidth
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N + 2)
  have h2 : 2 * (Nat.log 2 (N + 2) + 1) ≤ b * (Nat.log 2 (N + 2) + 1) :=
    Nat.mul_le_mul_right _ hb
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem ww_mono (b N M : ℕ) (h : N ≤ M) : wordWidth b N ≤ wordWidth b M := by
  unfold wordWidth
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)

theorem ww_pos (b N : ℕ) (hb : 1 ≤ b) : 1 ≤ wordWidth b N := by
  unfold wordWidth; nlinarith

def vPX : Fin NV := 25
def vPS : Fin NV := 26
def vPL : Fin NV := 27
def vPY : Fin NV := 28
def vPB : Fin NV := 29
def vPU : Fin NV := 30
def vPP : Fin NV := 31
def vNC : Fin NV := 32
def aCV : Fin NA := 12

def trB : HS := trPW vPX vPS vPL vPY vPB vPU

noncomputable def evC : HS := fn_eval.choose

noncomputable def κe : ℕ := fn_eval.choose_spec.2.2.choose

theorem evC_free : evC.EvalFree ∧ evC.CoinFree :=
  ⟨fn_eval.choose_spec.1, fn_eval.choose_spec.2.1⟩

noncomputable def BLK : RS3_RR.N.A.Blk := ⟨rdT trB, wrT trB, evC, N.cnArr aCV vPP vNC⟩

def tauB (Bd : ℕ) : ℤ → ℕ := τPW Bd (Bd + 1) 0 (Bd + 1) (Bd + 2) 1

def wgOf (X : PCtx) (p : ℕ) : ℕ := wordWidth X.Gd.bg (2 * p)

def waOf (X : PCtx) (p : ℕ) : ℕ := wgOf X p + Nat.log 2 (opBound X.Gd.P) + 2

noncomputable def gCost (X : PCtx) (p : ℕ) (Xs : Finset ℤ) : ℕ :=
  (X.Gd.P.length + 1) * (10 * (waOf X p + X.Gd.P.length) + 200) +
    (gTP X.Gd.C X.Gd.e (2 * p) X.T (X.fnF Xs p) * (3 * 42 + κe + 61 + 245) + 5)

noncomputable def wsOf (X : PCtx) (Xs : Finset ℤ) (p Pc NC : ℕ) (v : ℕ → ℕ) : List ℤ :=
  storedList (2 * p) X.T X.cfg.D (X.fnF Xs p)
    (fun i => draw (N.arrCoins Pc NC v i) (X.fnPar Xs p).P)

structure WF (X : PCtx) (p : ℕ) : Prop where
  hw16 : 16 ≤ X.w
  hwg1 : 1 ≤ wgOf X p
  hNwg : 2 * p + 2 < 2 ^ (wgOf X p - 1)
  hwga : wgOf X p + 2 ≤ waOf X p
  hwagx : waOf X p + 2 ≤ gx X.cfg X.Gd X.n
  hgxw : 2 * gx X.cfg X.Gd X.n + 2 ≤ X.w
  hop : opBound X.Gd.P ≤ 2 ^ (waOf X p - 1)
  hT1 : 1 ≤ X.T
  hTp : X.T ≤ p
  hp1 : 1 ≤ p
  hNR : 2 * p ≤ 4 * X.Rp

theorem wf_of (X : PCtx) (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (p : ℕ) (hp1 : X.Rp ≤ p)
    (hp2 : p < 2 * X.Rp) : WF X p := by
  obtain ⟨hleg, hW, hc, hac, hD⟩ := hG
  have hn : 1 ≤ X.n := by omega
  have hTn : X.T ≤ X.n := T_le_n X.cfg hac hc X.n hn
  have hnR : X.n ≤ X.Rp := n_le_Rp X.cfg hc X.n hn
  have hbg := X.Gd.hbg
  have hmono : wgOf X p ≤ wordWidth X.Gd.bg (4 * X.Rp) := ww_mono _ _ _ (by omega)
  refine ⟨hW.1, ww_pos _ _ (by omega), ?_, by unfold waOf; omega, ?_, hW.2.2.2.2.1, ?_,
    T_pos _ _, by omega, by omega, by omega⟩
  · have := ww_lt X.Gd.bg (2 * p) (by omega)
    unfold wgOf; omega
  · have : gx X.cfg X.Gd X.n = wordWidth X.Gd.bg (4 * X.Rp) + Nat.log 2 (opBound X.Gd.P) + 4 :=
      rfl
    unfold waOf; omega
  · have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (opBound X.Gd.P)
    refine le_trans h1.le (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold waOf; omega

theorem tauB_ge (Bd : ℕ) (z : ℤ) : Bd ≤ tauB Bd z := by
  unfold tauB τPW; split_ifs <;> omega

theorem tauB_lt (Bd wa G : ℕ) (hwa : 1 ≤ wa) (hG : wa + 2 ≤ G) (z : ℤ) (hz : InGr wa z) :
    tauB Bd z < Bd + 2 ^ G := by
  have h := τPW_le (X0 := Bd) (S0 := Bd + 1) (LN := 0) (Y0 := Bd + 1) (B0 := Bd + 2) (U := 1)
    hwa (by omega) (by omega) (by omega) hz
  have h2 : 2 ^ wa * 4 ≤ 2 ^ G := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ≤ 2 ^ wa := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ wa := Nat.pow_le_pow_right (by norm_num) hwa
  unfold tauB; omega

theorem tauB_zero (Bd : ℕ) : tauB Bd 0 = Bd := by simp [tauB, τPW]

theorem tauB_one (Bd : ℕ) : tauB Bd 1 = Bd + 1 := by simp [tauB, τPW]

theorem tauB_big (Bd : ℕ) (z : ℤ) (hz : 2 ≤ z) : (tauB Bd z : ℤ) = Bd + 2 + 2 * z := by
  have := τPW_big (X0 := Bd) (S0 := Bd + 1) (LN := 0) (Y0 := Bd + 1) (B0 := Bd + 2) (U := 1)
    (z := z) (by push_cast; omega)
  unfold tauB; rw [this]; push_cast; ring

theorem img0 (wg wa G Bd N T : ℕ) (hwa : 1 ≤ wa) (hG : wa + 2 ≤ G) (hN : N < 2 ^ wg)
    (hT : T < 2 ^ wg) (Zs : ZS) (he0 : Zs.e Bd = N) (he1 : Zs.e (Bd + 1) = T)
    (hez : ∀ m, Bd + 2 ≤ m → m < Bd + 2 ^ G → Zs.e m = 0) :
    ∀ z, InGr wa z → Zs.e (tauB Bd z) = ((loadWords wg [(N : ℤ), (T : ℤ)] z).toNat : ℤ) := by
  intro z hz
  have hlt := tauB_lt Bd wa G hwa hG z hz
  by_cases h0 : z = 0
  · subst h0
    rw [tauB_zero, he0]; simp only [loadWords]
    rw [if_neg (by omega)]; simp only [Int.toNat_zero, List.getD_cons_zero]
    rw [show BitVec.ofInt wg (N : ℤ) = iv wg (N : ℤ) from rfl, toNat_iv (by omega)
      (by exact_mod_cast hN)]; simp
  by_cases h1 : z = 1
  · subst h1
    rw [tauB_one, he1]; simp only [loadWords]
    rw [if_neg (by omega)]
    simp only [Int.toNat_one, List.getD_cons_succ, List.getD_cons_zero]
    rw [show BitVec.ofInt wg (T : ℤ) = iv wg (T : ℤ) from rfl, toNat_iv (by omega)
      (by exact_mod_cast hT)]; simp
  · have hge : Bd + 2 ≤ tauB Bd z := by
      unfold tauB τPW; rw [if_neg h0, if_neg (by omega), if_neg (by push_cast; omega)]; omega
    rw [hez _ hge hlt]
    simp only [loadWords]
    split_ifs with hneg
    · simp
    · have : [(N : ℤ), (T : ℤ)].getD z.toNat 0 = 0 := by
        rw [List.getD_eq_default]; simp; omega
      rw [this]; simp

theorem guest_run (X : PCtx) (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (p : ℕ) (hp1 : X.Rp ≤ p)
    (hp2 : p < 2 * X.Rp) (Xs : Finset ℤ) (xi : List ℤ) (hxi : ∀ i ∈ xi, 0 ≤ i ∧ i < X.n)
    (hxl : xi.length ≤ X.n) (hvals : valsOf X.as xi = Xs.sort (· ≤ ·))
    (Bd Pc NC : ℕ) (v : ℕ → ℕ) (hv : ∀ k < NC, v k < Pc)
    (hPw : (Pc : ℤ) * 2 ^ wgOf X p ≤ 2 ^ (X.w - 2)) (hNCw : Win X.w NC)
    (hBd : Bd + 2 ^ gx X.cfg X.Gd X.n ≤ 2 ^ (X.w - 1))
    (Zs : ZS) (c : ℕ)
    (hvP : Zs.v vP = p) (hvN : Zs.v vN = X.n) (hvXL : Zs.v vXL = xi.length)
    (hXI : ∀ i < xi.length, Zs.a aXI i = xi.getD i 0)
    (hAS : ∀ i < X.n, Zs.a aAS i = X.as.getD i 0)
    (hBSO : ∀ i < X.n, Zs.a aBSO i = X.bso.getD i 0)
    (hMK : ∀ ia ib, ia < X.n → ib < X.n → Zs.a aMK (ia * X.n + ib) =
        if X.as.getD ia 0 + X.bso.getD ib 0 ∈ markedSet X.Rl.toFinset X.bs.toFinset then 1
        else 0)
    (hWG : Zs.v WGV = wgOf X p)
    (hpar : Zs.v vPX = Bd ∧ Zs.v vPS = Bd + 1 ∧ Zs.v vPL = 0 ∧ Zs.v vPY = Bd + 1 ∧
      Zs.v vPB = Bd + 2 ∧ Zs.v vPU = 1)
    (hPP : Zs.v vPP = Pc) (hNCv : Zs.v vNC = NC) (hCV : ∀ k < NC, Zs.a aCV k = v k)
    (he0 : Zs.e Bd = 2 * p) (he1 : Zs.e (Bd + 1) = X.T)
    (hez : ∀ m, Bd + 2 ≤ m → m < Bd + 2 ^ gx X.cfg X.Gd X.n → Zs.e m = 0) :
    ZRC X.E X.w (interpA BLK X.Gd.P) Zs c (gCost X p Xs) (fun Z' c' => c' = c ∧
      Z'.e Bd = ((wsOf X Xs p Pc NC v).length * wgOf X p : ℕ) ∧
      (wsOf X Xs p Pc NC v).length * wgOf X p < 2 ^ wgOf X p ∧
      (∀ a < (wsOf X Xs p Pc NC v).length, Z'.e (tauB Bd ((a : ℤ) + 1)) =
        ((BitVec.ofInt (wgOf X p) ((wsOf X Xs p Pc NC v).getD a 0)).toNat : ℤ)) ∧
      (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Zs.v y) ∧
      (∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Zs.a t) ∧
      (∀ m, (m < Bd ∨ Bd + 2 ^ gx X.cfg X.Gd X.n ≤ m) → Z'.e m = Zs.e m)) := by
  have W := wf_of X hG hn0 p hp1 hp2
  have hW := hG.2.1
  obtain ⟨-, hwg1, hNwg, hwga, hwagx, hgxw, hop, hT1, hTp, hpp1, hNR⟩ := W
  have hw16 := hG.2.1.1
  set wg := wgOf X p with hwgdef
  set wa := waOf X p with hwadef
  set G := gx X.cfg X.Gd X.n with hGdef
  have hwgw : 2 * wg + 2 ≤ X.w := by omega
  have hwaw : 2 * wa + 2 ≤ X.w := by omega
  have hpw1 : 2 ^ (wg - 1) ≤ 2 ^ wg := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2p : 2 * p < 2 ^ wg := by omega
  have hA : ((Bd + 2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) * 2 ^ wa < 2 ^ (X.w - 1) := by
    have h2 : 2 ^ wa * 4 ≤ 2 ^ G := by
      rw [show 4 = 2 ^ 2 by rfl, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ≤ 2 ^ wa := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ wa := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : Bd + 2 + 2 ^ wa < 2 ^ (X.w - 1) := by omega
    push_cast; exact_mod_cast (by omega : Bd + 2 + 1 * 2 ^ wa < 2 ^ (X.w - 1))
  let J : ZS → Prop := fun Z => (∀ y : Fin NV, (y : ℕ) < 40 → Z.v y = Zs.v y) ∧
    (∀ t : Fin NA, (t : ℕ) < 28 → Z.a t = Zs.a t) ∧
    (∀ m, (∀ z, InGr wa z → tauB Bd z ≠ m) → Z.e m = Zs.e m)
  have hJ0 : J Zs := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let K : RS3_RR.N.A.ICtx := pwCtx X.E X.w wg wa J vPX vPS vPL vPY vPB vPU Bd (Bd + 1) 0 (Bd + 1) (Bd + 2) 1
    evC κe (N.cnArr aCV vPP vNC) 61 (N.arrCoins Pc NC v) (2 * p) (X.fnF Xs p) hwg1
    (by omega) hwaw le_rfl (by decide) (by push_cast; positivity) (by omega) (by omega)
    (by omega) hA
    (fun Z hJ => by
      obtain ⟨hJv, -, -⟩ := hJ
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hpar
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hJv vPX (by decide), q1]
      · rw [hJv vPS (by decide), q2]; push_cast; ring
      · rw [hJv vPL (by decide), q3]; rfl
      · rw [hJv vPY (by decide), q4]; push_cast; ring
      · rw [hJv vPB (by decide), q5]; push_cast; ring
      · rw [hJv vPU (by decide), q6]; rfl)
    (fun Z Z' hJ hv ha he => by
      obtain ⟨hJv, hJa, hJe⟩ := hJ
      exact ⟨fun y hy => by rw [hv y hy]; exact hJv y hy, fun t ht => by rw [ha t ht]; exact hJa t ht,
        fun m hm => by rw [he]; exact hJe m hm⟩)
    (fun Z z u hJ hz => by
      obtain ⟨hJv, hJa, hJe⟩ := hJ
      refine ⟨fun y hy => hJv y hy, fun t ht => hJa t ht, fun m hm => ?_⟩
      simp only [ZS.sete_e]
      rw [if_neg (fun h => hm z hz (by rw [h]; rfl))]
      exact hJe m hm)
    (fun Z x hJ hx hEIN _ => by
      obtain ⟨hJv, hJa, hJe⟩ := hJ
      have H := fn_eval.choose_spec.2.2.choose_spec X hG hn0 p Xs xi wg Z x hpp1 hxi hxl hvals
        (by rw [hJv vP (by decide), hvP]) (by rw [hJv vN (by decide), hvN])
        (by rw [hJv vXL (by decide), hvXL])
        (fun i hi => by rw [hJa aXI (by decide), hXI i hi])
        (fun i hi => by rw [hJa aAS (by decide), hAS i hi])
        (fun i hi => by rw [hJa aBSO (by decide), hBSO i hi])
        (fun ia ib h1 h2 => by rw [hJa aMK (by decide), hMK ia ib h1 h2])
        h2p (by omega) hx hEIN
      refine H.mono le_rfl ?_
      rintro Z' ⟨h1, h2, h3, h4⟩
      refine ⟨h1, fun y _ hy hyE => h2 y hy hyE, fun t _ => by rw [h3], fun z _ => by rw [h4],
        fun y hy => ?_, fun t ht => by rw [h3]; exact hJa t ht, fun m hm => by rw [h4]; exact hJe m hm⟩
      rw [h2 y (by omega) (by rintro rfl; exact absurd hy (by decide))]; exact hJv y hy)
    (fun Z m k hJ hm hk hin hix => by
      obtain ⟨hJv, hJa, hJe⟩ := hJ
      refine (N.cnArr_spec hwg1 hwgw aCV (by decide) (by decide) (by decide) (by decide) hv hPw
        hNCw Z m k hm hk (by rw [hJv vPP (by decide), hPP]) (by rw [hJv vNC (by decide), hNCv])
        (fun k hk => by rw [hJa aCV (by decide), hCV k hk]) hin hix).mono le_rfl ?_
      rintro Z' ⟨h1, h2, h3, h4⟩
      refine ⟨h1, fun y _ hy hyc => h2 y hy hyc, fun t _ => by rw [h3], fun z _ => by rw [h4],
        fun y hy => ?_, fun t ht => by rw [h3]; exact hJa t ht, fun m hm => by rw [h4]; exact hJe m hm⟩
      rw [h2 y (by omega) (by rintro rfl; exact absurd hy (by decide))]; exact hJv y hy)
  obtain ⟨mP, hrun, -, hst⟩ := X.Gd.spec (2 * p) X.T (X.fnF Xs p) (by omega) hT1 (by omega)
    (selfmap _ _ _ p (by omega)) (N.arrCoins Pc NC v)
  have hops : ∀ I ∈ X.Gd.P, OpsOK wa I := opsOK_of _ _ hop
  have hwin : Win X.w X.Gd.P.length := hW.2.2.1.mono (by omega)
  have htb : (gTP X.Gd.C X.Gd.e (2 * p) X.T (X.fnF Xs p) : ℤ) ≤ 2 ^ (X.w - 2) := by
    have h := fn_tb X.Gd.C X.Gd.e (2 * p) X.T X.Rp (X.w - 3) (X.fnF Xs p) X.Gd.hC (by omega) hNR
      hT1 hW.2.2.2.2.2.2
    have h2 : 2 ^ (X.w - 3) ≤ 2 ^ (X.w - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h.trans h2
  have hG0 := img0 wg wa G Bd (2 * p) X.T (by omega) hwagx h2p (by omega) Zs he0 he1 hez
  obtain ⟨gf, -, hZ⟩ := interpA_run K X.Gd.P hops hwin htb hrun hJ0 hG0 hWG c
  have eT : K.cT = 42 := rfl
  have eE : K.cE = κe := rfl
  have eN : K.cN = 61 := rfl
  have eW : K.wg = wg := rfl
  have eWa : K.wa = wa := rfl
  rw [eT, eE, eN] at hZ
  refine hZ.mono (by
    have : N.setupNCost K.wg X.Gd.P ≤ (X.Gd.P.length + 1) * (10 * (wa + X.Gd.P.length) + 200) :=
      setupA_cost wg wa (by omega) X.Gd.P hops
    unfold gCost; exact Nat.add_le_add_right this _) ?_
  rintro Z' c' ⟨rfl, -, himg, hJv, hJa, hJe⟩
  have hlen : (wsOf X Xs p Pc NC v).length < 2 ^ wg := by
    have h0 : (mP 0).toNat = (wsOf X Xs p Pc NC v).length * wg := hst.1
    have h1 : (mP 0).toNat < 2 ^ wg := (mP 0).isLt
    have h2 := Nat.le_mul_of_pos_right (wsOf X Xs p Pc NC v).length (show 0 < wg by omega)
    omega
  have hwa2 : 2 ^ wg ≤ 2 ^ (wa - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨rfl, ?_, ?_, fun a ha => ?_, hJv, hJa, fun m hm => hJe m (fun z hz h => ?_)⟩
  · have h : Z'.e (tauB Bd 0) = ((mP 0).toNat : ℤ) :=
      himg 0 (show InGr wa 0 from ⟨by simp, by positivity⟩)
    rw [tauB_zero] at h
    rw [h, hst.1]; rfl
  · have h0 : (mP 0).toNat = (wsOf X Xs p Pc NC v).length * wg := hst.1
    have h1 : (mP 0).toNat < 2 ^ wg := (mP 0).isLt
    omega
  · have hz : InGr wa ((a : ℤ) + 1) := by
      constructor
      · have : (0:ℤ) ≤ 2 ^ (wa - 1) := by positivity
        omega
      · exact_mod_cast (by omega : a + 1 < 2 ^ (wa - 1))
    have h : Z'.e (tauB Bd ((a : ℤ) + 1)) = ((mP ((a : ℤ) + 1)).toNat : ℤ) := himg _ hz
    rw [h, hst.2 a ha]; rfl
  · have h1 := tauB_ge Bd z
    have h2 := tauB_lt Bd wa G (by omega) hwagx z hz
    omega

end RS3_PR9


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RS3_RR.N.A RecoveryStorage3SUM.PR

theorem Fr_zsl (s : HS) (W : List (Fin NV)) (hv : ∀ y, y ∉ W → s.wv y = false)
    (ha : ∀ t, s.wa t = false) (he : s.we = false) (Z : ZS) : Fr W Z (zsl s Z) :=
  ⟨fun y hy => zsl_v_frame s y (hv y hy) Z, funext fun t => zsl_a_frame s t (ha t) Z,
    zsl_e_frame s he Z⟩

theorem Fr.get {W : List (Fin NV)} {Z Z' : ZS} (h : Fr W Z Z') (y : Fin NV) (hy : y ∉ W) :
    Z'.v y = Z.v y := h.1 y hy

def vNN : Fin NV := 33
def vGX : Fin NV := 34
def vBD : Fin NV := 35
def vA : Fin NV := 36
def vB : Fin NV := 37
def vC : Fin NV := 38

def W1 : List (Fin NV) := [vNN, vA, vB, vC, WGV, vGX, vBD, 40, 41, 42, 43, 44, 45]

def ph1a : HS := seqs [.add vNN vP vP, .setc vC 2, .add vA vNN vC]
def ph1b (bg : ℕ) : HS := seqs [.setc vC 1, .add vB vB vC, .setc vC bg, .mul WGV vB vC,
  .setc vC 4, .mul vA vRP vC, .setc vC 2, .add vA vA vC]
def ph1c (bg c0 : ℕ) : HS := seqs [.setc vC 1, .add vB vB vC, .setc vC bg, .mul vB vB vC,
  .setc vC c0, .add vB vB vC]
def ph1d : HS := seqs [.setc vC 2, .sub vA vWH vC]
def ph1e : HS := seqs [.mul vC vG vGX, .add vBD vBD vC]

def ph1 (bg c0 : ℕ) : HS := seqs [ph1a, logHS vA vB 40 41 42, ph1b bg, logHS vA vB 40 41 42,
  ph1c bg c0, powHS vB vGX 43 44 45, ph1d, powHS vA vBD 43 44 45, ph1e]

theorem ph1_free (bg c0 : ℕ) : (ph1 bg c0).EvalFree := by
  simp [ph1, ph1a, ph1b, ph1c, ph1d, ph1e, seqs, HS.EvalFree, (logHS_free _ _ _ _ _).1,
    (powHS_free _ _ _ _ _).1]

theorem ph1b_wv (bg : ℕ) : (ph1b bg).wv = (ph1b 0).wv := rfl
theorem ph1b_wa (bg : ℕ) : (ph1b bg).wa = (ph1b 0).wa := rfl
theorem ph1c_wv (bg c0 : ℕ) : (ph1c bg c0).wv = (ph1c 0 0).wv := rfl
theorem ph1c_wa (bg c0 : ℕ) : (ph1c bg c0).wa = (ph1c 0 0).wa := rfl

theorem cC_2' : cC 2 ≤ 10 := by decide
theorem cC_4' : cC 4 ≤ 10 := by decide

theorem W1_cover : ∀ y ∈ ([vNN, vC, vA] ++ [vB, 40, 41, 42] ++ [vB, vC, WGV, vA] ++
    [vB, 40, 41, 42] ++ [vB, vC] ++ [vGX, 43, 44, 45] ++ [vC, vA] ++ [vBD, 43, 44, 45] ++
    [vC, vBD] : List (Fin NV)), y ∈ W1 := by decide

theorem zc_a : zcost ph1a = 1 + (cC 2 + (1 + 0)) := rfl
theorem zc_b (bg : ℕ) : zcost (ph1b bg) =
    cC 1 + (1 + (cC bg + (1 + (cC 4 + (1 + (cC 2 + (1 + 0))))))) := rfl
theorem zc_c (bg c0 : ℕ) : zcost (ph1c bg c0) = cC 1 + (1 + (cC bg + (1 + (cC c0 + (1 + 0))))) :=
  rfl
theorem zc_d : zcost ph1d = cC 2 + (1 + 0) := rfl
theorem zc_e : zcost ph1e = 1 + (1 + 0) := rfl

theorem ph1_arith (a2 a4 ab ac w G wg wa ww l1 l2 c0 : ℕ) (h2 : a2 ≤ 10) (h4 : a4 ≤ 10)
    (hgxw : 2 * G + 2 ≤ w) (hwagx : wa + 2 ≤ G) (hwga : wg + 2 ≤ wa) (hL1 : l1 + 1 ≤ wg)
    (hL2 : l2 + 1 ≤ ww) (hGv : G = ww + c0) :
    1 + (a2 + (1 + 0)) +
      (10 * l1 + 30 +
        (4 + (1 + (ab + (1 + (a4 + (1 + (a2 + (1 + 0))))))) +
          (10 * l2 + 30 +
            (4 + (1 + (ab + (1 + (ac + (1 + 0))))) +
              (8 * G + 16 + (a2 + (1 + 0) + (8 * (w - 2) + 16 + (1 + (1 + 0) + 0)))))))) ≤
    2 * ab + ac + 300 + 40 * w := by omega

def c0Of (P : List OInstr) : ℕ := Nat.log 2 (opBound P) + 4

def C1 (bg c0 : ℕ) : ℕ := 2 * cC bg + cC c0 + 300

set_option maxHeartbeats 1000000 in
theorem ph1_run (X : PCtx) (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (p : ℕ) (hp1 : X.Rp ≤ p)
    (hp2 : p < 2 * X.Rp) (g : ℕ) (Z : ZS) (hvP : Z.v vP = p) (hRP : Z.v vRP = X.Rp)
    (hWH : Z.v vWH = X.w) (hvG : Z.v vG = g) :
    ZRuns X.E X.w (ph1 X.Gd.bg (c0Of X.Gd.P)) Z (C1 X.Gd.bg (c0Of X.Gd.P) + 40 * X.w)
      (fun Z' => Z'.v vNN = 2 * p ∧ Z'.v WGV = wgOf X p ∧
        Z'.v vGX = 2 ^ gx X.cfg X.Gd X.n ∧ Z'.v vBD = X.gBase g ∧ Fr W1 Z Z') := by
  have W := wf_of X hG hn0 p hp1 hp2
  obtain ⟨hw16, hwg1, hNwg, hwga, hwagx, hgxw, hop, hT1, hTp, hpp1, hNR⟩ := W
  set G := gx X.cfg X.Gd X.n with hGdef
  have hGv : G = wordWidth X.Gd.bg (4 * X.Rp) + c0Of X.Gd.P := rfl
  have hwg : wgOf X p = X.Gd.bg * (Nat.log 2 (2 * p + 2) + 1) := rfl
  have hww : wordWidth X.Gd.bg (4 * X.Rp) = X.Gd.bg * (Nat.log 2 (4 * X.Rp + 2) + 1) := rfl
  have hbg := X.Gd.hbg
  have hL1 : Nat.log 2 (2 * p + 2) + 1 ≤ wgOf X p := by
    rw [hwg]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hL2 : Nat.log 2 (4 * X.Rp + 2) + 1 ≤ wordWidth X.Gd.bg (4 * X.Rp) := by
    rw [hww]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hwa : waOf X p = wgOf X p + Nat.log 2 (opBound X.Gd.P) + 2 := rfl
  have hRp : 4 * X.Rp + 2 < 2 ^ (Nat.log 2 (4 * X.Rp + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hpowG : 2 ^ (Nat.log 2 (4 * X.Rp + 2) + 1) * 16 ≤ 2 ^ (X.w - 1) := by
    rw [show 16 = 2 ^ 4 by rfl, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : (0:ℤ) < 2 ^ (X.w - 1) := by positivity
  have hRpz : ((4 * X.Rp + 2 : ℕ) : ℤ) < 2 ^ (Nat.log 2 (4 * X.Rp + 2) + 1) := by exact_mod_cast hRp
  have hpowGz : (2:ℤ) ^ (Nat.log 2 (4 * X.Rp + 2) + 1) * 16 ≤ 2 ^ (X.w - 1) := by
    exact_mod_cast hpowG
  have hGw : (G : ℤ) < 2 ^ (X.w - 1) := by
    have := Nat.lt_two_pow_self (n := X.w - 1); exact_mod_cast (by omega : G < 2 ^ (X.w - 1))
  have hw2 : ((X.w - 2 : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    have := Nat.lt_two_pow_self (n := X.w - 1); exact_mod_cast (by omega : X.w - 2 < 2 ^ (X.w - 1))
  have nRP : vRP ∉ W1 := by decide
  have nWH : vWH ∉ W1 := by decide
  have nG : vG ∉ W1 := by decide
  have sa : ZRuns X.E X.w ph1a Z (zcost ph1a) (fun Z' => Z'.v vNN = 2 * p ∧
      Z'.v vA = ((2 * p + 2 : ℕ) : ℤ) ∧ Fr [vNN, vC, vA] Z Z') :=
    zsl_runs _ _ (by simp [ph1a, seqs, zok]) ⟨by simp +decide [ph1a, seqs, zsl, hvP]; ring,
      by simp +decide [ph1a, seqs, zsl, hvP]; ring, Fr_zsl _ _ (by decide) (by decide) rfl _⟩
  have key : ZRuns X.E X.w (ph1 X.Gd.bg (c0Of X.Gd.P)) Z (zcost ph1a + ((10 * Nat.log 2 (2 * p + 2) + 30)
      + (zcost (ph1b X.Gd.bg) + ((10 * Nat.log 2 (4 * X.Rp + 2) + 30) +
      (zcost (ph1c X.Gd.bg (c0Of X.Gd.P)) + ((8 * G + 16) + (zcost ph1d + ((8 * (X.w - 2) + 16) +
      (zcost ph1e + 0))))))))) (fun Z' => Z'.v vNN = 2 * p ∧ Z'.v WGV = wgOf X p ∧
        Z'.v vGX = 2 ^ G ∧ Z'.v vBD = X.gBase g ∧ Fr W1 Z Z') := by
    apply ZRuns.seq sa
    rintro Za ⟨a1, a2, aF⟩
    refine ZRuns.seq (logHS_run (E := X.E) vA vB 40 41 42 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) Za (2 * p + 2) a2 (by omega) (by push_cast at hRpz ⊢; omega)) ?_
    rintro Zb ⟨b1, bF⟩
    have b2 : Zb.v vNN = 2 * p := by rw [bF.get vNN (by decide), a1]
    have b3 : Zb.v vRP = X.Rp := by rw [bF.get vRP (by decide), aF.get vRP (by decide), hRP]
    have sb : ZRuns X.E X.w (ph1b X.Gd.bg) Zb (zcost (ph1b X.Gd.bg)) (fun Z' =>
        Z'.v WGV = wgOf X p ∧ Z'.v vA = ((4 * X.Rp + 2 : ℕ) : ℤ) ∧ Fr [vB, vC, WGV, vA] Zb Z') :=
      zsl_runs _ _ (by simp [ph1b, seqs, zok]) ⟨by simp +decide [ph1b, seqs, zsl, b1, hwg]; push_cast; ring,
        by simp +decide [ph1b, seqs, zsl, b3]; ring, Fr_zsl _ _ (by rw [ph1b_wv]; decide)
          (by rw [ph1b_wa]; decide) rfl _⟩
    refine ZRuns.seq sb ?_
    rintro Zc ⟨c1, c2, cF⟩
    refine ZRuns.seq (logHS_run (E := X.E) vA vB 40 41 42 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) Zc (4 * X.Rp + 2) c2 (by omega) (by omega)) ?_
    rintro Zd ⟨d1, dF⟩
    have sc : ZRuns X.E X.w (ph1c X.Gd.bg (c0Of X.Gd.P)) Zd (zcost (ph1c X.Gd.bg (c0Of X.Gd.P)))
        (fun Z' => Z'.v vB = G ∧ Fr [vB, vC] Zd Z') :=
      zsl_runs _ _ (by simp [ph1c, seqs, zok]) ⟨(by
          simp +decide [ph1c, seqs, zsl, d1, hGv, hww]; push_cast; ring),
        Fr_zsl _ _ (by rw [ph1c_wv]; decide) (by rw [ph1c_wa]; decide) rfl _⟩
    refine ZRuns.seq sc ?_
    rintro Ze ⟨e1, eF⟩
    refine ZRuns.seq (powHS_run (E := X.E) (w := X.w) vB vGX 43 44 45 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) Ze G e1 hGw) ?_
    rintro Zf ⟨f1, fF⟩
    have f2 : Zf.v vWH = X.w := by
      rw [fF.get vWH (by decide), eF.get vWH (by decide), dF.get vWH (by decide), cF.get vWH (by decide),
        bF.get vWH (by decide), aF.get vWH (by decide), hWH]
    have sd : ZRuns X.E X.w ph1d Zf (zcost ph1d) (fun Z' => Z'.v vA = ((X.w - 2 : ℕ) : ℤ) ∧
        Fr [vC, vA] Zf Z') :=
      zsl_runs _ _ (by simp [ph1d, seqs, zok]) ⟨by simp +decide [ph1d, seqs, zsl, f2]; omega,
        Fr_zsl _ _ (by decide) (by decide) rfl _⟩
    refine ZRuns.seq sd ?_
    rintro Zg ⟨g1, gF⟩
    refine ZRuns.seq (powHS_run (E := X.E) (w := X.w) vA vBD 43 44 45 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) Zg (X.w - 2) g1 hw2) ?_
    rintro Zh ⟨h1, hF⟩
    have h2 : Zh.v vGX = 2 ^ G := by rw [hF.get vGX (by decide), gF.get vGX (by decide), f1]
    have h3 : Zh.v vG = g := by
      rw [hF.get vG (by decide), gF.get vG (by decide), fF.get vG (by decide), eF.get vG (by decide),
        dF.get vG (by decide), cF.get vG (by decide), bF.get vG (by decide), aF.get vG (by decide), hvG]
    have se : ZRuns X.E X.w ph1e Zh (zcost ph1e) (fun Z' => Z'.v vBD = X.gBase g ∧
        Fr [vC, vBD] Zh Z') :=
      zsl_runs _ _ (by simp [ph1e, seqs, zok]) ⟨(by simp +decide [ph1e, seqs, zsl, h1, h2, h3, PCtx.gBase, hGdef]),
        Fr_zsl _ _ (by decide) (by decide) rfl _⟩
    refine ZRuns.seq se ?_
    rintro Zi ⟨i1, iF⟩
    refine zsl_runs .skip Zi trivial ⟨?_, ?_, ?_, i1, ?_⟩
    · show Zi.v vNN = 2 * p
      rw [iF.get vNN (by decide), hF.get vNN (by decide), gF.get vNN (by decide),
        fF.get vNN (by decide), eF.get vNN (by decide), dF.get vNN (by decide),
        cF.get vNN (by decide), b2]
    · show Zi.v WGV = wgOf X p
      rw [iF.get WGV (by decide), hF.get WGV (by decide), gF.get WGV (by decide),
        fF.get WGV (by decide), eF.get WGV (by decide), dF.get WGV (by decide), c1]
    · show Zi.v vGX = 2 ^ G
      rw [iF.get vGX (by decide), h2]
    · have hall := ((((((((aF.trans bF).trans cF).trans dF).trans eF).trans fF).trans gF).trans
        hF).trans iF)
      show Fr W1 Z Zi
      refine Fr.mono ?_ hall
      exact W1_cover
  refine key.mono ?_ (fun _ h => h)
  · have h4 := cC_4'
    have h2 := cC_2'
    rw [zc_a, zc_b, zc_c, zc_d, zc_e, cC_1]
    unfold C1
    clear_value G
    exact ph1_arith _ _ _ _ _ _ _ _ _ _ _ _ h2 h4 hgxw hwagx hwga hL1 hL2 hGv

end RS3_PR9


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RS3_RR.N.A RecoveryStorage3SUM.PR

theorem primeAbove_pos (N : ℕ) : 2 ≤ primeAbove N :=
  (Nat.find_spec (Nat.exists_infinite_primes N)).2.two_le

def ph2 : HS := seqs [.mov vPX vBD, .setc vC 1, .add vPS vBD vC, .setc vPL 0, .mov vPY vPS,
  .setc vC 2, .add vPB vBD vC, .setc vPU 1, .eset vPX vNN, .eset vPS vT]

def W2 : List (Fin NV) := [vPX, vPS, vPL, vPY, vPB, vPU, vC]

theorem ph2_free : ph2.EvalFree := by simp [ph2, seqs, HS.EvalFree]

theorem zc_ph2 : zcost ph2 ≤ 40 := by decide

section
variable {E : Env} {w : ℕ}

theorem ph2_run (Z : ZS) (Bd : ℕ) (N T : ℤ) (hB : Z.v vBD = Bd)
    (hBw : ((Bd + 1 : ℕ) : ℤ) < 2 ^ (w - 1)) (hN : Z.v vNN = N) (hT : Z.v vT = T) :
    ZRuns E w ph2 Z (zcost ph2) (fun Z' => (Z'.v vPX = Bd ∧ Z'.v vPS = Bd + 1 ∧ Z'.v vPL = 0 ∧
      Z'.v vPY = Bd + 1 ∧ Z'.v vPB = Bd + 2 ∧ Z'.v vPU = 1) ∧ Z'.e Bd = N ∧ Z'.e (Bd + 1) = T ∧
      (∀ m, m ≠ Bd → m ≠ Bd + 1 → Z'.e m = Z.e m) ∧ (∀ y, y ∉ W2 → Z'.v y = Z.v y) ∧
      Z'.a = Z.a) := by
  have h0 : (0 : ℤ) ≤ Bd := by positivity
  push_cast at hBw
  refine zsl_runs _ _ ?_ ?_
  · simp +decide [ph2, seqs, zok, zsl, hB]
    constructor <;> omega
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp +decide [ph2, seqs, zsl, hB]
    · simp +decide [ph2, seqs, zsl, hB]
    · simp +decide [ph2, seqs, zsl, hB]
    · simp +decide [ph2, seqs, zsl, hB]
    · simp +decide [ph2, seqs, zsl, hB]
    · simp +decide [ph2, seqs, zsl, hB]
    · simp +decide [ph2, seqs, zsl, hB, hN]
    · simp +decide [ph2, seqs, zsl, hB, hT]
    · intro m h1 h2
      simp +decide [ph2, seqs, zsl, hB]
      have : ((Bd : ℤ) + 1).toNat = Bd + 1 := by omega
      simp [this, h1, h2]
    · intro y hy
      simp only [W2, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hy
      simp [ph2, seqs, zsl, n1, n2, n3, n4, n5, n6, n7]
    · simp [ph2, seqs, zsl]

def ph4 : HS := seqs [.eget vA vPS, .setc vC 8, .add vB vBD vC, .eget vPP vB, .setc vC 10,
  .add vB vBD vC, .eget 40 vB, .setc vC 12, .add vB vBD vC, .eget 41 vB, .setc vC 14,
  .add vB vBD vC, .eget 42 vB, .add 42 42 42, .add 41 41 42, .mul 41 40 41, .mul vNC vA 41]

def W4 : List (Fin NV) := [vA, vB, vC, vPP, vNC, 40, 41, 42]

theorem ph4_free : ph4.EvalFree := by simp [ph4, seqs, HS.EvalFree]

theorem zc_ph4 : zcost ph4 ≤ 100 := by decide

theorem ph4_run (Z : ZS) (Bd : ℕ) (r P l m t : ℤ) (hB : Z.v vBD = Bd) (hS : Z.v vPS = Bd + 1)
    (hBw : ((Bd + 14 : ℕ) : ℤ) < 2 ^ (w - 1))
    (h1 : Z.e (Bd + 1) = r) (h8 : Z.e (Bd + 8) = P) (h10 : Z.e (Bd + 10) = l)
    (h12 : Z.e (Bd + 12) = m) (h14 : Z.e (Bd + 14) = t) :
    ZRuns E w ph4 Z (zcost ph4) (fun Z' => Z'.v vPP = P ∧ Z'.v vNC = r * (l * (m + 2 * t)) ∧
      (∀ y, y ∉ W4 → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) := by
  have h0 : (0 : ℤ) ≤ Bd := by positivity
  push_cast at hBw
  have e1 : ((Bd : ℤ) + 1).toNat = Bd + 1 := by omega
  have e8 : ((Bd : ℤ) + 8).toNat = Bd + 8 := by omega
  have e10 : ((Bd : ℤ) + 10).toNat = Bd + 10 := by omega
  have e12 : ((Bd : ℤ) + 12).toNat = Bd + 12 := by omega
  have e14 : ((Bd : ℤ) + 14).toNat = Bd + 14 := by omega
  refine zsl_runs _ _ ?_ ?_
  · simp +decide [ph4, seqs, zok, zsl, hB, hS]
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp +decide [ph4, seqs, zsl, hB, hS, e8, h8]
    · simp +decide [ph4, seqs, zsl, hB, hS, e1, e10, e12, e14, h1, h10, h12, h14]
      left; left; ring
    · intro y hy
      simp only [W4, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hy
      simp [ph4, seqs, zsl, n1, n2, n3, n4, n5, n6, n7, n8]
    · simp [ph4, seqs, zsl]
    · simp [ph4, seqs, zsl]

end

end RS3_PR9


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RS3_RR.N.A RecoveryStorage3SUM.PR

def coinL : HS := forLoop 40 vNC 41 42 (.seq (.coin 43 vPP) (.aset aCV 40 43))

theorem zforC {E : Env} {w : ℕ} (i n cv one : Fin NV) (hin : i ≠ n) (hicv : i ≠ cv)
    (hione : i ≠ one) (hncv : n ≠ cv) (hnone : n ≠ one) (hcvone : cv ≠ one)
    (body : HS) (N cost c0 : ℕ) (hN : (N : ℤ) < 2 ^ (w - 1))
    (Inv : ℕ → ZS → Prop)
    (hframe : ∀ k Z (x : Fin NV) (u : ℤ), (x = i ∨ x = cv ∨ x = one) → Inv k Z →
      Inv k (Z.setv x u))
    (hstep : ∀ k, k < N → ∀ Z, Inv k Z → Z.v i = k → Z.v one = 1 → Z.v n = N →
      RS3_RR.ZRC E w body Z (c0 + k) cost (fun Z' c' => c' = c0 + (k + 1) ∧ Inv (k + 1) Z' ∧
        Z'.v i = Z.v i ∧ Z'.v n = Z.v n ∧ Z'.v one = Z.v one)) :
    ∀ Z, Inv 0 Z → Z.v n = N →
      RS3_RR.ZRC E w (forLoop i n cv one body) Z c0 (N * (cost + 7) + 12)
        (fun Z' c' => c' = c0 + N ∧ Inv N Z' ∧ Z'.v n = N) := by
  intro Z0 h0 hn0
  have hN0 : (0 : ℤ) ≤ N := by positivity
  let Inv' : ℕ → St w → ℕ → Prop := fun k A c =>
    c = c0 + k ∧ ∃ Z, A = Z.emb w ∧ Inv k Z ∧ Z.v n = N
  have hn0' : ((Z0.emb w).v n).toInt = N := by
    show (iv w (Z0.v n)).toInt = N; rw [hn0]; exact toInt_iv_nat hN0 hN
  have H := forLoop_runs (E := E) i n cv one hin hicv hione hncv hnone hcvone body N cost hN Inv'
    (by
      rintro k A c x u hx ⟨hcc, Z, rfl, hI, hZn⟩
      refine ⟨hcc, Z.setv x u.toInt, ZS.emb_setv_toInt w Z x u, hframe k Z x _ hx hI, ?_⟩
      have : n ≠ x := by
        rcases hx with h | h | h <;> rw [h]
        exacts [hin.symm, hncv, hnone]
      simp [this, hZn])
    (by
      rintro k hk A c ⟨hcc, Z, rfl, hI, hZn⟩ hi hone _
      subst c
      set Z1 := (Z.setv i k).setv one 1 with hZ1
      have hZ1e : Z1.emb w = Z.emb w := by
        rw [hZ1, ZS.emb_setv, ZS.emb_setv]
        have e1 : (Z.emb w).v i = iv w k := by rw [← hi, iv_toInt]
        have e2 : (Z.emb w).v one = iv w 1 := by rw [hone, iv_one]
        cases Z with | mk v a e =>
        simp only [ZS.emb, St.setv] at e1 e2 ⊢
        congr 1; funext y
        simp only [Function.update_apply]
        split_ifs with h1 h2 <;> subst_vars <;> simp_all
      have hI1 : Inv k Z1 := hframe _ _ _ _ (Or.inr (Or.inr rfl))
        (hframe _ _ _ _ (Or.inl rfl) hI)
      have hZ1i : Z1.v i = k := by simp [hZ1, hione]
      have hZ1one : Z1.v one = 1 := by simp [hZ1]
      have hZ1n : Z1.v n = N := by simp [hZ1, hnone, hin.symm, hZn]
      have := hstep k hk Z1 hI1 hZ1i hZ1one hZ1n
      unfold RS3_RR.ZRC at this
      rw [hZ1e] at this
      refine this.mono le_rfl ?_
      rintro A' c' ⟨Z', rfl, hcc', hI', hi', hn', hone'⟩
      refine ⟨⟨hcc', Z', rfl, hI', by rw [hn', hZ1n]⟩, ?_, ?_, ?_⟩
      · show iv w (Z'.v i) = iv w (Z.v i)
        rw [hi']; exact congrArg (fun A : St w => A.v i) hZ1e
      · show iv w (Z'.v n) = iv w (Z.v n); rw [hn', hZ1n, hZn]
      · show iv w (Z'.v one) = iv w (Z.v one)
        rw [hone']; exact congrArg (fun A : St w => A.v one) hZ1e)
    (Z0.emb w) c0 ⟨rfl, Z0, rfl, h0, hn0⟩ hn0'
  refine H.mono le_rfl ?_
  rintro A' c' ⟨⟨hcc, Z', rfl, hI, hn⟩, -⟩
  exact ⟨Z', rfl, hcc, hI, hn⟩

theorem coin_iv_eq (E : Env) {w : ℕ} (c P : ℕ) (hP : 0 < P) (hPw : (P : ℤ) < 2 ^ (w - 1)) :
    cval E c (iv w (P : ℤ)) = iv w ((draw (E.ω c) P : ℕ) : ℤ) := by
  have hw : (2:ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  have hPn : (iv w (P : ℤ)).toNat = P := by
    rw [toNat_iv (by positivity) (by linarith)]; simp
  have h := cval_toNat E c (iv w (P : ℤ)) (by rw [hPn]; exact hP)
  rw [hPn] at h
  apply BitVec.eq_of_toNat_eq
  rw [h.1, toNat_iv (by positivity) (by linarith [h.2])]
  simp

lemma coin_cost_le (NC : ℕ) (h : cA aCV ≤ 30) : NC * ((1 + cA aCV) + 7) + 12 ≤ 40 * NC + 12 := by
  have : (1 + cA aCV) + 7 ≤ 40 := by omega
  have := Nat.mul_le_mul_left NC this
  rw [Nat.mul_comm 40 NC]; omega

lemma win_lt {w k : ℕ} (h : Win w k) : (k : ℤ) < 2 ^ (w - 1) := by
  unfold Win at h
  have : k < 2 ^ (w - 1) := by omega
  exact_mod_cast this

theorem coinL_free : coinL.EvalFree := by
  simp [coinL, forLoop, HS.EvalFree]

theorem coinL_run {E : Env} {w : ℕ} (hw : 2 ≤ w) (Z : ZS) (c P NC : ℕ) (hP : 0 < P)
    (hPw : (P : ℤ) < 2 ^ (w - 1)) (hNC : Win w NC) (hvP : Z.v vPP = P) (hvN : Z.v vNC = NC) :
    RS3_RR.ZRC E w coinL Z c (40 * NC + 12) (fun Z' c' => c' = c + NC ∧
      (∀ k < NC, Z'.a aCV k = (draw (E.ω (c + k)) P : ℤ)) ∧
      (∀ y, y ∉ ([40, 41, 42, 43] : List (Fin NV)) → Z'.v y = Z.v y) ∧
      (∀ t, t ≠ aCV → Z'.a t = Z.a t) ∧ Z'.e = Z.e) := by
  have hNw : (NC : ℤ) < 2 ^ (w - 1) := win_lt hNC
  let Inv : ℕ → ZS → Prop := fun k Z' =>
    (∀ j < k, Z'.a aCV j = (draw (E.ω (c + j)) P : ℤ)) ∧
      (∀ y, y ∉ ([40, 41, 42, 43] : List (Fin NV)) → Z'.v y = Z.v y) ∧
      (∀ t, t ≠ aCV → Z'.a t = Z.a t) ∧ Z'.e = Z.e
  have hframe : ∀ k Z1 (x : Fin NV) (u : ℤ), (x = 40 ∨ x = 41 ∨ x = 42) → Inv k Z1 →
      Inv k (Z1.setv x u) := by
    rintro k Z1 x u hx ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun y hy => ?_, h3, h4⟩
    have hyx : y ≠ x := by
      rintro rfl
      rcases hx with rfl | rfl | rfl <;> simp at hy
    rw [ZS.setv_v, if_neg hyx]; exact h2 y hy
  have hstep : ∀ k, k < NC → ∀ Z1, Inv k Z1 → Z1.v 40 = k → Z1.v 42 = 1 → Z1.v vNC = NC →
      RS3_RR.ZRC E w (.seq (.coin 43 vPP) (.aset aCV 40 43)) Z1 (c + k) (1 + cA aCV)
        (fun Z' c' => c' = c + (k + 1) ∧ Inv (k + 1) Z' ∧
          Z'.v 40 = Z1.v 40 ∧ Z'.v vNC = Z1.v vNC ∧ Z'.v 42 = Z1.v 42) := by
    intro k hk Z1 hI hi _ _
    obtain ⟨hI1, hI2, hI3, hI4⟩ := hI
    have hPP : Z1.v vPP = P := by rw [hI2 vPP (by decide), hvP]
    set d : ℤ := ((draw (E.ω (c + k)) P : ℕ) : ℤ) with hd
    refine RS3_RR.ZRC.seq (P1 := fun Z2 c2 => Z2 = Z1.setv 43 d ∧ c2 = c + k + 1) ?_ ?_
    · refine ⟨1, _, _, HExec.coin 43 vPP (Z1.emb w) (c + k), ⟨Z1.setv 43 d, ?_, rfl, rfl⟩,
        le_rfl⟩
      rw [ZS.emb_setv]
      show (Z1.emb w).setv 43 (cval E (c + k) (iv w (Z1.v vPP))) = _
      rw [hPP, coin_iv_eq E (c + k) P hP hPw]
    · rintro Z2 c2 ⟨rfl, rfl⟩
      have h40 : (Z1.setv 43 d).v 40 = k := by
        rw [ZS.setv_v, if_neg (by decide), hi]
      have hok : zok w (.aset aCV 40 43) (Z1.setv 43 d) := by
        show 0 ≤ (Z1.setv 43 d).v 40 ∧ (Z1.setv 43 d).v 40 < 2 ^ (w - 1) ∧
          Win w ((Z1.setv 43 d).v 40).toNat
        rw [h40]
        refine ⟨by positivity, lt_trans (by exact_mod_cast hk) hNw, ?_⟩
        rw [Int.toNat_natCast]; exact Win.mono hNC (le_of_lt hk)
      refine ((ZRuns.toZRC (zsl_runs (E := E) (w := w) (.aset aCV 40 43) _ hok
        (P := fun Z' => Z' = zsl (.aset aCV 40 43) (Z1.setv 43 d)) rfl)) (c + k + 1)).mono
        le_rfl ?_
      rintro Z' c' ⟨rfl, rfl⟩
      have hz : zsl (.aset aCV 40 43) (Z1.setv 43 d) =
          (Z1.setv 43 d).seta aCV k d := by
        show (Z1.setv 43 d).seta aCV ((Z1.setv 43 d).v 40).toNat ((Z1.setv 43 d).v 43) = _
        rw [h40, Int.toNat_natCast, ZS.setv_v, if_pos rfl]
      rw [hz]
      refine ⟨by omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro j hj
        rw [ZS.seta_a, ZS.setv_a]
        by_cases hjk : j = k
        · rw [if_pos ⟨rfl, hjk⟩, hjk]
        · rw [if_neg (fun h => hjk h.2)]; exact hI1 j (by omega)
      · intro y hy
        have hy43 : y ≠ 43 := by rintro rfl; simp at hy
        rw [ZS.seta_v, ZS.setv_v, if_neg hy43]; exact hI2 y hy
      · intro t ht
        funext l
        rw [ZS.seta_a, ZS.setv_a, if_neg (fun h => ht h.1)]; exact congrFun (hI3 t ht) l
      · rw [ZS.seta_e, ZS.setv_e]; exact hI4
      · rw [ZS.seta_v, ZS.setv_v, if_neg (by decide)]
      · rw [ZS.seta_v, ZS.setv_v, if_neg (by decide)]
      · rw [ZS.seta_v, ZS.setv_v, if_neg (by decide)]
  have H := zforC (E := E) (w := w) 40 vNC 41 42 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (.seq (.coin 43 vPP) (.aset aCV 40 43)) NC
    (1 + cA aCV) c hNw Inv hframe hstep Z
    ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, rfl⟩ hvN
  refine RS3_RR.ZRC.mono H (coin_cost_le NC (cA_le aCV)) ?_
  rintro Z' c' ⟨h1, ⟨hA, hV, hT, hE⟩, -⟩
  exact ⟨h1, hA, hV, hT, hE⟩

end RS3_PR9


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RS3_RR.N.A RecoveryStorage3SUM.PR

def sconv (u o : Fin NV) : HS := seqs [.add o u vC, .umod o o vB, .sub o o vC]

def cpBody : HS := seqs [.add vGX vGX 42, .eget 43 vPX, sconv 43 44, .eset vGX 44,
  .add vPX vPX 42, .add vPX vPX 42]

def copyC : HS := seqs [.eget vA vBD, .udiv vA vA WGV, .eset vWP vA, powHS WGV vB 43 44 45,
  .setc vC 2, .udiv vC vB vC, .setc 40 1, .sub vNN vA 40, .add vGX vWP 40, .eget 41 vPS,
  sconv 41 42, .eset vGX 42, .setc 40 6, .add vPX vBD 40, forLoop 40 vNN 41 42 cpBody,
  .add vWP vWP vA, .setc vC 1, .add vWP vWP vC, .setc vC 2, .add vG vG vC]

def Wc : List (Fin NV) := [vWP, vG, vA, vB, vC, vNN, vGX, vPX, 40, 41, 42, 43, 44, 45]

theorem copyC_free : copyC.EvalFree ∧ copyC.CoinFree := by
  constructor <;> simp [copyC, cpBody, sconv, seqs, forLoop, powHS, HS.EvalFree, HS.CoinFree]

theorem hexec_seqs_append {E : Env} {w : ℕ} (l1 l2 : List HS) :
    ∀ {A : St w} {c t : ℕ} {A' : St w} {c' : ℕ},
    HExec E (.seq (seqs l1) (seqs l2)) A c t A' c' → HExec E (seqs (l1 ++ l2)) A c t A' c' := by
  induction l1 with
  | nil =>
    intro A c t A' c' h
    cases h with
    | seq _ _ _ _ A1 c1 _ _ t1 t2 ha hb =>
      simp only [seqs] at ha
      cases ha
      simpa using hb
  | cons a l ih =>
    intro A c t A' c' h
    cases h with
    | seq _ _ _ _ A1 c1 _ _ t1 t2 ha hb =>
      simp only [seqs] at ha
      cases ha with
      | seq _ _ _ _ A0 c0 _ _ s1 s2 ha1 ha2 =>
        rw [Nat.add_assoc]
        exact HExec.seq _ _ _ _ _ _ _ _ _ _ ha1 (ih (HExec.seq _ _ _ _ _ _ _ _ _ _ ha2 hb))

theorem ZRuns.app {E : Env} {w : ℕ} {l1 l2 : List HS} {Z : ZS} {k : ℕ} {P : ZS → Prop}
    (h : ZRuns E w (.seq (seqs l1) (seqs l2)) Z k P) : ZRuns E w (seqs (l1 ++ l2)) Z k P := by
  intro c
  obtain ⟨t, A', c', hE, hP, hk⟩ := h c
  exact ⟨t, A', c', hexec_seqs_append l1 l2 hE, hP, hk⟩

def FrE (W : List (Fin NV)) (Y Y' : ZS) : Prop := (∀ y, y ∉ W → Y'.v y = Y.v y) ∧ Y'.a = Y.a

theorem FrE_zsl (s : HS) (W : List (Fin NV)) (hv : ∀ y, y ∉ W → s.wv y = false)
    (ha : ∀ t, s.wa t = false) (Y : ZS) : FrE W Y (zsl s Y) :=
  ⟨fun y hy => zsl_v_frame s y (hv y hy) Y, funext fun t => zsl_a_frame s t (ha t) Y⟩

theorem sconv_arith (wg : ℕ) (hwg : 1 ≤ wg) (x : ℤ) (h1 : -1 ≤ x) (h2 : x < 2 ^ (wg - 1)) :
    (((BitVec.ofInt wg x).toNat : ℤ) + 2 ^ (wg - 1)) % 2 ^ wg - 2 ^ (wg - 1) = x ∧
    0 ≤ ((BitVec.ofInt wg x).toNat : ℤ) ∧ ((BitVec.ofInt wg x).toNat : ℤ) < 2 ^ wg := by
  have hM : (2:ℤ) ^ wg = 2 * 2 ^ (wg - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hH : (1:ℤ) ≤ 2 ^ (wg - 1) := one_le_pow₀ (by norm_num)
  have hpos : (0:ℤ) < 2 ^ wg := by positivity
  have hu : ((BitVec.ofInt wg x).toNat : ℤ) = x % 2 ^ wg := by
    rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    push_cast; rfl
  rw [hu]
  refine ⟨?_, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  rw [Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

def L1 : List HS := [.eget vA vBD, .udiv vA vA WGV, .eset vWP vA]
def L2 : List HS := [.setc vC 2, .udiv vC vB vC, .setc 40 1, .sub vNN vA 40, .add vGX vWP 40,
  .eget 41 vPS, sconv 41 42, .eset vGX 42, .setc 40 6, .add vPX vBD 40]
def L3 : List HS := [.add vWP vWP vA, .setc vC 1, .add vWP vWP vC, .setc vC 2, .add vG vG vC]

theorem copyC_eq : copyC = seqs (L1 ++ (powHS WGV vB 43 44 45 ::
    (L2 ++ (forLoop 40 vNN 41 42 cpBody :: L3)))) := rfl

theorem zcost_L2 : zcost (seqs L2) ≤ 40 := by decide
theorem zcost_L3 : zcost (seqs L3) ≤ 30 := by decide

section
variable {E : Env} {w : ℕ}

theorem blk1 (Y : ZS) (Bd wg wp n : ℕ) (hBD : Y.v vBD = Bd) (hWG : Y.v WGV = wg)
    (hWP : Y.v vWP = wp) (he : Y.e Bd = (n:ℤ) * wg) (hwg : 1 ≤ wg)
    (b1 : (Bd : ℤ) < 2 ^ (w - 1)) (b2 : (wp : ℤ) < 2 ^ (w - 1))
    (b3 : (n : ℤ) * wg < 2 ^ (w - 1)) (b4 : (wg : ℤ) < 2 ^ (w - 1)) :
    ZRuns E w (seqs L1) Y 3 (fun Y' => Y'.v vA = n ∧
      (∀ m, Y'.e m = if m = wp then (n : ℤ) else Y.e m) ∧ FrE [vA] Y Y') := by
  have hdiv : (n : ℤ) * wg / wg = n :=
    Int.mul_ediv_cancel _ (by exact_mod_cast (by omega : wg ≠ 0))
  refine zsl_runs _ _ ?_ ⟨?_, ?_, FrE_zsl _ _ (by decide) (by decide) Y⟩
  · simp +decide [L1, seqs, zok, zsl, hBD, hWG, hWP, he, b1, b2, b3, b4]
    positivity
  · simp +decide [L1, seqs, zsl, hBD, hWG, he, hdiv]
  · intro m; simp +decide [L1, seqs, zsl, hBD, hWG, hWP, he, hdiv]

theorem blk2 (Y : ZS) (Bd wg wp n : ℕ) (u0 x0 : ℤ) (hB : Y.v vB = 2 ^ wg) (hA : Y.v vA = n)
    (hWP : Y.v vWP = wp) (hPS : Y.v vPS = Bd + 1) (hBD : Y.v vBD = Bd)
    (he : Y.e (Bd + 1) = u0) (hx : (u0 + 2 ^ (wg - 1)) % 2 ^ wg - 2 ^ (wg - 1) = x0)
    (hu1 : 0 ≤ u0) (hu2 : u0 < 2 ^ wg) (hwg : 1 ≤ wg)
    (b1 : (2:ℤ) ^ wg * 4 ≤ 2 ^ (w - 1)) (b2 : (Bd : ℤ) + 10 < 2 ^ (w - 1))
    (b3 : (wp : ℤ) + 1 < 2 ^ (w - 1)) :
    ZRuns E w (seqs L2) Y (zcost (seqs L2)) (fun Y' => Y'.v vC = 2 ^ (wg - 1) ∧
      Y'.v vNN = n - 1 ∧ Y'.v vGX = wp + 1 ∧ Y'.v vPX = Bd + 6 ∧
      (∀ m, Y'.e m = if m = wp + 1 then x0 else Y.e m) ∧
      FrE [vC, 40, vNN, vGX, 41, 42, vPX] Y Y') := by
  have hM : (2:ℤ) ^ wg = 2 * 2 ^ (wg - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hH : (1:ℤ) ≤ 2 ^ (wg - 1) := one_le_pow₀ (by norm_num)
  have hdiv2 : (2:ℤ) ^ wg / 2 = 2 ^ (wg - 1) := by
    rw [hM]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have t1 : ((Bd : ℤ) + 1).toNat = Bd + 1 := by omega
  have t2 : ((wp : ℤ) + 1).toNat = wp + 1 := by omega
  refine zsl_runs _ _ ?_ ⟨?_, ?_, ?_, ?_, ?_, FrE_zsl _ _ (by decide) (by decide) Y⟩
  · simp +decide [L2, sconv, seqs, zok, zsl, hB, hA, hWP, hPS, hBD, he, hdiv2, t1, t2]
    omega
  · simp +decide [L2, sconv, seqs, zsl, hB, hdiv2]
  · simp +decide [L2, sconv, seqs, zsl, hA]
  · simp +decide [L2, sconv, seqs, zsl, hWP]
  · simp +decide [L2, sconv, seqs, zsl, hBD]
  · intro m; simp +decide [L2, sconv, seqs, zsl, hB, hA, hWP, hPS, hBD, he, hdiv2, t1, t2, hx]

theorem body_run (Y : ZS) (Bd wg wp k : ℕ) (u x : ℤ) (hGX : Y.v vGX = (wp : ℤ) + 1 + k)
    (hPX : Y.v vPX = (Bd : ℤ) + 6 + 2 * k) (hB : Y.v vB = 2 ^ wg) (hC : Y.v vC = 2 ^ (wg - 1))
    (h1 : Y.v 42 = 1) (he : Y.e (Bd + 6 + 2 * k) = u)
    (hx : (u + 2 ^ (wg - 1)) % 2 ^ wg - 2 ^ (wg - 1) = x)
    (hu1 : 0 ≤ u) (hu2 : u < 2 ^ wg) (hwg : 1 ≤ wg)
    (b1 : (2:ℤ) ^ wg * 4 ≤ 2 ^ (w - 1)) (b2 : (Bd : ℤ) + 6 + 2 * k < 2 ^ (w - 1))
    (b3 : (wp : ℤ) + 2 + k < 2 ^ (w - 1)) :
    ZRuns E w cpBody Y 8 (fun Y' => Y'.v vGX = (wp : ℤ) + 1 + (k + 1 : ℕ) ∧
      Y'.v vPX = (Bd : ℤ) + 6 + 2 * (k + 1 : ℕ) ∧
      (∀ m, Y'.e m = if m = wp + k + 2 then x else Y.e m) ∧ FrE [vGX, 43, 44, vPX] Y Y') := by
  have hM : (2:ℤ) ^ wg = 2 * 2 ^ (wg - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hH : (1:ℤ) ≤ 2 ^ (wg - 1) := one_le_pow₀ (by norm_num)
  have t1 : ((Bd : ℤ) + 6 + 2 * k).toNat = Bd + 6 + 2 * k := by omega
  have t2 : ((wp : ℤ) + 1 + k + 1).toNat = wp + k + 2 := by omega
  refine zsl_runs _ _ ?_ ⟨?_, ?_, ?_, FrE_zsl _ _ (by decide) (by decide) Y⟩
  · simp +decide [cpBody, sconv, seqs, zok, zsl, hGX, hPX, hB, hC, h1, he, t1, t2]
    omega
  · simp +decide [cpBody, sconv, seqs, zsl, hGX, h1]; ring
  · simp +decide [cpBody, sconv, seqs, zsl, hPX, h1]; ring
  · intro m; simp +decide [cpBody, sconv, seqs, zsl, hGX, hPX, hB, hC, h1, he, t1, t2, hx]

end

def ecp (e : ℕ → ℤ) (wp : ℕ) (L : List ℤ) (j : ℕ) : ℕ → ℤ :=
  fun m => if wp ≤ m ∧ m ≤ wp + j then L.getD (m - wp) 0 else e m

theorem ecp_one (e : ℕ → ℤ) (wp : ℕ) (a : ℤ) (ws : List ℤ) (m : ℕ) :
    (if m = wp + 1 then ws.getD 0 0 else if m = wp then a else e m) =
      ecp e wp (a :: ws) 1 m := by
  unfold ecp
  by_cases h1 : m = wp + 1
  · subst h1; simp
  · by_cases h2 : m = wp
    · subst h2; simp
    · rw [if_neg h1, if_neg h2, if_neg (by omega)]

theorem ecp_step (e : ℕ → ℤ) (wp : ℕ) (L : List ℤ) (j m : ℕ) :
    (if m = wp + j + 1 then L.getD (j + 1) 0 else ecp e wp L j m) = ecp e wp L (j + 1) m := by
  unfold ecp
  by_cases h1 : m = wp + j + 1
  · subst h1; rw [if_pos rfl, if_pos (by omega)]; congr 1; omega
  · rw [if_neg h1]
    by_cases h2 : wp ≤ m ∧ m ≤ wp + j
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem ecp_far (e : ℕ → ℤ) (wp : ℕ) (L : List ℤ) (j m : ℕ) (h : wp + j < m) :
    ecp e wp L j m = e m := by
  unfold ecp; rw [if_neg (by omega)]

theorem ecp_in (e : ℕ → ℤ) (wp : ℕ) (L : List ℤ) (j i : ℕ) (h : i ≤ j) :
    ecp e wp L j (wp + i) = L.getD i 0 := by
  unfold ecp; rw [if_pos (by omega)]; congr 1; omega

theorem ecp_out (e : ℕ → ℤ) (wp : ℕ) (L : List ℤ) (j m : ℕ) (h : m < wp ∨ wp + j < m) :
    ecp e wp L j m = e m := by
  unfold ecp; rw [if_neg (by omega)]

def W0 : List (Fin NV) := [vA, vB, vC, vNN, vGX, vPX, 40, 41, 42, 43, 44, 45]

def CInv (Z : ZS) (wp Bd wg : ℕ) (ws : List ℤ) (k : ℕ) (Y : ZS) : Prop :=
  Y.v vGX = (wp : ℤ) + 1 + k ∧ Y.v vPX = (Bd : ℤ) + 6 + 2 * k ∧ Y.v vB = 2 ^ wg ∧
    Y.v vC = 2 ^ (wg - 1) ∧ Y.v vA = ws.length ∧
    (∀ m, Y.e m = ecp Z.e wp ((ws.length : ℤ) :: ws) (k + 1) m) ∧ Y.a = Z.a ∧
    (∀ y, y ∉ W0 → Y.v y = Z.v y)

theorem CInv_setv (Z : ZS) (wp Bd wg : ℕ) (ws : List ℤ) (k : ℕ) (Y : ZS) (x : Fin NV) (u : ℤ)
    (hx : x = 40 ∨ x = 41 ∨ x = 42) (h : CInv Z wp Bd wg ws k Y) :
    CInv Z wp Bd wg ws k (Y.setv x u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have n1 : vGX ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
  have n2 : vPX ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
  have n3 : vB ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
  have n4 : vC ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
  have n5 : vA ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
  have xW : x ∈ W0 := by rcases hx with rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, h6, h7, fun y hy => ?_⟩
  · rw [ZS.setv_v, if_neg n1, h1]
  · rw [ZS.setv_v, if_neg n2, h2]
  · rw [ZS.setv_v, if_neg n3, h3]
  · rw [ZS.setv_v, if_neg n4, h4]
  · rw [ZS.setv_v, if_neg n5, h5]
  · rw [ZS.setv_v, if_neg (by rintro rfl; exact hy xW), h8 y hy]

section
variable {E : Env} {w : ℕ}

theorem loop_step (Z : ZS) (Bd wg wp : ℕ) (ws : List ℤ) (k : ℕ) (Y : ZS)
    (hk : k + 1 < ws.length) (hwg : 1 ≤ wg)
    (hent : -1 ≤ ws.getD (k + 1) 0 ∧ ws.getD (k + 1) 0 < 2 ^ (wg - 1))
    (hea : Z.e (Bd + 4 + 2 * (k + 1)) = ((BitVec.ofInt wg (ws.getD (k + 1) 0)).toNat : ℤ))
    (hwpB : wp + 1 + ws.length ≤ Bd)
    (b1 : (2:ℤ) ^ wg * 4 ≤ 2 ^ (w - 1)) (b2 : (Bd : ℤ) + 2 * ws.length + 10 < 2 ^ (w - 1))
    (hI : CInv Z wp Bd wg ws k Y) (h1 : Y.v 42 = 1) :
    ZRuns E w cpBody Y 8 (fun Y' => CInv Z wp Bd wg ws (k + 1) Y' ∧ Y'.v 40 = Y.v 40 ∧
      Y'.v vNN = Y.v vNN ∧ Y'.v 42 = Y.v 42) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hI
  obtain ⟨c1, c2, c3⟩ := sconv_arith wg hwg _ hent.1 hent.2
  have he : Y.e (Bd + 6 + 2 * k) =
      ((BitVec.ofInt wg (ws.getD (k + 1) 0)).toNat : ℤ) := by
    rw [i6, ecp_far _ _ _ _ _ (by omega), ← hea]; congr 1; omega
  refine (body_run (E := E) (w := w) Y Bd wg wp k _ _ i1 i2 i3 i4 h1 he c1 c2 c3 hwg b1
    (by omega) (by omega)).mono le_rfl ?_
  rintro Y' ⟨j1, j2, j3, ⟨j4, j5⟩⟩
  have g1 : Y'.v vB = Y.v vB := j4 vB (by decide)
  have g2 : Y'.v vC = Y.v vC := j4 vC (by decide)
  have g3 : Y'.v vA = Y.v vA := j4 vA (by decide)
  refine ⟨⟨j1, j2, g1.trans i3, g2.trans i4, g3.trans i5, fun m => ?_, j5.trans i7,
    fun y hy => ?_⟩, j4 40 (by decide), j4 vNN (by decide), j4 42 (by decide)⟩
  · have hs := ecp_step Z.e wp ((ws.length : ℤ) :: ws) (k + 1) m
    rw [show wp + (k + 1) + 1 = wp + k + 2 by omega,
      show ((ws.length : ℤ) :: ws).getD (k + 1 + 1) 0 = ws.getD (k + 1) 0 by simp] at hs
    rw [j3 m, i6 m]; exact hs
  · have : y ∉ [vGX, 43, 44, vPX] := fun h => hy (by
      have hs : ∀ z ∈ ([vGX, 43, 44, vPX] : List (Fin NV)), z ∈ W0 := by decide
      exact hs y h)
    rw [j4 y this, i8 y hy]

theorem loop_run (Z : ZS) (Bd wg wp : ℕ) (ws : List ℤ) (Y : ZS)
    (hlen : 1 ≤ ws.length) (hwg : 1 ≤ wg)
    (hent : ∀ a < ws.length, -1 ≤ ws.getD a 0 ∧ ws.getD a 0 < 2 ^ (wg - 1))
    (hea : ∀ a, 1 ≤ a → a < ws.length →
      Z.e (Bd + 4 + 2 * a) = ((BitVec.ofInt wg (ws.getD a 0)).toNat : ℤ))
    (hwpB : wp + 1 + ws.length ≤ Bd)
    (b1 : (2:ℤ) ^ wg * 4 ≤ 2 ^ (w - 1)) (b2 : (Bd : ℤ) + 2 * ws.length + 10 < 2 ^ (w - 1))
    (hI : CInv Z wp Bd wg ws 0 Y) (hN : Y.v vNN = ((ws.length - 1 : ℕ) : ℤ)) :
    ZRuns E w (forLoop 40 vNN 41 42 cpBody) Y ((ws.length - 1) * (8 + 7) + 12)
      (fun Y' => CInv Z wp Bd wg ws (ws.length - 1) Y') := by
  have hNw : ((ws.length - 1 : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : ((ws.length - 1 : ℕ) : ℤ) ≤ ws.length := by omega
    omega
  have hz := zfor (E := E) (w := w) 40 vNN 41 42 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) cpBody (ws.length - 1) 8 hNw
    (fun k Y => CInv Z wp Bd wg ws k Y)
    (fun k Y x u hx h => CInv_setv Z wp Bd wg ws k Y x u hx h)
    (fun k hk Y hY _ h1 _ => loop_step Z Bd wg wp ws k Y (by omega) hwg
      (hent (k + 1) (by omega)) (hea (k + 1) (by omega) (by omega)) hwpB b1 b2 hY h1)
  exact (hz Y hI hN).mono le_rfl (fun _ h => h.1)

theorem blk3 (Y : ZS) (wp n g : ℕ) (hWP : Y.v vWP = wp) (hA : Y.v vA = n) (hG : Y.v vG = g) :
    ZRuns E w (seqs L3) Y (zcost (seqs L3)) (fun Y' => Y'.v vWP = (wp : ℤ) + 1 + n ∧
      Y'.v vG = (g : ℤ) + 2 ∧ Y'.e = Y.e ∧ FrE [vWP, vC, vG] Y Y') := by
  refine zsl_runs _ _ (by simp [L3, seqs, zok]) ⟨?_, ?_, zsl_e_frame _ rfl Y,
    FrE_zsl _ _ (by decide) (by decide) Y⟩
  · simp +decide [L3, seqs, zsl, hWP, hA]; ring
  · simp +decide [L3, seqs, zsl, hG]

end

theorem nmem_sub {l1 l2 : List (Fin NV)} (h : ∀ z ∈ l1, z ∈ l2) {y : Fin NV} (hy : y ∉ l2) :
    y ∉ l1 := fun h' => hy (h y h')

theorem copy_cost (n wg c2 c3 : ℕ) (h2 : c2 ≤ 40) (h3 : c3 ≤ 30) :
    3 + ((8 * wg + 16) + (c2 + (((n - 1) * (8 + 7) + 12) + c3))) ≤ 20 * n + 8 * wg + 200 := by
  omega

theorem copy_run {E : Env} {w : ℕ} (Z : ZS) (Bd wg wp g : ℕ) (ws : List ℤ)
    (hlen : 1 ≤ ws.length) (hwg : 1 ≤ wg) (hwgw : 2 * wg + 2 ≤ w)
    (hent : ∀ a < ws.length, -1 ≤ ws.getD a 0 ∧ ws.getD a 0 < 2 ^ (wg - 1))
    (hBdw : Bd + 2 * ws.length + 10 < 2 ^ (w - 1))
    (hwpB : wp + 1 + ws.length ≤ Bd)
    (hlw : ws.length * wg < 2 ^ wg)
    (hvBD : Z.v vBD = Bd) (hWG : Z.v WGV = wg) (hWP : Z.v vWP = wp) (hPS : Z.v vPS = Bd + 1)
    (hvG : Z.v vG = g)
    (he0 : Z.e Bd = ws.length * wg)
    (he1 : Z.e (Bd + 1) = ((BitVec.ofInt wg (ws.getD 0 0)).toNat : ℤ))
    (hea : ∀ a, 1 ≤ a → a < ws.length →
      Z.e (Bd + 4 + 2 * a) = ((BitVec.ofInt wg (ws.getD a 0)).toNat : ℤ)) :
    ZRuns E w copyC Z (20 * ws.length + 8 * wg + 200) (fun Z' =>
      (∀ i, i ≤ ws.length → Z'.e (wp + i) = ((ws.length : ℤ) :: ws).getD i 0) ∧
      (∀ m, (m < wp ∨ wp + ws.length < m) → Z'.e m = Z.e m) ∧
      Z'.v vWP = wp + 1 + ws.length ∧ Z'.v vG = g + 2 ∧
      (∀ y, y ∉ Wc → Z'.v y = Z.v y) ∧ Z'.a = Z.a) := by
  have hpw : (0:ℤ) < 2 ^ wg := by positivity
  have hP : (2:ℤ) ^ wg * 4 ≤ 2 ^ (w - 1) := by
    have : 2 ^ wg * 4 ≤ 2 ^ (w - 1) := by
      rw [show 4 = 2 ^ 2 by rfl, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hBdz : (Bd : ℤ) + 2 * ws.length + 10 < 2 ^ (w - 1) := by exact_mod_cast hBdw
  have hlwz : (ws.length : ℤ) * wg < 2 ^ wg := by exact_mod_cast hlw
  have hwgz : (wg : ℤ) < 2 ^ wg := by exact_mod_cast Nat.lt_two_pow_self
  have hwpz : (wp : ℤ) + 1 + ws.length ≤ Bd := by exact_mod_cast hwpB
  have hl0 : (0 : ℤ) ≤ ws.length := by positivity
  obtain ⟨c01, c02, c03⟩ := sconv_arith wg hwg _ (hent 0 hlen).1 (hent 0 hlen).2
  have key : ZRuns E w copyC Z (3 + ((8 * wg + 16) + (zcost (seqs L2) +
      (((ws.length - 1) * (8 + 7) + 12) + zcost (seqs L3))))) (fun Z' =>
      (∀ i, i ≤ ws.length → Z'.e (wp + i) = ((ws.length : ℤ) :: ws).getD i 0) ∧
      (∀ m, (m < wp ∨ wp + ws.length < m) → Z'.e m = Z.e m) ∧
      Z'.v vWP = wp + 1 + ws.length ∧ Z'.v vG = g + 2 ∧
      (∀ y, y ∉ Wc → Z'.v y = Z.v y) ∧ Z'.a = Z.a) := by
    rw [copyC_eq]
    refine ZRuns.app ?_
    refine ZRuns.seq (blk1 (E := E) (w := w) Z Bd wg wp ws.length hvBD hWG hWP he0 hwg
      (by linarith) (by linarith) (by linarith) (by linarith)) ?_
    rintro Z1 ⟨a1, a2, a3, a4⟩
    have z1WG : Z1.v WGV = wg := by rw [a3 WGV (by decide), hWG]
    refine ZRuns.seq (powHS_run (E := E) (w := w) WGV vB 43 44 45 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) Z1 wg z1WG (by linarith)) ?_
    rintro Z2 ⟨p1, p2, p3, p4⟩
    have z2A : Z2.v vA = ws.length := by rw [p2 vA (by decide), a1]
    have z2WP : Z2.v vWP = wp := by rw [p2 vWP (by decide), a3 vWP (by decide), hWP]
    have z2PS : Z2.v vPS = Bd + 1 := by rw [p2 vPS (by decide), a3 vPS (by decide), hPS]
    have z2BD : Z2.v vBD = Bd := by rw [p2 vBD (by decide), a3 vBD (by decide), hvBD]
    have z2e : Z2.e (Bd + 1) = ((BitVec.ofInt wg (ws.getD 0 0)).toNat : ℤ) := by
      rw [p4, a2, if_neg (by omega), he1]
    refine ZRuns.app ?_
    refine ZRuns.seq (blk2 (E := E) (w := w) Z2 Bd wg wp ws.length _ _ p1 z2A z2WP z2PS z2BD
      z2e c01 c02 c03 hwg hP (by linarith) (by linarith)) ?_
    rintro Z3 ⟨q1, q2, q3, q4, q5, q6, q7⟩
    have hI3 : CInv Z wp Bd wg ws 0 Z3 := by
      refine ⟨by rw [q3]; push_cast; ring, by rw [q4]; push_cast; ring,
        by rw [q6 vB (by decide), p1], q1, by rw [q6 vA (by decide), z2A],
        fun m => ?_, by rw [q7, p3, a4], fun y hy => ?_⟩
      · rw [q5 m, p4, a2 m]; exact ecp_one _ _ _ _ _
      · rw [q6 y (nmem_sub (by decide) hy), p2 y (nmem_sub (by decide) hy),
          a3 y (nmem_sub (by decide) hy)]
    have hN3 : Z3.v vNN = ((ws.length - 1 : ℕ) : ℤ) := by rw [q2]; omega
    refine ZRuns.seq (loop_run (E := E) (w := w) Z Bd wg wp ws Z3 hlen hwg hent hea hwpB hP hBdz
      hI3 hN3) ?_
    rintro Z4 ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
    have z4WP : Z4.v vWP = wp := by rw [r8 vWP (by decide), hWP]
    have z4G : Z4.v vG = g := by rw [r8 vG (by decide), hvG]
    refine (blk3 (E := E) (w := w) Z4 wp ws.length g z4WP r5 z4G).mono le_rfl ?_
    rintro Z5 ⟨s1, s2, s3, s4, s5⟩
    refine ⟨fun i hi => ?_, fun m hm => ?_, s1, s2, fun y hy => ?_, by rw [s5, r7]⟩
    · rw [s3, r6, ecp_in _ _ _ _ _ (by omega)]
    · rw [s3, r6, ecp_out _ _ _ _ _ (by omega)]
    · rw [s4 y (nmem_sub (by decide) hy), r8 y (nmem_sub (by decide) hy)]
  exact key.mono (copy_cost _ _ _ _ zcost_L2 zcost_L3) (fun _ h => h)

end RS3_PR9


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RS3_RR.N.A RecoveryStorage3SUM.PR

theorem ofInt_toNat_eq (wg : ℕ) (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 2 ^ wg) :
    (((BitVec.ofInt wg x).toNat : ℕ) : ℤ) = x := by
  rw [BitVec.toNat_ofInt]
  have : x % (2 ^ wg : ℕ) = x := by
    rw [Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]
  rw [this, Int.toNat_of_nonneg h0]

theorem numCoins_int (pr : Params) :
    ((numCoins pr : ℕ) : ℤ) = (if rainbowRegime pr then (1 : ℤ) else 0) *
      ((pr.ell : ℤ) * ((pr.m : ℤ) + 2 * (pr.t : ℤ))) := by
  unfold numCoins blockLen
  split_ifs <;> push_cast <;> ring

theorem tauB_nat (Bd a : ℕ) (ha : 1 ≤ a) : tauB Bd ((a : ℤ) + 1) = Bd + 4 + 2 * a := by
  have h := tauB_big Bd ((a : ℤ) + 1) (by omega)
  have : ((tauB Bd ((a : ℤ) + 1) : ℕ) : ℤ) = ((Bd + 4 + 2 * a : ℕ) : ℤ) := by
    rw [h]; push_cast; ring
  exact_mod_cast this

theorem tauB_nat0 (Bd : ℕ) : tauB Bd (((0 : ℕ) : ℤ) + 1) = Bd + 1 := by
  simpa using tauB_one Bd

noncomputable def preC (bg c0 : ℕ) (P : List OInstr) : HS :=
  .seq (ph1 bg c0) (.seq ph2 (.seq (.setc vNC 0) (.seq (.setc vPP 1)
    (.seq (interpA BLK P) ph4))))

structure Hdr (X : PCtx) (Xs : Finset ℤ) (p : ℕ) (ws : List ℤ) : Prop where
  len6 : 6 ≤ ws.length
  ent : ∀ a < ws.length, -1 ≤ ws.getD a 0 ∧ ws.getD a 0 < 2 ^ (wgOf X p - 1)
  g0 : ws.getD 0 0 = (if rainbowRegime (X.fnPar Xs p) then 1 else 0)
  g2 : ws.getD 2 0 = (X.fnPar Xs p).P
  g3 : ws.getD 3 0 = (X.fnPar Xs p).ell
  g4 : ws.getD 4 0 = (X.fnPar Xs p).m
  g5 : ws.getD 5 0 = (X.fnPar Xs p).t
  nc : numCoins (X.fnPar Xs p) ≤ ws.length

theorem hdr_of (X : PCtx) (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (p : ℕ) (hp1 : X.Rp ≤ p)
    (hp2 : p < 2 * X.Rp) (Xs : Finset ℤ) (Pc NC : ℕ) (v : ℕ → ℕ) :
    Hdr X Xs p (wsOf X Xs p Pc NC v) := by
  have W := wf_of X hG hn0 p hp1 hp2
  have hP2 : 2 ≤ (X.fnPar Xs p).P := primeAbove_pos _
  have hS := fn_stored (2 * p) X.T X.cfg.D (X.fnF Xs p)
    (fun i => draw (N.arrCoins Pc NC v i) (X.fnPar Xs p).P) (fun _ => 0)
  have hE := fn_entry (2 * p) X.T X.cfg.D X.Gd.bg (X.fnF Xs p)
    (fun i => draw (N.arrCoins Pc NC v i) (X.fnPar Xs p).P) (by have := W.hp1; omega) W.hT1 (by have := W.hTp; omega)
    (selfmap _ _ _ p (by omega)) hG.2.2.2.2 X.Gd.hbg (fun i => draw_lt _ (by omega))
  exact ⟨hS.1, hE, hS.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    hS.2.2.2.2.2.2.2.1⟩

end RS3_PR9


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RS3_RR.N.A RecoveryStorage3SUM.PR

def K25 (Z Z' : ZS) : Prop :=
  (∀ y : Fin NV, y.val < 25 → Z'.v y = Z.v y) ∧ (∀ t : Fin NA, t.val < 28 → Z'.a t = Z.a t)

theorem K25.trans {Z1 Z2 Z3 : ZS} (h1 : K25 Z1 Z2) (h2 : K25 Z2 Z3) : K25 Z1 Z3 :=
  ⟨fun y hy => (h2.1 y hy).trans (h1.1 y hy), fun t ht => (h2.2 t ht).trans (h1.2 t ht)⟩

theorem K25_of_Fr {W : List (Fin NV)} {Z Z' : ZS} (h : Fr W Z Z') (hW : ∀ y ∈ W, 25 ≤ y.val) :
    K25 Z Z' :=
  ⟨fun y hy => h.1 y (fun hm => absurd (hW y hm) (by omega)), fun t _ => by rw [h.2.1]⟩

theorem K25_setv (Z : ZS) (x : Fin NV) (hx : 25 ≤ x.val) (u : ℤ) : K25 Z (Z.setv x u) :=
  ⟨fun y hy => by
    rw [ZS.setv_v, if_neg (fun h => by subst h; omega)], fun t _ => rfl⟩

theorem K25_of_va {W : List (Fin NV)} {Z Z' : ZS} (hv : ∀ y, y ∉ W → Z'.v y = Z.v y)
    (ha : Z'.a = Z.a) (hW : ∀ y ∈ W, 25 ≤ y.val) : K25 Z Z' :=
  ⟨fun y hy => hv y (fun hm => absurd (hW y hm) (by omega)), fun t _ => by rw [ha]⟩

theorem W1_ge : ∀ y ∈ W1, 25 ≤ y.val := by decide
theorem W2_ge : ∀ y ∈ W2, 25 ≤ y.val := by decide
theorem W4_ge : ∀ y ∈ W4, 25 ≤ y.val := by decide

theorem pow_facts (w : ℕ) (hw : 4 ≤ w) : 2 ^ (w - 2) = 2 * 2 ^ (w - 3) ∧
    2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
  constructor
  · rw [← pow_succ']; congr 1; omega
  · rw [← pow_succ']; congr 1; omega

theorem gBase_succ (X : PCtx) (g : ℕ) : X.gBase (g + 1) = X.gBase g + 2 ^ gx X.cfg X.Gd X.n := by
  unfold PCtx.gBase; ring

theorem bd_bound (X : PCtx) (g : ℕ) (hw : 4 ≤ X.w)
    (hgb : (g + 2) * 2 ^ gx X.cfg X.Gd X.n ≤ 2 ^ (X.w - 3)) :
    X.gBase g + 2 * 2 ^ gx X.cfg X.Gd X.n + 2 ^ (X.w - 3) ≤ 2 ^ (X.w - 1) ∧
    2 ^ (X.w - 2) ≤ X.gBase g := by
  obtain ⟨h1, h2⟩ := pow_facts X.w hw
  unfold PCtx.gBase
  constructor
  · nlinarith
  · omega

theorem pre_run (X : PCtx) (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (p : ℕ) (hp1 : X.Rp ≤ p)
    (hp2 : p < 2 * X.Rp) (Xs : Finset ℤ) (xi : List ℤ) (hxi : ∀ i ∈ xi, 0 ≤ i ∧ i < X.n)
    (hxl : xi.length ≤ X.n) (hvals : valsOf X.as xi = Xs.sort (· ≤ ·)) (g : ℕ) (Z0 : ZS) (c : ℕ)
    (hvP : Z0.v vP = p) (hvN : Z0.v vN = X.n) (hvXL : Z0.v vXL = xi.length)
    (hRP : Z0.v vRP = X.Rp) (hWH : Z0.v vWH = X.w) (hvT : Z0.v vT = X.T) (hvG : Z0.v vG = g)
    (hXI : ∀ i < xi.length, Z0.a aXI i = xi.getD i 0)
    (hAS : ∀ i < X.n, Z0.a aAS i = X.as.getD i 0)
    (hBSO : ∀ i < X.n, Z0.a aBSO i = X.bso.getD i 0)
    (hMK : ∀ ia ib, ia < X.n → ib < X.n → Z0.a aMK (ia * X.n + ib) =
        if X.as.getD ia 0 + X.bso.getD ib 0 ∈ markedSet X.Rl.toFinset X.bs.toFinset then 1
        else 0)
    (hgb : (g + 2) * 2 ^ gx X.cfg X.Gd X.n ≤ 2 ^ (X.w - 3))
    (hEZ : ∀ m, X.gBase g ≤ m → Z0.e m = 0) :
    RS3_RR.ZRC X.E X.w (preC X.Gd.bg (c0Of X.Gd.P) X.Gd.P) Z0 c
      ((C1 X.Gd.bg (c0Of X.Gd.P) + 40 * X.w) + (zcost ph2 + (cC 0 + (cC 1 +
        (gCost X p Xs + zcost ph4)))))
      (fun Z c' => c' = c ∧ Z.v vPP = (X.fnPar Xs p).P ∧ Z.v vNC = numCoins (X.fnPar Xs p) ∧
        Z.v vNN = 2 * p ∧ Z.v WGV = wgOf X p ∧ Z.v vGX = 2 ^ gx X.cfg X.Gd X.n ∧
        Z.v vBD = X.gBase g ∧ K25 Z0 Z ∧
        (∀ m, (m < X.gBase g ∨ X.gBase (g + 1) ≤ m) → Z.e m = Z0.e m)) := by
  have W := wf_of X hG hn0 p hp1 hp2
  have hw16 := W.hw16
  have hwg1 := W.hwg1
  have hgxw := W.hgxw
  have hwga := W.hwga
  have hwagx := W.hwagx
  obtain ⟨hB1, hB2⟩ := bd_bound X g (by omega) hgb
  have hgs := gBase_succ X g
  have H := hdr_of X hG hn0 p hp1 hp2 Xs 1 0 (fun _ => 0)
  have hp3 : 2 ^ 13 ≤ 2 ^ (X.w - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBw1 : X.gBase g + 14 < 2 ^ (X.w - 1) := by omega
  have hBG : X.gBase g + 2 ^ gx X.cfg X.Gd X.n ≤ 2 ^ (X.w - 1) := by omega
  set G := gx X.cfg X.Gd X.n with hGdef
  set wg := wgOf X p with hwgdef
  have hpw : 2 ^ wg * 4 ≤ 2 ^ G := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpG : 2 ^ G ≤ 2 ^ (X.w - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpg1 : 2 ^ (wg - 1) * 2 = 2 ^ wg := by rw [← pow_succ]; congr 1; omega
  refine RS3_RR.ZRC.seq ((ph1_run X hG hn0 p hp1 hp2 g Z0 hvP hRP hWH hvG).toZRC c) ?_
  rintro Z1 c1 ⟨⟨a1, a2, a3, a4, aF⟩, rfl⟩
  have k1 : K25 Z0 Z1 := K25_of_Fr aF W1_ge
  have hT1 : Z1.v vT = X.T := by rw [k1.1 vT (by decide), hvT]
  refine RS3_RR.ZRC.seq ((ph2_run (E := X.E) (w := X.w) Z1 (X.gBase g) (2 * p) X.T a4
    (by push_cast; exact_mod_cast (by omega : X.gBase g + 1 < 2 ^ (X.w - 1))) a1 hT1).toZRC c1) ?_
  rintro Z2 c2 ⟨⟨⟨b1, b2, b3, b4, b5, b6⟩, be0, be1, beo, bF, bA⟩, rfl⟩
  have k2 : K25 Z1 Z2 := K25_of_va bF bA W2_ge
  refine RS3_RR.ZRC.seq ((zsl_runs (E := X.E) (w := X.w) (.setc vNC 0) Z2 trivial
    (P := fun Z' => Z' = Z2.setv vNC 0) rfl).toZRC c2) ?_
  rintro Z3 c3 ⟨rfl, rfl⟩
  refine RS3_RR.ZRC.seq ((zsl_runs (E := X.E) (w := X.w) (.setc vPP 1) (Z2.setv vNC 0) trivial
    (P := fun Z' => Z' = (Z2.setv vNC 0).setv vPP 1) rfl).toZRC _) ?_
  rintro Z4 c4 ⟨rfl, rfl⟩
  have k4 : K25 Z0 ((Z2.setv vNC 0).setv vPP 1) := k1.trans (k2.trans
    ((K25_setv _ vNC (by decide) 0).trans (K25_setv _ vPP (by decide) 1)))
  have e4 : ∀ y, y ≠ vPP → y ≠ vNC → ((Z2.setv vNC 0).setv vPP 1).v y = Z2.v y := by
    intro y h1 h2; simp [ZS.setv_v, h1, h2]
  have hwgw : wg ≤ X.w - 2 := by omega
  have hPw : ((1 : ℕ) : ℤ) * 2 ^ wg ≤ 2 ^ (X.w - 2) := by
    have : 2 ^ wg ≤ 2 ^ (X.w - 2) := Nat.pow_le_pow_right (by norm_num) hwgw
    push_cast; rw [one_mul]; exact_mod_cast this
  have hgr := guest_run X hG hn0 p hp1 hp2 Xs xi hxi hxl hvals (X.gBase g) 1 0 (fun _ => 0)
    (fun k hk => absurd hk (Nat.not_lt_zero k)) hPw (Win.mono hG.2.1.2.2.1 (Nat.zero_le _))
    hBG ((Z2.setv vNC 0).setv vPP 1) c4
    (by rw [k4.1 vP (by decide), hvP]) (by rw [k4.1 vN (by decide), hvN])
    (by rw [k4.1 vXL (by decide), hvXL])
    (fun i hi => by rw [k4.2 aXI (by decide), hXI i hi])
    (fun i hi => by rw [k4.2 aAS (by decide), hAS i hi])
    (fun i hi => by rw [k4.2 aBSO (by decide), hBSO i hi])
    (fun ia ib h1 h2 => by rw [k4.2 aMK (by decide), hMK ia ib h1 h2])
    (by rw [e4 WGV (by decide) (by decide), bF WGV (by decide), a2])
    ⟨by rw [e4 vPX (by decide) (by decide), b1], by rw [e4 vPS (by decide) (by decide), b2],
      by rw [e4 vPL (by decide) (by decide), b3], by rw [e4 vPY (by decide) (by decide), b4],
      by rw [e4 vPB (by decide) (by decide), b5], by rw [e4 vPU (by decide) (by decide), b6]⟩
    (by simp [ZS.setv_v]) (by simp +decide [ZS.setv_v]) (fun k hk => absurd hk (Nat.not_lt_zero k))
    (by show Z2.e (X.gBase g) = _; rw [be0]) (by show Z2.e (X.gBase g + 1) = _; rw [be1])
    (fun m hm1 hm2 => by
      show Z2.e m = 0
      rw [beo m (by omega) (by omega), aF.2.2]; exact hEZ m (by omega))
  refine RS3_RR.ZRC.seq hgr ?_
  rintro Zg cg ⟨rfl, g0, glw, gcell, gv, ga, ge⟩
  set wsd := wsOf X Xs p 1 0 (fun _ => 0) with hwsd
  have hl6 := H.len6
  have h1c := gcell 0 (by omega)
  rw [tauB_nat0] at h1c
  have h8c := gcell 2 (by omega)
  rw [tauB_nat (X.gBase g) 2 (by norm_num), show X.gBase g + 4 + 2 * 2 = X.gBase g + 8 by ring] at h8c
  have h10c := gcell 3 (by omega)
  rw [tauB_nat (X.gBase g) 3 (by norm_num), show X.gBase g + 4 + 2 * 3 = X.gBase g + 10 by ring] at h10c
  have h12c := gcell 4 (by omega)
  rw [tauB_nat (X.gBase g) 4 (by norm_num), show X.gBase g + 4 + 2 * 4 = X.gBase g + 12 by ring] at h12c
  have h14c := gcell 5 (by omega)
  rw [tauB_nat (X.gBase g) 5 (by norm_num), show X.gBase g + 4 + 2 * 5 = X.gBase g + 14 by ring] at h14c
  have gBD : Zg.v vBD = (X.gBase g : ℕ) := by
    rw [gv vBD (by decide), e4 vBD (by decide) (by decide), bF vBD (by decide), a4]
  have gPS : Zg.v vPS = ((X.gBase g : ℕ) : ℤ) + 1 := by
    rw [gv vPS (by decide), e4 vPS (by decide) (by decide), b2]
  refine RS3_RR.ZRC.mono (((ph4_run (E := X.E) (w := X.w) Zg (X.gBase g) _ _ _ _ _ gBD gPS
    (by push_cast; exact_mod_cast (by omega : X.gBase g + 14 < 2 ^ (X.w - 1)))
    h1c h8c h10c h12c h14c).toZRC cg)) (by simp) ?_
  rintro Z5 c5 ⟨⟨q1, q2, q3, q4, q5⟩, rfl⟩
  have hlt : ∀ a < wsd.length, wsd.getD a 0 < 2 ^ wg := fun a ha => by
    have h3 : wsd.getD a 0 < 2 ^ (wg - 1) := (H.ent a ha).2
    have h2 : (2 : ℤ) ^ (wg - 1) * 2 = 2 ^ wg := by exact_mod_cast hpg1
    have : (0 : ℤ) ≤ 2 ^ (wg - 1) := by positivity
    omega
  have r0 : (0 : ℤ) ≤ wsd.getD 0 0 := by rw [H.g0]; split_ifs <;> norm_num
  have r2 : (0 : ℤ) ≤ wsd.getD 2 0 := by rw [H.g2]; positivity
  have r3 : (0 : ℤ) ≤ wsd.getD 3 0 := by rw [H.g3]; positivity
  have r4 : (0 : ℤ) ≤ wsd.getD 4 0 := by rw [H.g4]; positivity
  have r5 : (0 : ℤ) ≤ wsd.getD 5 0 := by rw [H.g5]; positivity
  rw [ofInt_toNat_eq wg _ r2 (hlt 2 (by omega)), H.g2] at q1
  rw [ofInt_toNat_eq wg _ r0 (hlt 0 (by omega)), ofInt_toNat_eq wg _ r3 (hlt 3 (by omega)),
    ofInt_toNat_eq wg _ r4 (hlt 4 (by omega)), ofInt_toNat_eq wg _ r5 (hlt 5 (by omega)),
    H.g0, H.g3, H.g4, H.g5, ← numCoins_int] at q2
  have hV : ∀ y : Fin NV, y ∉ W4 → y ∉ W2 → y.val < 40 → y ≠ vPP → y ≠ vNC →
      Z5.v y = Z1.v y := fun y n4 n2 h40 n1 n2' => by
    rw [q3 y n4, gv y h40, e4 y n1 n2', bF y n2]
  refine ⟨rfl, q1, q2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hV vNN (by decide) (by decide) (by decide) (by decide) (by decide), a1]
  · rw [hV WGV (by decide) (by decide) (by decide) (by decide) (by decide), a2]
  · rw [hV vGX (by decide) (by decide) (by decide) (by decide) (by decide), a3]
  · rw [hV vBD (by decide) (by decide) (by decide) (by decide) (by decide), a4]
  · exact K25.trans (K25.trans k4 (⟨fun y hy => gv y (by omega), fun t ht => ga t ht⟩ : K25 _ Zg))
      (K25_of_va q3 q4 W4_ge)
  · intro m hm
    rw [q5, ge m (by rcases hm with h | h; exacts [Or.inl h, Or.inr (show X.gBase g + 2 ^ G ≤ m by omega)])]
    show Z2.e m = Z0.e m
    have hG2 : 2 ≤ 2 ^ G := by
      have : 1 ≤ 2 ^ wg := Nat.one_le_two_pow
      omega
    rw [beo m (by omega) (by omega), aF.2.2]

end RS3_PR9


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RS3_RR.N.A RecoveryStorage3SUM.PR

theorem wslen (X : PCtx) (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (p : ℕ) (hp1 : X.Rp ≤ p)
    (hp2 : p < 2 * X.Rp) (Xs : Finset ℤ) (Pc NC : ℕ) (v : ℕ → ℕ) :
    (wsOf X Xs p Pc NC v).length * wgOf X p < 2 ^ wgOf X p := by
  have W := wf_of X hG hn0 p hp1 hp2
  have h1 := W.hp1
  have h2 := W.hTp
  obtain ⟨mP, -, -, hst⟩ := X.Gd.spec (2 * p) X.T (X.fnF Xs p) (by omega) W.hT1 (by omega)
    (selfmap _ _ _ p (by omega)) (N.arrCoins Pc NC v)
  have h0 : (mP 0).toNat = (wsOf X Xs p Pc NC v).length * wgOf X p := hst.1
  have := (mP 0).isLt
  exact h0 ▸ this

theorem ws_eq (X : PCtx) (Xs : Finset ℤ) (p c : ℕ) :
    wsOf X Xs p (X.fnPar Xs p).P (numCoins (X.fnPar Xs p))
      (fun k => draw (X.ω (c + k)) (X.fnPar Xs p).P) = X.fnWS Xs p c := by
  have hP : 0 < (X.fnPar Xs p).P := by
    have : 2 ≤ (X.fnPar Xs p).P := primeAbove_pos (2 * p)
    omega
  have hv : ∀ k < numCoins (X.fnPar Xs p), draw (X.ω (c + k)) (X.fnPar Xs p).P <
      (X.fnPar Xs p).P := fun k _ => draw_lt _ hP
  unfold wsOf PCtx.fnWS
  congr 1
  funext i
  by_cases hi : i < numCoins (X.fnPar Xs p)
  · rw [N.draw_arrCoins_self hv hi, if_pos hi]
  · rw [N.draw_arrCoins hv, if_neg hi, if_neg hi]

noncomputable def postC (P : List OInstr) : HS :=
  .seq coinL (.seq (.add vBD vBD vGX) (.seq ph2 (.seq (interpA BLK P) copyC)))

theorem coinW_ge : ∀ y ∈ ([40, 41, 42, 43] : List (Fin NV)), 25 ≤ y.val := by decide

theorem lt25_nm : ∀ y : Fin NV, y.val < 25 → y ∉ W2 ∧ y ≠ vBD ∧
    y ∉ ([40, 41, 42, 43] : List (Fin NV)) := by decide

theorem lt25_Wc : ∀ y : Fin NV, y.val < 25 → y ≠ vWP → y ≠ vG → y ∉ Wc := by decide

theorem post_run (X : PCtx) (hG : X.Good) (hn0 : X.cfg.n0 < X.n) (p : ℕ) (hp1 : X.Rp ≤ p)
    (hp2 : p < 2 * X.Rp) (Xs : Finset ℤ) (xi : List ℤ) (hxi : ∀ i ∈ xi, 0 ≤ i ∧ i < X.n)
    (hxl : xi.length ≤ X.n) (hvals : valsOf X.as xi = Xs.sort (· ≤ ·)) (g wp : ℕ)
    (Z0 Zp : ZS) (c : ℕ)
    (hvP : Z0.v vP = p) (hvN : Z0.v vN = X.n) (hvXL : Z0.v vXL = xi.length)
    (hvT : Z0.v vT = X.T) (hvG : Z0.v vG = g) (hvWP : Z0.v vWP = wp)
    (hXI : ∀ i < xi.length, Z0.a aXI i = xi.getD i 0)
    (hAS : ∀ i < X.n, Z0.a aAS i = X.as.getD i 0)
    (hBSO : ∀ i < X.n, Z0.a aBSO i = X.bso.getD i 0)
    (hMK : ∀ ia ib, ia < X.n → ib < X.n → Z0.a aMK (ia * X.n + ib) =
        if X.as.getD ia 0 + X.bso.getD ib 0 ∈ markedSet X.Rl.toFinset X.bs.toFinset then 1
        else 0)
    (hgb : (g + 2) * 2 ^ gx X.cfg X.Gd X.n ≤ 2 ^ (X.w - 3))
    (hEZ : ∀ m, X.gBase g ≤ m → Z0.e m = 0)
    (hwpb : wp + 1 + (X.fnWS Xs p c).length < 2 ^ (X.w - 2))
    (pPP : Zp.v vPP = (X.fnPar Xs p).P) (pNC : Zp.v vNC = numCoins (X.fnPar Xs p))
    (pNN : Zp.v vNN = 2 * p) (pWG : Zp.v WGV = wgOf X p)
    (pGX : Zp.v vGX = 2 ^ gx X.cfg X.Gd X.n) (pBD : Zp.v vBD = X.gBase g) (pK : K25 Z0 Zp)
    (pE : ∀ m, (m < X.gBase g ∨ X.gBase (g + 1) ≤ m) → Zp.e m = Z0.e m) :
    RS3_RR.ZRC X.E X.w (postC X.Gd.P) Zp c
      (40 * numCoins (X.fnPar Xs p) + 12 + (1 + (zcost ph2 + (gCost X p Xs +
        (20 * (X.fnWS Xs p c).length + 8 * wgOf X p + 200)))))
      (fun Z c' => c' = c + numCoins (X.fnPar Xs p) ∧
        (∀ i, i ≤ (X.fnWS Xs p c).length → Z.e (wp + i) =
          (((X.fnWS Xs p c).length : ℤ) :: X.fnWS Xs p c).getD i 0) ∧
        (∀ m, m < wp → Z.e m = Z0.e m) ∧ (∀ m, X.gBase (g + 2) ≤ m → Z.e m = Z0.e m) ∧
        Z.v vWP = wp + 1 + (X.fnWS Xs p c).length ∧ Z.v vG = g + 2 ∧
        (∀ y : Fin NV, y.val < 25 → y ≠ vWP → y ≠ vG → Z.v y = Z0.v y) ∧
        (∀ t : Fin NA, t.val < 12 → Z.a t = Z0.a t)) := by
  rw [← ws_eq X Xs p c] at hwpb ⊢
  have W := wf_of X hG hn0 p hp1 hp2
  have hw16 := W.hw16
  have hwg1 := W.hwg1
  have hgxw := W.hgxw
  have hwga := W.hwga
  have hwagx := W.hwagx
  have hbg := X.Gd.hbg
  have hD : 1 ≤ X.S.cfg.D := hG.2.2.2.2
  have hwg11 : 11 ≤ wgOf X p := by
    have : X.Gd.bg ≤ wgOf X p := by
      show X.Gd.bg ≤ X.Gd.bg * (Nat.log 2 (2 * p + 2) + 1)
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨hB1, hB2⟩ := bd_bound X g (by omega) hgb
  have hgs1 := gBase_succ X g
  have hgs2 : X.gBase (g + 2) = X.gBase (g + 1) + 2 ^ gx X.cfg X.Gd X.n := gBase_succ X (g + 1)
  have Hr := hdr_of X hG hn0 p hp1 hp2 Xs (X.fnPar Xs p).P (numCoins (X.fnPar Xs p))
    (fun k => draw (X.ω (c + k)) (X.fnPar Xs p).P)
  have hlr := wslen X hG hn0 p hp1 hp2 Xs (X.fnPar Xs p).P (numCoins (X.fnPar Xs p))
    (fun k => draw (X.ω (c + k)) (X.fnPar Xs p).P)
  have hP2 : 2 ≤ (X.fnPar Xs p).P := primeAbove_pos (2 * p)
  have hl6 := Hr.len6
  have hnc := Hr.nc
  set G := gx X.cfg X.Gd X.n with hGdef
  set wg := wgOf X p with hwgdef
  set P := (X.fnPar Xs p).P with hPdef
  set nc := numCoins (X.fnPar Xs p) with hncdef
  set wsr := wsOf X Xs p P nc (fun k => draw (X.ω (c + k)) P) with hwsr
  have hPlt : P < 2 ^ (wg - 1) := by
    have h := (Hr.ent 2 (by omega)).2
    rw [Hr.g2] at h
    exact_mod_cast h
  have hpg1 : 2 ^ (wg - 1) * 2 = 2 ^ wg := by rw [← pow_succ]; congr 1; omega
  have hlen : wsr.length < 2 ^ wg := by
    have : wsr.length ≤ wsr.length * wg := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hpw : 2 ^ wg * 4 ≤ 2 ^ G := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h11 : 2 ^ 11 ≤ 2 ^ wg := Nat.pow_le_pow_right (by norm_num) hwg11
  have h64 : 2 ^ wg * 64 ≤ 2 ^ (X.w - 1) := by
    rw [show 64 = 2 ^ 6 by rfl, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hWin : Win X.w nc := by unfold Win; omega
  have hPw' : (P : ℤ) * 2 ^ wg ≤ 2 ^ (X.w - 2) := by
    have h1 : P * 2 ^ wg ≤ 2 ^ (wg - 1) * 2 ^ wg := Nat.mul_le_mul_right _ hPlt.le
    have h2 : 2 ^ (wg - 1) * 2 ^ wg ≤ 2 ^ (X.w - 2) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1.trans h2
  have hPw1 : (P : ℤ) < 2 ^ (X.w - 1) := by
    have : 2 ^ (wg - 1) ≤ 2 ^ (X.w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (by omega : P < 2 ^ (X.w - 1))
  have hBd' : X.gBase (g + 1) + 2 ^ G ≤ 2 ^ (X.w - 1) := by omega
  have hBw1 : X.gBase (g + 1) + 1 < 2 ^ (X.w - 1) := by omega
  have hcp1 : X.gBase (g + 1) + 2 * wsr.length + 10 < 2 ^ (X.w - 1) := by omega
  have hwpB : wp + 1 + wsr.length ≤ X.gBase (g + 1) := by omega
  have hG2 : 2 ≤ 2 ^ G := by omega
  refine RS3_RR.ZRC.seq (coinL_run (E := X.E) (w := X.w) (by omega) Zp c P nc (by omega) hPw1
    hWin pPP pNC) ?_
  rintro Zc cc ⟨rfl, c1, c2, c3, c4⟩
  refine RS3_RR.ZRC.seq ((zsl_runs (E := X.E) (w := X.w) (.add vBD vBD vGX) Zc trivial
    (P := fun Z' => Z' = Zc.setv vBD (Zc.v vBD + Zc.v vGX)) rfl).toZRC _) ?_
  rintro Zd cd ⟨rfl, rfl⟩
  have dBD : (Zc.setv vBD (Zc.v vBD + Zc.v vGX)).v vBD = ((X.gBase (g + 1) : ℕ) : ℤ) := by
    rw [ZS.setv_v, if_pos rfl, c2 vBD (by decide), c2 vGX (by decide), pBD, pGX, hgs1]
    push_cast; ring
  have dv : ∀ y, y ≠ vBD → (Zc.setv vBD (Zc.v vBD + Zc.v vGX)).v y = Zc.v y := by
    intro y hy; rw [ZS.setv_v, if_neg hy]
  have dT : (Zc.setv vBD (Zc.v vBD + Zc.v vGX)).v vT = X.T := by
    rw [dv vT (by decide), c2 vT (by decide), pK.1 vT (by decide), hvT]
  have dNN : (Zc.setv vBD (Zc.v vBD + Zc.v vGX)).v vNN = 2 * p := by
    rw [dv vNN (by decide), c2 vNN (by decide), pNN]
  refine RS3_RR.ZRC.seq ((ph2_run (E := X.E) (w := X.w) _ (X.gBase (g + 1)) (2 * p) X.T dBD
    (by push_cast; exact_mod_cast hBw1) dNN dT).toZRC _) ?_
  rintro Z2 c2' ⟨⟨⟨b1, b2, b3, b4, b5, b6⟩, be0, be1, beo, bF, bA⟩, rfl⟩
  have vch : ∀ y : Fin NV, y ∉ W2 → y ≠ vBD → y ∉ ([40, 41, 42, 43] : List (Fin NV)) →
      Z2.v y = Zp.v y := fun y h1 h2 h3 => by rw [bF y h1, dv y h2, c2 y h3]
  have ach : ∀ t, t ≠ aCV → Z2.a t = Zp.a t := fun t ht => by
    rw [bA]; exact c3 t ht
  have hgr := guest_run X hG hn0 p hp1 hp2 Xs xi hxi hxl hvals (X.gBase (g + 1)) P nc
    (fun k => draw (X.ω (c + k)) P) (fun k _ => draw_lt _ (by omega)) hPw' hWin hBd' Z2 (c + nc)
    (by rw [vch vP (by decide) (by decide) (by decide), pK.1 vP (by decide), hvP])
    (by rw [vch vN (by decide) (by decide) (by decide), pK.1 vN (by decide), hvN])
    (by rw [vch vXL (by decide) (by decide) (by decide), pK.1 vXL (by decide), hvXL])
    (fun i hi => by rw [ach aXI (by decide), pK.2 aXI (by decide), hXI i hi])
    (fun i hi => by rw [ach aAS (by decide), pK.2 aAS (by decide), hAS i hi])
    (fun i hi => by rw [ach aBSO (by decide), pK.2 aBSO (by decide), hBSO i hi])
    (fun ia ib h1 h2 => by rw [ach aMK (by decide), pK.2 aMK (by decide), hMK ia ib h1 h2])
    (by rw [vch WGV (by decide) (by decide) (by decide), pWG])
    ⟨b1, b2, b3, b4, b5, b6⟩
    (by rw [vch vPP (by decide) (by decide) (by decide), pPP])
    (by rw [vch vNC (by decide) (by decide) (by decide), pNC])
    (fun k hk => by rw [bA]; exact c1 k hk) be0 be1
    (fun m hm1 hm2 => by
      rw [beo m (by omega) (by omega)]
      show Zc.e m = 0
      rw [c4, pE m (Or.inr (by omega)), hEZ m (by omega)])
  refine RS3_RR.ZRC.seq hgr ?_
  rintro Zg cg ⟨rfl, g0, glw, gcell, gv, ga, ge⟩
  have hcp := copy_run (E := X.E) (w := X.w) Zg (X.gBase (g + 1)) wg wp g wsr (by omega) hwg1
    (by omega) Hr.ent hcp1 hwpB glw
    (by rw [gv vBD (by decide), bF vBD (by decide), dBD])
    (by rw [gv WGV (by decide), vch WGV (by decide) (by decide) (by decide), pWG])
    (by rw [gv vWP (by decide), vch vWP (by decide) (by decide) (by decide),
      pK.1 vWP (by decide), hvWP])
    (by rw [gv vPS (by decide), b2])
    (by rw [gv vG (by decide), vch vG (by decide) (by decide) (by decide),
      pK.1 vG (by decide), hvG])
    (by rw [g0]; push_cast; ring)
    (by have := gcell 0 (show 0 < wsr.length by omega); rwa [tauB_nat0] at this)
    (fun a ha1 ha2 => by have := gcell a ha2; rwa [tauB_nat _ a ha1] at this)
  refine RS3_RR.ZRC.mono (hcp.toZRC (c + nc)) le_rfl ?_
  rintro Zf cf ⟨⟨z1, z2, z3, z4, z5, z6⟩, rfl⟩
  have eback : ∀ m, m ≠ X.gBase (g + 1) → m ≠ X.gBase (g + 1) + 1 →
      (m < X.gBase (g + 1) ∨ X.gBase (g + 1) + 2 ^ G ≤ m) →
      (m < X.gBase g ∨ X.gBase (g + 1) ≤ m) → Zg.e m = Z0.e m := by
    intro m h1 h2 h3 h4
    rw [ge m h3, beo m h1 h2]
    show Zc.e m = Z0.e m
    rw [c4, pE m h4]
  refine ⟨rfl, z1, fun m hm => ?_, fun m hm => ?_, z3, z4, fun y hy h1 h2 => ?_,
    fun t ht => ?_⟩
  · rw [z2 m (Or.inl hm)]
    exact eback m (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))
  · rw [z2 m (Or.inr (by omega))]
    exact eback m (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
  · obtain ⟨n1, n2, n3⟩ := lt25_nm y hy
    rw [z5 y (lt25_Wc y hy h1 h2), gv y (by omega), vch y n1 n2 n3, pK.1 y hy]
  · rw [z6, ga t (by omega), ach t (fun h => by subst h; exact absurd ht (by decide)),
      pK.2 t (by omega)]

end RS3_PR9


set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
  RS3_RR.N.A RecoveryStorage3SUM.PR

theorem log_le_n (n : ℕ) (hn : 1 ≤ n) : Nat.log 2 (n + 2) ≤ n := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : n + 2 < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  omega

theorem cost_arith (C1 w b n zc2 c0 c1 zc4 Q L Pl wg gT K3 nc len sh : ℕ)
    (hw : w ≤ b * (n + 1)) (h2 : zc2 ≤ 40) (h0 : c0 ≤ 10) (h1 : c1 ≤ 10) (h4 : zc4 ≤ 100)
    (hs1 : n + 1 ≤ sh) (hs2 : wg ≤ sh) (hs3 : 2 * gT ≤ sh) (hs4 : nc ≤ sh) (hs5 : len ≤ sh) :
    (C1 + 40 * w) + (zc2 + (c0 + (c1 + ((Q * (10 * ((wg + L + 2) + Pl) + 200) +
      (gT * K3 + 5)) + zc4)))) + (40 * nc + 12 + (1 + (zc2 + ((Q * (10 * ((wg + L + 2) + Pl) +
      200) + (gT * K3 + 5)) + (20 * len + 8 * wg + 200))))) ≤
    (C1 + 500 + 2 * (Q * (10 * (L + 2 + Pl) + 200)) + 40 * b + 20 * Q + 8 + K3 + 60) * sh := by
  have e1 : Q * (10 * ((wg + L + 2) + Pl) + 200) = 10 * (Q * wg) +
      Q * (10 * (L + 2 + Pl) + 200) := by ring
  have e2 : (C1 + 500 + 2 * (Q * (10 * (L + 2 + Pl) + 200)) + 40 * b + 20 * Q + 8 + K3 + 60) * sh
      = (C1 + 500 + 2 * (Q * (10 * (L + 2 + Pl) + 200))) * sh + 40 * (b * sh) + 20 * (Q * sh) +
        68 * sh + K3 * sh := by ring
  have e3 : K3 * (2 * gT) = 2 * (gT * K3) := by ring
  rw [e1, e2]
  have a1 : b * (n + 1) ≤ b * sh := Nat.mul_le_mul_left b hs1
  have a2 : Q * wg ≤ Q * sh := Nat.mul_le_mul_left Q hs2
  have a3 : K3 * (2 * gT) ≤ K3 * sh := Nat.mul_le_mul_left K3 hs3
  have hsh : 1 ≤ sh := by omega
  have a4 : (C1 + 500 + 2 * (Q * (10 * (L + 2 + Pl) + 200))) * 1 ≤
      (C1 + 500 + 2 * (Q * (10 * (L + 2 + Pl) + 200))) * sh := Nat.mul_le_mul_left _ hsh
  rw [e3] at a3
  rw [Nat.mul_one] at a4
  linarith

theorem bso_len (X : PCtx) (hG : X.Good) : X.bso.length = X.n := by
  show (X.bs.toFinset.sort (· ≤ ·)).length = X.n
  rw [Finset.length_sort, List.toFinset_card_of_nodup hG.1.bs_nodup, hG.1.bs_length]

theorem xi_len (X : PCtx) (Xs : Finset ℤ) (xi : List ℤ) (hXs : Xs ⊆ X.as.toFinset)
    (hvals : valsOf X.as xi = Xs.sort (· ≤ ·)) : xi.length ≤ X.n := by
  have h1 : xi.length = Xs.card := by
    have := congrArg List.length hvals
    simpa [valsOf] using this
  have h2 : Xs.card ≤ X.as.toFinset.card := Finset.card_le_card hXs
  have h3 : X.as.toFinset.card ≤ X.as.length := List.toFinset_card_le _
  show xi.length ≤ X.as.length
  omega

theorem blk_free (P : List OInstr) : (interpA BLK P).EvalFree :=
  interpA_evalFree BLK P (by simp [BLK, rdT, trB, trPW, HS.EvalFree])
    (by simp [BLK, wrT, trB, trPW, HS.EvalFree]) evC_free.1 (N.cnArr_free _ _ _).2

noncomputable def κS (S : PSt) : ℕ :=
  C1 S.Gd.bg (c0Of S.Gd.P) + 500 + 2 * ((S.Gd.P.length + 1) *
    (10 * (Nat.log 2 (opBound S.Gd.P) + 2 + S.Gd.P.length) + 200)) + 40 * S.b +
    20 * (S.Gd.P.length + 1) + 8 + (3 * 42 + κe + 61 + 245) + 60

end RS3_PR9

namespace RS3_PR9

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

theorem fn_one_main (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (p : ℕ) (Xs : Finset ℤ) (xi : List ℤ) (g wp : ℕ) (A : St X.w) (c : ℕ),
    X.Rp ≤ p → p < 2 * X.Rp → Xs ⊆ X.as.toFinset →
    (∀ i ∈ xi, 0 ≤ i ∧ i < X.n) → valsOf X.as xi = Xs.sort (· ≤ ·) →
    X.S_mk A → VI A vP p → VI A vG g → VI A vWP wp → VI A vXL xi.length → ALo A aXI 0 xi →
    (g + 2) * 2 ^ gx X.cfg X.Gd X.n ≤ 2 ^ (X.w - 3) → EZ A (X.gBase g) →
    wp + 1 + (X.fnWS Xs p c).length < 2 ^ (X.w - 2) →
    Runs X.E ph A c (κ * X.fnOneShape Xs p) (fun A' c' =>
      c' = c + numCoins (X.fnPar Xs p) ∧
      EL A' wp (((X.fnWS Xs p c).length : ℤ) :: X.fnWS Xs p c) ∧
      VI A' vWP (wp + 1 + (X.fnWS Xs p c).length : ℕ) ∧ VI A' vG (g + 2 : ℕ) ∧
      EZ A' (X.gBase (g + 2)) ∧ (∀ m, m < wp → A'.e m = A.e m) ∧ KeepFN A A') := by
  refine ⟨.seq (preC S.Gd.bg (c0Of S.Gd.P) S.Gd.P) (postC S.Gd.P), ?_, κS S, ?_⟩
  · exact ⟨⟨ph1_free _ _, ph2_free, trivial, trivial, blk_free _, ph4_free⟩, coinL_free, trivial,
      ph2_free, blk_free _, copyC_free.1⟩
  intro X hXS hG hn0 p Xs xi g wp A c hp1 hp2 hXs hxi hvals hmk hvP hvG hvWP hvXL hXI hgb hEZ
    hwpb
  subst hXS
  obtain ⟨⟨⟨⟨hvN, hWH, hAS, -, -⟩, -, -, -, -, hRP, -, -, -, hvT, -⟩, -⟩, hBSO, -, hMK⟩ := hmk
  have hxl := xi_len X Xs xi hXs hvals
  have hbl := bso_len X hG
  have hpre := pre_run X hG hn0 p hp1 hp2 Xs xi hxi hxl hvals g (ZS.ofSt A) c hvP hvN hvXL hRP
    hWH hvT hvG (fun i hi => by show (A.a aXI i).toInt = _; have := hXI i hi; simpa using this)
    (fun i hi => by show (A.a aAS i).toInt = _; have := hAS i hi; simpa using this)
    (fun i hi => by
      show (A.a aBSO i).toInt = _; have := hBSO i (by rw [hbl]; exact hi); simpa using this)
    hMK hgb (fun m hm => by show (A.e m).toInt = 0; rw [hEZ m hm]; simp)
  have key := RS3_RR.ZRC.seq hpre (fun Zp cp hp => by
    obtain ⟨rfl, pPP, pNC, pNN, pWG, pGX, pBD, pK, pE⟩ := hp
    exact post_run X hG hn0 p hp1 hp2 Xs xi hxi hxl hvals g wp (ZS.ofSt A) Zp _ hvP hvN hvXL
      hvT hvG hvWP (fun i hi => by show (A.a aXI i).toInt = _; have := hXI i hi; simpa using this)
      (fun i hi => by show (A.a aAS i).toInt = _; have := hAS i hi; simpa using this)
      (fun i hi => by
      show (A.a aBSO i).toInt = _; have := hBSO i (by rw [hbl]; exact hi); simpa using this)
      hMK hgb (fun m hm => by show (A.e m).toInt = 0; rw [hEZ m hm]; simp) hwpb
      pPP pNC pNN pWG pGX pBD pK pE)
  unfold RS3_RR.ZRC at key
  rw [ZS.ofSt_emb] at key
  refine key.mono ?_ ?_
  · have hS := fn_stored (2 * p) X.T X.cfg.D (X.fnF Xs p) (fun t => if t < numCoins (X.fnPar Xs p)
      then draw (X.ω (c + t)) (X.fnPar Xs p).P else 0) (fun _ => 0)
    have hlen : (X.fnWS Xs p c).length =
        (storedList (2 * p) X.T X.cfg.D (X.fnF Xs p) (fun _ => 0)).length := hS.2.2.2.2.2.2.2.2
    have hw : X.w ≤ X.S.b * (X.n + 1) := by
      show X.S.b * (Nat.log 2 (X.n + 2) + 1) ≤ _
      exact Nat.mul_le_mul_left _ (by have := log_le_n X.n (by omega); omega)
    have hsh : X.fnOneShape Xs p = X.n + 1 + wgOf X p +
        2 * gTP X.Gd.C X.Gd.e (2 * p) X.T (X.fnF Xs p) + numCoins (X.fnPar Xs p) +
        (storedList (2 * p) X.T X.cfg.D (X.fnF Xs p) (fun _ => 0)).length := rfl
    have hc0 : cC 0 ≤ 10 := by rw [cC_0]; omega
    have hc1 : cC 1 ≤ 10 := by rw [cC_1]; omega
    exact cost_arith (C1 X.Gd.bg (c0Of X.Gd.P)) X.w X.S.b X.n (zcost ph2) (cC 0) (cC 1)
      (zcost ph4) (X.Gd.P.length + 1) (Nat.log 2 (opBound X.Gd.P)) X.Gd.P.length (wgOf X p)
      (gTP X.Gd.C X.Gd.e (2 * p) X.T (X.fnF Xs p)) (3 * 42 + κe + 61 + 245)
      (numCoins (X.fnPar Xs p)) (X.fnWS Xs p c).length (X.fnOneShape Xs p) hw zc_ph2 hc0 hc1
      zc_ph4 (by omega) (by omega) (by omega) (by omega) (by omega)
  · rintro A' c' ⟨Z', rfl, q1, q2, q3, q4, q5, q6, q7, q8⟩
    have hw16 := (wf_of X hG hn0 p hp1 hp2).hw16
    obtain ⟨hB1, hB2⟩ := bd_bound X g (by omega) hgb
    have hp21 : 2 ^ (X.w - 2) ≤ 2 ^ (X.w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hg2 : g + 2 ≤ 2 ^ (X.w - 3) := by
      have : 1 ≤ 2 ^ gx X.cfg X.Gd X.n := Nat.one_le_two_pow
      nlinarith
    have hp31 : 2 ^ (X.w - 3) < 2 ^ (X.w - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hgg : X.gBase g ≤ X.gBase (g + 2) := by
      unfold PCtx.gBase
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    refine ⟨q1, fun i hi => ?_, ?_, ?_, fun m hm => ?_, fun m hm => ?_, fun x hx h1 h2 => ?_,
      fun t ht => ?_⟩
    · show iv X.w (Z'.e (wp + i)) = _
      rw [q2 i (by simp at hi; omega)]
    · show (iv X.w (Z'.v vWP)).toInt = _
      rw [q5]
      exact_mod_cast toInt_iv_nat (by positivity) (by exact_mod_cast (by omega :
        wp + 1 + (X.fnWS Xs p c).length < 2 ^ (X.w - 1)))
    · show (iv X.w (Z'.v vG)).toInt = _
      rw [q6]
      exact_mod_cast toInt_iv_nat (by positivity) (by exact_mod_cast (by omega :
        g + 2 < 2 ^ (X.w - 1)))
    · show iv X.w (Z'.e m) = 0
      rw [q4 m hm]
      show iv X.w ((A.e m).toInt) = 0
      rw [hEZ m (by omega)]; simp
    · show iv X.w (Z'.e m) = A.e m
      rw [q3 m hm]; exact iv_toInt _
    · show iv X.w (Z'.v x) = A.v x
      rw [q7 x hx h1 h2]; exact iv_toInt _
    · funext k
      show iv X.w (Z'.a t k) = A.a t k
      rw [q8 t ht]; exact iv_toInt _

end RS3_PR9


open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (p : ℕ) (Xs : Finset ℤ) (xi : List ℤ) (g wp : ℕ) (A : St X.w) (c : ℕ),
    X.Rp ≤ p → p < 2 * X.Rp → Xs ⊆ X.as.toFinset →
    (∀ i ∈ xi, 0 ≤ i ∧ i < X.n) → valsOf X.as xi = Xs.sort (· ≤ ·) →
    X.S_mk A → VI A vP p → VI A vG g → VI A vWP wp → VI A vXL xi.length → ALo A aXI 0 xi →
    (g + 2) * 2 ^ gx X.cfg X.Gd X.n ≤ 2 ^ (X.w - 3) → EZ A (X.gBase g) →
    wp + 1 + (X.fnWS Xs p c).length < 2 ^ (X.w - 2) →
    Runs X.E ph A c (κ * X.fnOneShape Xs p) (fun A' c' =>
      c' = c + numCoins (X.fnPar Xs p) ∧
      EL A' wp (((X.fnWS Xs p c).length : ℤ) :: X.fnWS Xs p c) ∧
      VI A' vWP (wp + 1 + (X.fnWS Xs p c).length : ℕ) ∧ VI A' vG (g + 2 : ℕ) ∧
      EZ A' (X.gBase (g + 2)) ∧ (∀ m, m < wp → A'.e m = A.e m) ∧ KeepFN A A') :=
  RS3_PR9.fn_one_main S
