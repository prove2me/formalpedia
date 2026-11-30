-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.ph_brute
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:01:14.724856+00:00
-- url     : https://prove2.me/submissions/0c186c11-b36b-4690-87c8-8f6d229a035a

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RS3_QR1B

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

theorem Pz (hS : X.S.OK) : (((X.S.q + 1) * (X.n + 2) * 1024 : ℕ) : ℤ) ≤ 2 ^ (X.w - 1) := by
  exact_mod_cast qn_bd X hS

theorem Mx_bd (hS : X.S.OK) : 8 * (X.S.H * (X.n + 2) ^ X.S.kp) ≤ 2 ^ (X.w - 1) := by
  have h1 := n_lt_lgn X
  have h2 : X.S.H < 2 ^ (Nat.log 2 X.S.H + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hw := w_big X hS; have hl := lgn_pos X
  have e1 : Nat.log 2 X.S.H ≤ Nat.log 2 X.S.H * X.lgn := Nat.le_mul_of_pos_right _ hl
  have e : 3 + (Nat.log 2 X.S.H + 1) + X.lgn * X.S.kp ≤ X.w - 1 := by
    have : 16 * (X.S.kp + Nat.log 2 X.S.H + Nat.log 2 (X.S.q + 1) + 8) * X.lgn =
      16 * (X.S.kp * X.lgn) + 16 * (Nat.log 2 X.S.H * X.lgn) +
        16 * (Nat.log 2 (X.S.q + 1) * X.lgn) + 128 * X.lgn := by ring
    have : X.lgn * X.S.kp = X.S.kp * X.lgn := by ring
    omega
  have h3 : (X.n + 2) ^ X.S.kp ≤ 2 ^ (X.lgn * X.S.kp) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h1.le _
  calc 8 * (X.S.H * (X.n + 2) ^ X.S.kp) ≤ 2 ^ 3 * (2 ^ (Nat.log 2 X.S.H + 1) * 2 ^ (X.lgn * X.S.kp)) := by
        gcongr; norm_num
    _ = 2 ^ (3 + (Nat.log 2 X.S.H + 1) + X.lgn * X.S.kp) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (X.w - 1) := Nat.pow_le_pow_right (by norm_num) e

theorem sq_bd (hS : X.S.OK) : 4 * ((X.n + 2) * (X.n + 2)) ≤ 2 ^ (X.w - 1) := by
  have h1 := n_lt_lgn X
  have hw := w_big X hS; have hl := lgn_pos X
  have e : 2 + (X.lgn + X.lgn) ≤ X.w - 1 := by
    have : 16 * (X.S.kp + Nat.log 2 X.S.H + Nat.log 2 (X.S.q + 1) + 8) * X.lgn =
      16 * (X.S.kp * X.lgn) + 16 * (Nat.log 2 X.S.H * X.lgn) +
        16 * (Nat.log 2 (X.S.q + 1) * X.lgn) + 128 * X.lgn := by ring
    omega
  calc 4 * ((X.n + 2) * (X.n + 2)) ≤ 2 ^ 2 * (2 ^ X.lgn * 2 ^ X.lgn) := by gcongr <;> omega
    _ = 2 ^ (2 + (X.lgn + X.lgn)) := by rw [← pow_add, ← pow_add]
    _ ≤ 2 ^ (X.w - 1) := Nat.pow_le_pow_right (by norm_num) e

/-- Values bounded by `4 Mx` round-trip. -/
theorem mx_toInt (hS : X.S.OK) (x : ℤ) (h : |x| ≤ 3 * ((X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp)) :
    (iv X.w x).toInt = x := by
  have hm := Mx_bd X hS
  have hm' : (8 : ℤ) * ((X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp) ≤ 2 ^ (X.w - 1) := by
    exact_mod_cast hm
  have h0 : (0 : ℤ) ≤ (X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp := by positivity
  have hp : (0 : ℤ) < 2 ^ (X.w - 1) := by positivity
  exact toInt_iv' (by have := w_ge X hS; omega) (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])

theorem pb_as' (a : ℤ) (ha : a ∈ X.as') : |a| ≤ (X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp :=
  X.hleg.as_bounded a (X.hq.as'_subset a ha)
theorem pb_bs' (b : ℤ) (hb : b ∈ X.bs') : |b| ≤ (X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp :=
  X.hleg.bs_bounded b (X.hq.bs'_subset b hb)
theorem pb_cs (c : ℤ) (hc : c ∈ X.cs) : |c| ≤ (X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp :=
  X.hq.cs_bounded c hc

theorem getD_mem {l : List ℤ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem Z0_A (hS : X.S.OK) (i : ℕ) (hi : i < X.as'.length) :
    X.Z0.e (X.W + 4 + i) = X.as'.getD i 0 := by
  have := Z0_query X hS (3 + i)
  rw [show X.W + 1 + (3 + i) = X.W + 4 + i by omega] at this
  rw [this]
  simp only [QCtx.qi, queryInput, show 3 + i = i + 1 + 1 + 1 by omega, List.getD_cons_succ]
  rw [List.append_assoc, List.getD_append _ _ _ _ hi]
  have hm := pb_as' X _ (getD_mem hi)
  exact mx_toInt X hS _ (by have : (0:ℤ) ≤ (X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp := by positivity
                            linarith)

theorem Z0_B (hS : X.S.OK) (i : ℕ) (hi : i < X.bs'.length) :
    X.Z0.e (X.W + 4 + X.as'.length + i) = X.bs'.getD i 0 := by
  have := Z0_query X hS (3 + (X.as'.length + i))
  rw [show X.W + 1 + (3 + (X.as'.length + i)) = X.W + 4 + X.as'.length + i by omega] at this
  rw [this]
  simp only [QCtx.qi, queryInput, show 3 + (X.as'.length + i) = X.as'.length + i + 1 + 1 + 1 by omega,
    List.getD_cons_succ]
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
    show X.as'.length + i - X.as'.length = i by omega, List.getD_append _ _ _ _ hi]
  have hm := pb_bs' X _ (getD_mem hi)
  exact mx_toInt X hS _ (by have : (0:ℤ) ≤ (X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp := by positivity
                            linarith)

theorem Z0_C (hS : X.S.OK) (i : ℕ) (hi : i < X.cs.length) :
    X.Z0.e (X.W + 4 + X.as'.length + X.bs'.length + i) = X.cs.getD i 0 := by
  have := Z0_query X hS (3 + (X.as'.length + X.bs'.length + i))
  rw [show X.W + 1 + (3 + (X.as'.length + X.bs'.length + i)) =
    X.W + 4 + X.as'.length + X.bs'.length + i by omega] at this
  rw [this]
  simp only [QCtx.qi, queryInput,
    show 3 + (X.as'.length + X.bs'.length + i) = X.as'.length + X.bs'.length + i + 1 + 1 + 1 by omega,
    List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append]; omega)]
  simp only [List.length_append, show X.as'.length + X.bs'.length + i - (X.as'.length + X.bs'.length) = i
    by omega]
  have hm := pb_cs X _ (getD_mem hi)
  exact mx_toInt X hS _ (by have : (0:ℤ) ≤ (X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp := by positivity
                            linarith)

theorem ws_brute (h : modeTag X.st = 0) : X.W = 2 + 2 * X.n := by
  have hn := X.hleg.as_length
  have hb := X.hleg.bs_length
  revert h
  unfold QCtx.W QCtx.ws
  rcases X.st with _ | _ | ⟨Rl, runs, dr⟩ <;>
    simp [RecoveryStorage3SUM.Variant.storedWords, modeTag, hn, hb]; omega

theorem ans_brute (h : modeTag X.st = 0) (c : ℤ) :
    X.ans c = true ↔ ∃ a ∈ X.as', ∃ b ∈ X.bs', a + b = c := by
  revert h
  unfold QCtx.ans
  rcases X.st with _ | _ | ⟨Rl, runs, dr⟩ <;>
    simp [RecoveryStorage3SUM.Variant.targetAns, modeTag]

theorem n0_brute (h : modeTag X.st = 0) : X.n ≤ X.cfg.n0 := by
  show X.n ≤ X.S.cfg.n0
  have hw := X.hwf
  have hn := X.hleg.as_length
  revert h hw
  rcases X.st with _ | _ | ⟨Rl, runs, dr⟩ <;>
    simp [RecoveryStorage3SUM.Variant.WFStored, modeTag]; omega

end base

theorem pair_iff (as' bs' : List ℤ) (c : ℤ) :
    (∃ u < as'.length * bs'.length, as'.getD (u / bs'.length) 0 + bs'.getD (u % bs'.length) 0 = c) ↔
      ∃ a ∈ as', ∃ b ∈ bs', a + b = c := by
  constructor
  · rintro ⟨u, hu, he⟩
    have hb : 0 < bs'.length := by
      rcases Nat.eq_zero_or_pos bs'.length with h | h
      · rw [h] at hu; simp at hu
      · exact h
    have h1 : u / bs'.length < as'.length := by
      rw [Nat.div_lt_iff_lt_mul hb]; exact hu
    exact ⟨_, getD_mem h1, _, getD_mem (Nat.mod_lt _ hb), he⟩
  · rintro ⟨a, ha, b, hb, he⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hpos : 0 < bs'.length := by omega
    refine ⟨i * bs'.length + j, ?_, ?_⟩
    · calc i * bs'.length + j < (i + 1) * bs'.length := by rw [Nat.succ_mul]; omega
        _ ≤ as'.length * bs'.length := Nat.mul_le_mul_right _ hi
    · have e1 : (i * bs'.length + j) / bs'.length = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj]; simp
      have e2 : (i * bs'.length + j) % bs'.length = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      rw [e1, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      simpa using he

def bPre : HS := seqs [.setc 35 3, .add 30 2 35, .add 31 30 3, .add 32 31 4, .mul 27 3 4]
def bInner : HS := seqs [.udiv 35 26 4, .add 35 35 30, .eget 36 35, .umod 35 26 4, .add 35 35 31,
  .eget 37 35, .add 38 36 37, .sub 38 38 33, .sub 36 36 36, .sub 36 36 38,
  .ite 38 .skip (.ite 36 .skip (.setc 34 1))]
def obPre : HS := seqs [.add 35 32 23, .eget 33 35, .setc 34 0]
def outer : HS := .seq obPre (.seq (forLoop 26 27 28 29 bInner) (.aset 3 23 34))
def bruteHS : HS := .seq bPre (forLoop 23 5 24 25 outer)

section main
variable (X : QCtx)

def BV (Z : ZS) : Prop := Z.e = X.Z0.e ∧ Z.v 3 = X.as'.length ∧ Z.v 4 = X.bs'.length ∧
  Z.v 30 = (X.W : ℤ) + 4 ∧ Z.v 31 = (X.W : ℤ) + 4 + X.as'.length ∧
  Z.v 32 = (X.W : ℤ) + 4 + X.as'.length + X.bs'.length ∧
  Z.v 27 = (X.as'.length : ℤ) * X.bs'.length

/-- `∃` a pair among the first `u` (row-major) with sum `c`. -/
def Fnd (u : ℕ) (c : ℤ) : Prop := ∃ u' < u,
  X.as'.getD (u' / X.bs'.length) 0 + X.bs'.getD (u' % X.bs'.length) 0 = c

theorem inner_gen {E : Env} {w : ℕ} (Y : ZS) (u nb pa pb : ℕ) (a b c : ℤ) (h26 : Y.v 26 = u)
    (h4 : Y.v 4 = nb) (h30 : Y.v 30 = pa) (h31 : Y.v 31 = pb) (h33 : Y.v 33 = c)
    (hea : Y.e (pa + u / nb) = a) (heb : Y.e (pb + u % nb) = b) (hu : (u : ℤ) < 2 ^ (w - 1))
    (hnb : (nb : ℤ) < 2 ^ (w - 1)) (hpa : ((pa + u / nb : ℕ) : ℤ) < 2 ^ (w - 1))
    (hpb : ((pb + u % nb : ℕ) : ℤ) < 2 ^ (w - 1)) (hd : (iv w (a + b - c)).toInt = a + b - c)
    (hd' : (iv w (0 - (a + b - c))).toInt = 0 - (a + b - c)) :
    ZRuns E w bInner Y (zcost bInner) (fun Y' => Y'.e = Y.e ∧ Y'.a = Y.a ∧
      (∀ y : Fin NV, y ≠ 34 → y ≠ 35 → y ≠ 36 → y ≠ 37 → y ≠ 38 → Y'.v y = Y.v y) ∧
      Y'.v 34 = if a + b = c then 1 else Y.v 34) := by
  have hdiv : (u : ℤ) / (nb : ℤ) = ((u / nb : ℕ) : ℤ) := (Int.natCast_div u _).symm
  have hmod : (u : ℤ) % (nb : ℤ) = ((u % nb : ℕ) : ℤ) := (Int.natCast_mod u _).symm
  have xa : (((u / nb : ℕ) : ℤ) + (pa : ℤ)).toNat = pa + u / nb := by
    generalize u / nb = q; omega
  have xb : (((u % nb : ℕ) : ℤ) + (pb : ℤ)).toNat = pb + u % nb := by
    generalize u % nb = q; omega
  have ha' : (((u / nb : ℕ) : ℤ) + (pa : ℤ)) = ((pa + u / nb : ℕ) : ℤ) := by push_cast; ring
  have hb' : (((u % nb : ℕ) : ℤ) + (pb : ℤ)) = ((pb + u % nb : ℕ) : ℤ) := by push_cast; ring
  refine zsl_runs bInner Y ?_ ?_
  · simp only [bInner, seqs, zok, zsl, ZS.setv_v, ZS.setv_e, Fin.reduceEq, if_true, if_false,
      Fin.isValue, h26, h4, h30, h31, h33, hdiv, hmod, ha', hb', Int.toNat_natCast, hea, heb,
      sub_self, zero_sub]
    and_intros
    all_goals first | exact True.intro | exact Int.natCast_nonneg _ | assumption | skip
    rw [zero_sub] at hd'
    split_ifs
    all_goals first | exact True.intro | exact ⟨hd', True.intro⟩
  · simp only [bInner, seqs, zsl, ZS.setv_v, ZS.setv_e, Fin.reduceEq, if_true, if_false,
      Fin.isValue, h26, h4, h30, h31, h33, hdiv, hmod, ha', hb', Int.toNat_natCast, hea, heb,
      sub_self, zero_sub]
    by_cases hz : a + b = c
    · rw [if_pos hz, if_neg (by omega), if_neg (by omega)]
      exact ⟨by simp, by simp, fun y y1 y2 y3 y4 y5 => by simp [y1, y2, y3, y4, y5], by simp⟩
    · rw [if_neg hz]
      split_ifs <;> exact ⟨by simp, by simp, fun y y1 y2 y3 y4 y5 => by simp [y1, y2, y3, y4, y5],
        by simp <;> omega⟩

theorem BV_setv (Z : ZS) (x : Fin NV) (u : ℤ) (h : BV X Z)
    (hx : x ≠ 3 ∧ x ≠ 4 ∧ x ≠ 30 ∧ x ≠ 31 ∧ x ≠ 32 ∧ x ≠ 27) : BV X (Z.setv x u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hx
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ZS.setv_v, *, Ne.symm x1, Ne.symm x2, Ne.symm x3,
    Ne.symm x4, Ne.symm x5, Ne.symm x6]

theorem BV_frame (Z Z' : ZS) (h : BV X Z) (he : Z'.e = Z.e)
    (hv : ∀ y : Fin NV, y ≠ 34 → y ≠ 35 → y ≠ 36 → y ≠ 37 → y ≠ 38 → Z'.v y = Z.v y) : BV X Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨he.trans h1, by rw [hv 3 (by decide) (by decide) (by decide) (by decide) (by decide), h2],
    by rw [hv 4 (by decide) (by decide) (by decide) (by decide) (by decide), h3],
    by rw [hv 30 (by decide) (by decide) (by decide) (by decide) (by decide), h4],
    by rw [hv 31 (by decide) (by decide) (by decide) (by decide) (by decide), h5],
    by rw [hv 32 (by decide) (by decide) (by decide) (by decide) (by decide), h6],
    by rw [hv 27 (by decide) (by decide) (by decide) (by decide) (by decide), h7]⟩

theorem Fnd_succ (u : ℕ) (c : ℤ) : Fnd X (u + 1) c ↔ Fnd X u c ∨
    X.as'.getD (u / X.bs'.length) 0 + X.bs'.getD (u % X.bs'.length) 0 = c := by
  unfold Fnd
  constructor
  · rintro ⟨u', hu', he⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu' with h | h
    · exact Or.inl ⟨u', h, he⟩
    · subst h; exact Or.inr he
  · rintro (⟨u', hu', he⟩ | he)
    · exact ⟨u', by omega, he⟩
    · exact ⟨u, by omega, he⟩

/-- Facts used by the loop bounds. -/
theorem lin_facts (hS : X.S.OK) :
    (X.n : ℤ) * X.n + 4 * X.n + 4 < 2 ^ (X.w - 1) ∧
    32 * ((X.S.q : ℤ) * X.n) + 1024 * X.n + 1024 < 2 ^ (X.w - 1) := by
  have hsq := sq_bd X hS
  have hP := qn_bd X hS
  have h1 : ((4 * ((X.n + 2) * (X.n + 2)) : ℕ) : ℤ) ≤ 2 ^ (X.w - 1) := by exact_mod_cast hsq
  have h2 : (((X.S.q + 1) * (X.n + 2) * 1024 : ℕ) : ℤ) ≤ 2 ^ (X.w - 1) := by exact_mod_cast hP
  push_cast at h1 h2
  have : (0 : ℤ) ≤ X.n := Int.natCast_nonneg _
  have : (0 : ℤ) ≤ X.S.q := Int.natCast_nonneg _
  constructor <;> nlinarith

theorem inner_loop (hS : X.S.OK) (hm : modeTag X.st = 0) (E : Env) (k : ℕ) (c : ℤ)
    (hc : |c| ≤ (X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp) (A : Fin NA → ℕ → ℤ) (Y : ZS)
    (hB : BV X Y) (ha : Y.a = A) (h23 : Y.v 23 = k) (h5 : Y.v 5 = X.cs.length) (h25 : Y.v 25 = 1)
    (h33 : Y.v 33 = c) (h34 : Y.v 34 = 0) :
    ZRuns E X.w (forLoop 26 27 28 29 bInner) Y
      (X.as'.length * X.bs'.length * (zcost bInner + 7) + 12)
      (fun Y' => BV X Y' ∧ Y'.a = A ∧ Y'.v 23 = k ∧ Y'.v 5 = X.cs.length ∧ Y'.v 25 = 1 ∧
        Y'.v 34 = if X.ans c then 1 else 0) := by
  have hWb := ws_brute X hm
  have hA := as'_le X
  have hBl := bs'_le X
  obtain ⟨L1, L2⟩ := lin_facts X hS
  have hAz : (X.as'.length : ℤ) ≤ X.n := by exact_mod_cast hA
  have hBz : (X.bs'.length : ℤ) ≤ X.n := by exact_mod_cast hBl
  have hn0 : (0 : ℤ) ≤ X.n := Int.natCast_nonneg _
  have hq0 : (0 : ℤ) ≤ X.S.q := Int.natCast_nonneg _
  have hnn : ((X.as'.length * X.bs'.length : ℕ) : ℤ) ≤ (X.n : ℤ) * X.n := by
    push_cast; exact mul_le_mul hAz hBz (Int.natCast_nonneg _) hn0
  have hM := Mx_bd X hS
  have hM' : (8 : ℤ) * ((X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp) ≤ 2 ^ (X.w - 1) := by
    exact_mod_cast hM
  let Inv : ℕ → ZS → Prop := fun u Z => BV X Z ∧ Z.a = A ∧ Z.v 23 = k ∧ Z.v 5 = X.cs.length ∧
    Z.v 25 = 1 ∧ Z.v 33 = c ∧ Z.v 34 = if Fnd X u c then 1 else 0
  have H := zfor (E := E) (w := X.w) 26 27 28 29 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) bInner (X.as'.length * X.bs'.length) (zcost bInner) (by linarith) Inv
    (by
      rintro u Z x v hx ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have hx' : x ≠ 3 ∧ x ≠ 4 ∧ x ≠ 30 ∧ x ≠ 31 ∧ x ≠ 32 ∧ x ≠ 27 ∧ x ≠ 23 ∧ x ≠ 5 ∧ x ≠ 25 ∧
          x ≠ 33 ∧ x ≠ 34 := by
        rcases hx with rfl | rfl | rfl <;> decide
      refine ⟨BV_setv X Z x v h1 ⟨hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2.1, hx'.2.2.2.2.1,
        hx'.2.2.2.2.2.1⟩, h2, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [ZS.setv_v, Ne.symm hx'.2.2.2.2.2.2.1, Ne.symm hx'.2.2.2.2.2.2.2.1,
          Ne.symm hx'.2.2.2.2.2.2.2.2.1, Ne.symm hx'.2.2.2.2.2.2.2.2.2.1,
          Ne.symm hx'.2.2.2.2.2.2.2.2.2.2, *])
    (by
      rintro u hu Z ⟨h1, h2, h3, h4, h5, h6, h7⟩ h26 h29 h27
      have hpos : 0 < X.bs'.length := by
        rcases Nat.eq_zero_or_pos X.bs'.length with h | h
        · rw [h] at hu; simp at hu
        · exact h
      have hia : u / X.bs'.length < X.as'.length := by rw [Nat.div_lt_iff_lt_mul hpos]; exact hu
      have hib : u % X.bs'.length < X.bs'.length := Nat.mod_lt _ hpos
      obtain ⟨he, b3, b4, b30, b31, b32, b27⟩ := h1
      have ma := abs_le.mp (pb_as' X _ (getD_mem hia))
      have mb := abs_le.mp (pb_bs' X _ (getD_mem hib))
      have mc := abs_le.mp hc
      have hd : |X.as'.getD (u / X.bs'.length) 0 + X.bs'.getD (u % X.bs'.length) 0 - c| ≤
          3 * ((X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp) := by
        rw [abs_le]; constructor <;> linarith
      have hd' : |0 - (X.as'.getD (u / X.bs'.length) 0 + X.bs'.getD (u % X.bs'.length) 0 - c)| ≤
          3 * ((X.S.H : ℤ) * ((X.n : ℤ) + 2) ^ X.S.kp) := by
        rw [abs_le]; constructor <;> linarith
      have hdq : ((u / X.bs'.length : ℕ) : ℤ) < X.as'.length := by exact_mod_cast hia
      have hmq : ((u % X.bs'.length : ℕ) : ℤ) < X.bs'.length := by exact_mod_cast hib
      have huz : (u : ℤ) < X.as'.length * X.bs'.length := by exact_mod_cast hu
      have hWz : (X.W : ℤ) = 2 + 2 * X.n := by exact_mod_cast hWb
      have G := inner_gen (E := E) (w := X.w) Z u X.bs'.length (X.W + 4) (X.W + 4 + X.as'.length)
        (X.as'.getD (u / X.bs'.length) 0) (X.bs'.getD (u % X.bs'.length) 0) c h26 b4
        (by rw [b30]; push_cast; ring) (by rw [b31]; push_cast; ring) h6
        (by rw [he]; exact Z0_A X hS _ hia) (by rw [he]; exact Z0_B X hS _ hib)
        (by push_cast at hnn; linarith) (by linarith) (by push_cast; linarith)
        (by push_cast; linarith) (mx_toInt X hS _ hd) (mx_toInt X hS _ hd')
      refine G.mono le_rfl ?_
      rintro Z' ⟨he', ha', hv', h34'⟩
      have f := fun y (y1 : y ≠ (34 : Fin NV)) (y2 : y ≠ 35) (y3 : y ≠ 36) (y4 : y ≠ 37)
        (y5 : y ≠ 38) => hv' y y1 y2 y3 y4 y5
      refine ⟨⟨BV_frame X Z Z' ⟨he, b3, b4, b30, b31, b32, b27⟩ he' hv', ha'.trans h2,
        by rw [f 23 (by decide) (by decide) (by decide) (by decide) (by decide), h3],
        by rw [f 5 (by decide) (by decide) (by decide) (by decide) (by decide), h4],
        by rw [f 25 (by decide) (by decide) (by decide) (by decide) (by decide), h5],
        by rw [f 33 (by decide) (by decide) (by decide) (by decide) (by decide), h6], ?_⟩,
        f 26 (by decide) (by decide) (by decide) (by decide) (by decide),
        f 27 (by decide) (by decide) (by decide) (by decide) (by decide),
        f 29 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      rw [h34', h7]
      by_cases hz : X.as'.getD (u / X.bs'.length) 0 + X.bs'.getD (u % X.bs'.length) 0 = c
      · rw [if_pos hz, if_pos ((Fnd_succ X u c).2 (Or.inr hz))]
      · rw [if_neg hz]
        by_cases hf : Fnd X u c
        · rw [if_pos hf, if_pos ((Fnd_succ X u c).2 (Or.inl hf))]
        · rw [if_neg hf, if_neg (fun h => ((Fnd_succ X u c).1 h).elim hf hz)])
    Y ⟨hB, ha, h23, h5, h25, h33, by rw [h34]; simp [Fnd]⟩ hB.2.2.2.2.2.2
  refine H.mono le_rfl ?_
  rintro Y' ⟨⟨h1, h2, h3, h4, h5, -, h7⟩, -⟩
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [h7]
  have : Fnd X (X.as'.length * X.bs'.length) c ↔ X.ans c = true := by
    rw [ans_brute X hm]; exact pair_iff _ _ c
  by_cases hf : X.ans c = true
  · rw [if_pos (this.2 hf), if_pos hf]
  · rw [if_neg (fun h => hf (this.1 h)), if_neg hf]

def OInv (k : ℕ) (Z : ZS) : Prop :=
  BV X Z ∧ ∀ i < k, Z.a 3 i = if X.ans (X.cs.getD i 0) then 1 else 0

theorem outer_step (hS : X.S.OK) (hm : modeTag X.st = 0) (E : Env) (k : ℕ) (hk : k < X.cs.length)
    (Z : ZS) (hI : OInv X k Z) (h23 : Z.v 23 = k) (h25 : Z.v 25 = 1) (h5 : Z.v 5 = X.cs.length) :
    ZRuns E X.w outer Z (zcost obPre + ((X.as'.length * X.bs'.length * (zcost bInner + 7) + 12) + cA 3))
      (fun Z' => OInv X (k + 1) Z' ∧ Z'.v 23 = Z.v 23 ∧ Z'.v 5 = Z.v 5 ∧ Z'.v 25 = Z.v 25) := by
  obtain ⟨⟨he, b3, b4, b30, b31, b32, b27⟩, hA⟩ := hI
  have hWb := ws_brute X hm
  have hAl := as'_le X
  have hBl := bs'_le X
  obtain ⟨L1, L2⟩ := lin_facts X hS
  have hq := X.hq.cs_length
  have hkq : (k : ℤ) < X.S.q * X.n := by
    have : k < X.S.q * X.n := lt_of_lt_of_le hk hq
    exact_mod_cast this
  have hAz : (X.as'.length : ℤ) ≤ X.n := by exact_mod_cast hAl
  have hBz : (X.bs'.length : ℤ) ≤ X.n := by exact_mod_cast hBl
  have hWz : (X.W : ℤ) = 2 + 2 * X.n := by exact_mod_cast hWb
  have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  have hx : ((X.W : ℤ) + 4 + X.as'.length + X.bs'.length + k).toNat =
      X.W + 4 + X.as'.length + X.bs'.length + k := by omega
  have zc := Z0_C X hS k hk
  have hc := pb_cs X _ (getD_mem hk)
  unfold outer
  refine ZRuns.seq (zsl_runs obPre Z ?_ (P := fun Y => BV X Y ∧ Y.a = Z.a ∧ Y.v 23 = k ∧
    Y.v 5 = X.cs.length ∧ Y.v 25 = 1 ∧ Y.v 33 = X.cs.getD k 0 ∧ Y.v 34 = 0) ?_)
    (fun Y hY => ZRuns.seq (inner_loop X hS hm E k _ hc Z.a Y hY.1 hY.2.1 hY.2.2.1 hY.2.2.2.1
      hY.2.2.2.2.1 hY.2.2.2.2.2.1 hY.2.2.2.2.2.2) (fun Y2 h2 => ?_))
  · simp only [obPre, seqs, zok, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, Fin.isValue, b32,
      h23]
    refine ⟨True.intro, ⟨by linarith, by linarith⟩, True.intro, True.intro⟩
  · have hBV : BV X (zsl obPre Z) := by
      simp only [obPre, seqs, zsl]
      refine BV_setv X _ _ _ (BV_setv X _ _ _ (BV_setv X _ _ _ ⟨he, b3, b4, b30, b31, b32, b27⟩
        (by decide)) (by decide)) (by decide)
    refine ⟨hBV, by simp [obPre, seqs, zsl], by simp [obPre, seqs, zsl, h23],
      by simp [obPre, seqs, zsl, h5], by simp [obPre, seqs, zsl, h25], ?_,
      by simp [obPre, seqs, zsl]⟩
    simp only [obPre, seqs, zsl, ZS.setv_v, ZS.setv_e, Fin.reduceEq, if_true, if_false, Fin.isValue,
      b32, h23, hx, he, zc]
  · obtain ⟨hB2, ha2, h232, h52, h252, h342⟩ := h2
    have hW : Win X.w k := by
      unfold Win
      have : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ ((2 ^ (X.w - 1) : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    refine zsl_runs (.aset 3 23 34) Y2 ⟨by rw [h232]; exact hk0, by rw [h232]; linarith,
      by rw [h232, Int.toNat_natCast]; exact hW⟩ ?_
    simp only [zsl, h232, Int.toNat_natCast, h342]
    refine ⟨⟨hB2, fun i hi => ?_⟩, by simp [h232, h23], by simp [h52, h5], by simp [h252, h25]⟩
    rw [ZS.seta_a]
    by_cases hik : i = k
    · subst hik; simp
    · rw [if_neg (fun h => hik h.2), ha2]; exact hA i (by omega)

theorem cost_le (c na nb : ℕ) :
    zcost bPre + (c * (zcost obPre + ((na * nb * (zcost bInner + 7) + 12) + cA 3) + 7) + 12) ≤
      300 * (c * (na * nb + 1) + 1) := by
  have e1 : zcost bInner ≤ 30 := by simp [zcost, bInner, seqs, cC_1]
  have e2 : zcost obPre ≤ 10 := by simp [zcost, obPre, seqs, cC_0]
  have e3 : zcost bPre ≤ 30 := by
    have : cC 3 ≤ 12 := by decide
    simp [zcost, bPre, seqs]; omega
  have e4 := cA_le 3
  have h1 : na * nb * (zcost bInner + 7) ≤ na * nb * 37 := Nat.mul_le_mul_left _ (by omega)
  have h2 : c * (zcost obPre + ((na * nb * (zcost bInner + 7) + 12) + cA 3) + 7) ≤
      c * (na * nb * 37 + 59) := Nat.mul_le_mul_left _ (by omega)
  have r1 : c * (na * nb * 37 + 59) = 37 * (c * (na * nb)) + 59 * c := by ring
  have r2 : 300 * (c * (na * nb + 1) + 1) = 300 * (c * (na * nb)) + 300 * c + 300 := by ring
  omega

theorem brute_spec (hS : X.S.OK) (E : Env) (Z : ZS) (hH : Hdr X Z) (hm : modeTag X.st = 0) :
    ZRuns E X.w bruteHS Z (300 * shBrute X) (AnsRdy X) := by
  obtain ⟨he, ha, hW, hQB, hNA, hNB, hNC, -⟩ := hH
  have hN : (X.cs.length : ℤ) < 2 ^ (X.w - 1) := by
    obtain ⟨-, L2⟩ := lin_facts X hS
    have hq := X.hq.cs_length
    have : (X.cs.length : ℤ) ≤ X.S.q * X.n := by exact_mod_cast hq
    have : (0 : ℤ) ≤ X.n := Int.natCast_nonneg _
    linarith
  have hmin : min X.as'.length X.cfg.n0 * min X.bs'.length X.cfg.n0 =
      X.as'.length * X.bs'.length := by
    have := n0_brute X hm; have := as'_le X; have := bs'_le X
    rw [min_eq_left (by omega), min_eq_left (by omega)]
  unfold bruteHS
  refine (ZRuns.seq (zsl_runs bPre Z (by simp [bPre, seqs, zok]) (P := fun Y => OInv X 0 Y ∧ Y.v 5 = X.cs.length) ?_)
    (fun Y hY => zfor (E := E) (w := X.w) 23 5 24 25 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) outer X.cs.length _ hN (OInv X)
      (fun k Z x u hx h => ⟨BV_setv X Z x u h.1 (by rcases hx with rfl | rfl | rfl <;> decide),
        h.2⟩)
      (fun k hk Z hI h23 h25 h5 => outer_step X hS hm E k hk Z hI h23 h25 h5)
      Y hY.1 hY.2)).mono ?_ ?_
  · refine ⟨⟨⟨by simp [bPre, seqs, zsl, he], by simp [bPre, seqs, zsl, hNA],
      by simp [bPre, seqs, zsl, hNB], ?_, ?_, ?_, by simp [bPre, seqs, zsl, hNA, hNB]⟩,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩, by simp [bPre, seqs, zsl, hNC]⟩
    · simp [bPre, seqs, zsl, hQB]; ring
    · simp [bPre, seqs, zsl, hQB, hNA]; ring
    · simp [bPre, seqs, zsl, hQB, hNA, hNB]; ring
  · unfold shBrute; rw [hmin]; exact cost_le _ _ _
  · rintro Z' ⟨hI, h5⟩
    exact ⟨h5, fun i hi => hI.2 i hi⟩

end main

end RS3_QR1B

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR RS3_QR1B in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Z : ZS), Hdr X Z → modeTag X.st = 0 →
      ZRuns E X.w ph Z (k₀ * shBrute X) (AnsRdy X) := by
  refine ⟨bruteHS, by simp [bruteHS, bPre, outer, obPre, bInner, forLoop, seqs, HS.CoinFree],
    by simp [bruteHS, bPre, outer, obPre, bInner, forLoop, seqs, HS.EvalFree], 300, ?_⟩
  rintro X rfl E Z hH hm
  exact brute_spec X hS E Z hH hm
