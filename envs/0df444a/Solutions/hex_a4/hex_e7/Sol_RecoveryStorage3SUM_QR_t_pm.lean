-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t_pm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:00:45.913557+00:00
-- url     : https://prove2.me/submissions/abda0c5b-d10f-459b-a4c7-a86d322aed1a

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RS3_QT_pm

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR
open RecoveryStorage3SUM.Variant (lg iroot rootP)

theorem iroot_pow_le (x v : ℕ) (hv : 0 < v) : iroot x v ^ v ≤ x := by
  unfold iroot
  exact Nat.findGreatest_spec (P := fun r => r ^ v ≤ x) (Nat.zero_le x)
    (by simp [zero_pow hv.ne'])

theorem rootP_le (n u v k : ℕ) (hv : 0 < v) (hu : u ≤ k * v) : rootP n u v ≤ (n + 1) ^ k := by
  have h1 := iroot_pow_le (n ^ u) v hv
  have h2 : n ^ u ≤ ((n + 1) ^ k) ^ v := by
    rw [← pow_mul]
    calc n ^ u ≤ (n + 1) ^ u := Nat.pow_le_pow_left (Nat.le_succ n) u
      _ ≤ (n + 1) ^ (k * v) := Nat.pow_le_pow_right (Nat.succ_pos n) hu
  exact (Nat.pow_le_pow_iff_left hv.ne').mp (h1.trans h2)

theorem len_sub (l l' : List ℤ) (hn : l.Nodup) (hs : ∀ a ∈ l, a ∈ l') : l.length ≤ l'.length := by
  rw [← List.toFinset_card_of_nodup hn]
  exact (Finset.card_le_card (fun a ha => by simp at ha ⊢; exact hs a ha)).trans
    (List.toFinset_card_le l')

theorem w_eq (X : QCtx) : X.w = X.S.b * (Nat.log 2 (X.n + 2) + 1) := rfl

theorem M_bounds (cJ cK q H : ℕ) :
    let M := (cJ + 1) * (cK + 1) * (q + 1) * (H + 1)
    1 ≤ M ∧ cJ ≤ M ∧ cK ≤ M ∧ q ≤ M ∧ H ≤ M ∧ cJ * cK ≤ M ∧ cJ * cK * q ≤ M := by
  intro M
  have key : ∀ x y : ℕ, 1 ≤ y → x ≤ x * y := fun x y hy => Nat.le_mul_of_pos_right x hy
  have m3 : (cJ + 1) * (cK + 1) * (q + 1) ≤ M := key _ _ (by omega)
  have m2 : (cJ + 1) * (cK + 1) ≤ M := le_trans (key _ _ (by omega)) m3
  have m1 : cJ + 1 ≤ M := le_trans (key _ _ (by omega)) m2
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by have := Nat.le_mul_of_pos_left (cK + 1) (show 0 < cJ + 1 by omega); omega) m2
  · exact le_trans (by
      have := Nat.le_mul_of_pos_left (q + 1) (show 0 < (cJ + 1) * (cK + 1) by positivity)
      omega) m3
  · have := Nat.le_mul_of_pos_left (H + 1)
      (show 0 < (cJ + 1) * (cK + 1) * (q + 1) by positivity)
    show H ≤ (cJ + 1) * (cK + 1) * (q + 1) * (H + 1); omega
  · exact le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) m2
  · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
      (Nat.le_succ _)) m3

theorem arithY (A M kp J K L T Rp cs as bs Mx n cJ cK q H : ℕ) (hA1 : 1 ≤ A) (hM1 : 1 ≤ M)
    (hcJ : cJ ≤ M) (hcK : cK ≤ M) (hq : q ≤ M) (hH : H ≤ M) (hcJK : cJ * cK ≤ M)
    (hcJKq : cJ * cK * q ≤ M) (hJ : J ≤ cJ * A) (hK : K ≤ cK * A) (hL : L ≤ 6 * A ^ 3)
    (hT : T ≤ A) (hRp : Rp ≤ A ^ 5) (hcs : cs ≤ q * A) (has : as ≤ A) (hbs : bs ≤ A)
    (hMx : Mx ≤ H * A ^ kp) (hn : n ≤ A) :
    4 + as + bs + cs + (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) + 32 * (J * K * L + cs + J) +
      J + K + L + T + 2 * Rp + n + K * L + 200 ≤ 1024 * (M ^ 2 * A ^ (kp + 6)) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M ^ 2 * A ^ (kp + 6) := ⟨_, rfl⟩
  rw [← hY]
  have hAp : ∀ j, j ≤ kp + 6 → A ^ j ≤ A ^ (kp + 6) := fun j hj => Nat.pow_le_pow_right hA1 hj
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hMY : ∀ j, j ≤ kp + 6 → M * A ^ j ≤ Y := by
    intro j hj
    rw [hY]
    exact Nat.mul_le_mul hMM (hAp j hj)
  have hA6 : A ≤ A ^ 6 := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 6 := Nat.pow_le_pow_right hA1 (by norm_num)
  have h6 : 1 ≤ A ^ 6 := Nat.one_le_pow _ _ hA1
  have hMA6 : 1 ≤ M * A ^ 6 := Nat.mul_le_mul hM1 h6
  have hub : 5 + J * (2 + cs * K * L) ≤ 13 * (M * A ^ 6) := by
    have e1 : J * (2 + cs * K * L) ≤ (cJ * A) * (2 + (q * A) * (cK * A) * (6 * A ^ 3)) := by
      gcongr
    have e2 : (cJ * A) * (2 + (q * A) * (cK * A) * (6 * A ^ 3)) =
        2 * (cJ * A) + 6 * ((cJ * cK * q) * A ^ 6) := by ring
    have e3 : cJ * A ≤ M * A ^ 6 := Nat.mul_le_mul hcJ hA6
    have e4 : (cJ * cK * q) * A ^ 6 ≤ M * A ^ 6 := Nat.mul_le_mul_right _ hcJKq
    omega
  have hkp1 : 1 ≤ M * A ^ kp := Nat.mul_le_mul hM1 (Nat.one_le_pow _ _ hA1)
  have hmx : 4 * Mx + 1 ≤ 5 * (M * A ^ kp) := by
    have := Nat.mul_le_mul_right (A ^ kp) hH
    omega
  have hP1 : (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) ≤ 65 * Y := by
    calc (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) ≤ (13 * (M * A ^ 6)) * (5 * (M * A ^ kp)) :=
          Nat.mul_le_mul hub hmx
      _ = 65 * Y := by rw [hY]; ring
  have hJKL : J * K * L ≤ 6 * Y := by
    calc J * K * L ≤ (cJ * A) * (cK * A) * (6 * A ^ 3) := by gcongr
      _ = 6 * ((cJ * cK) * A ^ 5) := by ring
      _ ≤ 6 * (M * A ^ 5) := by gcongr
      _ ≤ 6 * Y := by gcongr; exact hMY 5 (by omega)
  have hKL : K * L ≤ 6 * Y := by
    calc K * L ≤ (cK * A) * (6 * A ^ 3) := by gcongr
      _ = 6 * (cK * A ^ 4) := by ring
      _ ≤ 6 * (M * A ^ 4) := by gcongr
      _ ≤ 6 * Y := by gcongr; exact hMY 4 (by omega)
  have hY1 : ∀ x, x ≤ M → x * A ≤ Y := fun x hx => by
    calc x * A ≤ M * A ^ 1 := by rw [pow_one]; gcongr
      _ ≤ Y := hMY 1 (by omega)
  have hA' : A ≤ Y := by have := hY1 1 hM1; omega
  have hcsY : cs ≤ Y := hcs.trans (hY1 q hq)
  have hJY : J ≤ Y := hJ.trans (hY1 cJ hcJ)
  have hKY : K ≤ Y := hK.trans (hY1 cK hcK)
  have hLY : L ≤ 6 * Y := hL.trans (by
    gcongr
    calc A ^ 3 ≤ M * A ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ Y := hMY 3 (by omega))
  have hRpY : Rp ≤ Y := hRp.trans (by
    calc A ^ 5 ≤ M * A ^ 5 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ Y := hMY 5 (by omega))
  have hY0 : 1 ≤ Y := le_trans hA1 hA'
  omega

theorem exp_bound (b l kp bQ bF lH lq cJ cK : ℕ) (hl : 1 ≤ l)
    (hb : 16 * (bQ + bF + kp + lH + lq + cJ + cK + 8) ≤ b) :
    10 + 2 * (cJ + cK + (lq + 1) + (lH + 1)) + l * (kp + 6) + 4 ≤ b * l ∧ 16 ≤ b * l := by
  set β := bQ + bF + kp + lH + lq + cJ + cK + 8
  have h1 : kp + 6 ≤ β := by omega
  have h2 : 14 + 2 * (cJ + cK + (lq + 1) + (lH + 1)) ≤ 15 * β := by omega
  have h3 : 16 * β * l ≤ b * l := Nat.mul_le_mul_right _ hb
  have h4 : l * (kp + 6) ≤ β * l := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h1
  have h5 : 15 * β ≤ 15 * β * l := Nat.le_mul_of_pos_right _ hl
  refine ⟨by nlinarith, by nlinarith⟩

theorem poly_bound (X : QCtx) (hS : X.S.OK) :
    4 + X.as'.length + X.bs'.length + X.cs.length + X.ub * (4 * X.Mx + 1) +
      32 * (X.JJ * X.KK * X.LL + X.cs.length + X.JJ) + X.JJ + X.KK + X.LL + X.TT + 2 * X.Rp +
      X.n + X.KK * X.LL + 200 < 2 ^ (X.w - 3) ∧ 16 ≤ X.w := by
  obtain ⟨hc0, hac0, -, -, -, -, -, -, hb⟩ := hS
  have hc : 0 < X.cfg.c := hc0
  have hac : 2 * X.cfg.a ≤ X.cfg.c := hac0
  have hn : X.as.length = X.n := X.hleg.as_length
  set l := Nat.log 2 (X.n + 2) + 1 with hl
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ l := ⟨_, rfl⟩
  have hnA : X.n + 2 ≤ A := hA ▸ (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hlA : l ≤ A := hA ▸ (Nat.lt_two_pow_self).le
  have hl1 : 1 ≤ l := by omega
  have hA1 : 1 ≤ A := by omega
  have hlg : lg X.as.length = l := by rw [hn]; rfl
  have hJ : X.JJ ≤ X.cfg.cJ * A := by
    show X.cfg.cJ * lg X.as.length ≤ _; rw [hlg]; exact Nat.mul_le_mul_left _ hlA
  have hK : X.KK ≤ X.cfg.cK * A := by
    show X.cfg.cK * lg X.as.length ≤ _; rw [hlg]; exact Nat.mul_le_mul_left _ hlA
  have hr1 : ∀ u v, 0 < v → u ≤ v → max 1 (rootP X.as.length u v) ≤ A := by
    intro u v hv huv
    have := rootP_le X.as.length u v 1 hv (by omega)
    have h' : (X.as.length + 1) ^ 1 ≤ A := by rw [pow_one, hn]; omega
    omega
  have hL : X.LL ≤ 6 * A ^ 3 := by
    show 6 * (max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) *
      lg X.as.length ^ 2) ≤ _
    rw [hlg]
    have h1 := hr1 (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c) (by omega) (by omega)
    have h2 : l ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hlA 2
    calc 6 * (max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) * l ^ 2)
        ≤ 6 * (A * A ^ 2) := by gcongr
      _ = 6 * A ^ 3 := by ring
  have hT : X.TT ≤ A := hr1 (2 * X.cfg.a) X.cfg.c hc hac
  have hRp : X.Rp ≤ A ^ 5 := by
    show rootP X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) * lg X.as.length ^ 3 ≤ _
    rw [hlg]
    have h1 := rootP_le X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) 2 (by omega)
      (by omega)
    have h1' : (X.as.length + 1) ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : l ^ 3 ≤ A ^ 3 := Nat.pow_le_pow_left hlA 3
    calc rootP X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) * l ^ 3
        ≤ A ^ 2 * A ^ 3 := Nat.mul_le_mul (h1.trans h1') h2
      _ = A ^ 5 := by ring
  have hcs : X.cs.length ≤ X.S.q * A :=
    X.hq.cs_length.trans (Nat.mul_le_mul_left _ (by omega))
  have has : X.as'.length ≤ A := by
    have := len_sub X.as' X.as X.hq.as'_nodup X.hq.as'_subset; omega
  have hbs : X.bs'.length ≤ A := by
    have := len_sub X.bs' X.bs X.hq.bs'_nodup X.hq.bs'_subset
    have := X.hleg.bs_length; omega
  have hMx : X.Mx ≤ X.S.H * A ^ X.S.kp := by
    show X.S.H * (X.n + 2) ^ X.S.kp ≤ _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnA _)
  obtain ⟨hM1, hcJ, hcK, hq, hH, hcJK, hcJKq⟩ := M_bounds X.cfg.cJ X.cfg.cK X.S.q X.S.H
  have hsum := arithY A _ X.S.kp X.JJ X.KK X.LL X.TT X.Rp X.cs.length X.as'.length
    X.bs'.length X.Mx X.n X.cfg.cJ X.cfg.cK X.S.q X.S.H hA1 hM1 hcJ hcK hq hH hcJK hcJKq hJ hK hL
    hT hRp hcs has hbs hMx (by omega)
  have hub : X.ub = 5 + X.JJ * (2 + X.cs.length * X.KK * X.LL) := rfl
  rw [← hub] at hsum
  set lq := Nat.log 2 (X.S.q + 1)
  set lH := Nat.log 2 X.S.H
  have hMp : (X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1) ≤
      2 ^ (X.cfg.cJ + X.cfg.cK + (lq + 1) + (lH + 1)) := by
    rw [pow_add, pow_add, pow_add]
    have e1 : X.cfg.cJ + 1 ≤ 2 ^ X.cfg.cJ := Nat.lt_two_pow_self
    have e2 : X.cfg.cK + 1 ≤ 2 ^ X.cfg.cK := Nat.lt_two_pow_self
    have e3 : X.S.q + 1 ≤ 2 ^ (lq + 1) := (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have e4 : X.S.H + 1 ≤ 2 ^ (lH + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    gcongr
  set γ := X.cfg.cJ + X.cfg.cK + (lq + 1) + (lH + 1)
  have hYp : 1024 * (((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 *
      A ^ (X.S.kp + 6)) ≤ 2 ^ (10 + 2 * γ + l * (X.S.kp + 6)) := by
    have : ((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 ≤ (2 ^ γ) ^ 2 :=
      Nat.pow_le_pow_left hMp 2
    have e1 : A ^ (X.S.kp + 6) = 2 ^ (l * (X.S.kp + 6)) := by rw [hA, ← pow_mul]
    have e2 : (2 ^ γ) ^ 2 = 2 ^ (2 * γ) := by rw [← pow_mul, mul_comm]
    calc 1024 * (((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 *
          A ^ (X.S.kp + 6)) ≤ 1024 * ((2 ^ γ) ^ 2 * A ^ (X.S.kp + 6)) := by gcongr
      _ = 2 ^ 10 * 2 ^ (2 * γ) * 2 ^ (l * (X.S.kp + 6)) := by rw [e1, e2]; ring
      _ = 2 ^ (10 + 2 * γ + l * (X.S.kp + 6)) := by rw [← pow_add, ← pow_add]
  obtain ⟨hexp, hw16⟩ := exp_bound X.S.b l X.S.kp X.S.G.bQ X.S.G.bF lH lq X.cfg.cJ X.cfg.cK hl1 hb
  have hw : X.w = X.S.b * l := rfl
  refine ⟨lt_of_le_of_lt (hsum.trans hYp) ?_, by rw [hw]; exact hw16⟩
  exact Nat.pow_lt_pow_right (by norm_num) (by rw [hw]; omega)

theorem W_bound (X : QCtx) (hw : 4 ≤ X.w) : X.W < 2 ^ (X.w - 2) := by
  have h1 : X.W * X.w < 2 ^ X.w := by
    have := X.hsto.1
    have h2 := (X.mP 0).isLt
    unfold QCtx.W QCtx.ws; rw [← this]; exact h2
  have h3 : 2 ^ X.w = 2 ^ (X.w - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  by_contra h
  push Not at h
  have : 2 ^ (X.w - 2) * 4 ≤ X.W * X.w := Nat.mul_le_mul h hw
  omega

theorem big_bound (X : QCtx) (hS : X.S.OK) :
    X.gb + X.ub * (4 * X.Mx + 1) + 32 * (X.JJ * X.KK * X.LL + X.cs.length + X.JJ) + X.JJ +
      X.KK + X.LL + X.TT + 2 * X.Rp + X.n + X.KK * X.LL + 200 < 2 ^ (X.w - 1) ∧ 16 ≤ X.w := by
  obtain ⟨h1, hw⟩ := poly_bound X hS
  have h2 := W_bound X (by omega)
  have e1 : 2 ^ (X.w - 2) = 2 ^ (X.w - 3) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have e2 : 2 ^ (X.w - 1) = 2 ^ (X.w - 2) * 2 := by
    rw [← pow_succ]; congr 1; omega
  refine ⟨?_, hw⟩
  unfold QCtx.gb
  omega


theorem storedWords_eq (X : QCtx) (hw : 0 < X.w) :
    storedWords X.w (storedLength X.mP) = X.W := by
  have hL : storedLength X.mP = X.W * X.w := X.hsto.1
  rw [hL]; unfold storedWords
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  · rw [Nat.succ_mul]; omega

theorem z0e (X : QCtx) (k : ℕ) : X.Z0.e k = (X.m0 (k : ℤ)).toInt := rfl

theorem z0e_stored (X : QCtx) (hw : 0 < X.w) (a : ℕ) (ha : a < X.W) :
    X.Z0.e (a + 1) = (iv X.w (X.ws.getD a 0)).toInt := by
  rw [z0e]
  congr 1
  have hW := storedWords_eq X hw
  have hL : storedLength X.mP = X.W * X.w := X.hsto.1
  unfold QCtx.m0 queryMemory
  push_cast
  rw [if_neg (by omega), if_neg (by omega), if_pos (by rw [hW]; omega)]
  have ht : ((a : ℤ) + 1).toNat - 1 = a := by omega
  have h2 : X.mP ((a : ℤ) + 1) = iv X.w (X.ws.getD a 0) := X.hsto.2 a ha
  rw [ht, h2]
  have hlt : (BitVec.ofInt X.w (X.ws.getD a 0)).toNat < 2 ^ (storedLength X.mP - a * X.w) := by
    refine lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hL]
    have : (a + 1) * X.w ≤ X.W * X.w := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at this
    omega
  rw [Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem z0e_query (X : QCtx) (hw : 0 < X.w) (j : ℕ) :
    X.Z0.e (X.W + 1 + j) = (iv X.w (X.qi.getD j 0)).toInt := by
  rw [z0e]
  congr 1
  have hW := storedWords_eq X hw
  unfold QCtx.m0 queryMemory
  push_cast
  rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [hW]; omega), hW]
  have ht : ((X.W : ℤ) + 1 + j).toNat - 1 - X.W = j := by omega
  rw [ht]

theorem qi_length (X : QCtx) : X.qi.length = 3 + X.as'.length + X.bs'.length + X.cs.length := by
  simp [QCtx.qi, queryInput]; ring

theorem z0e_fresh (X : QCtx) (hw : 0 < X.w) (k : ℕ) (hk : X.gb ≤ k) : X.Z0.e k = 0 := by
  have : k = X.W + 1 + (k - X.W - 1) := by unfold QCtx.gb at hk; omega
  rw [this, z0e_query X hw]
  have hq := qi_length X
  rw [List.getD_eq_default _ _ (by unfold QCtx.gb at hk; omega)]
  simp

theorem toInt_small {w : ℕ} (hw : 0 < w) {x : ℤ} (h : |x| < 2 ^ (w - 1)) : (iv w x).toInt = x :=
  toInt_iv' hw (by linarith [neg_abs_le x]) (lt_of_le_of_lt (le_abs_self x) h)


open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

theorem getD_flatMap {α β : Type} (l : List α) (f : α → List β) (d : β) :
    ∀ (j : ℕ) (hj : j < l.length) (x : ℕ), x < (f l[j]).length →
      (l.flatMap f).getD (((l.map (fun a => (f a).length)).take j).sum + x) d = (f l[j]).getD x d ∧
      ((l.map (fun a => (f a).length)).take j).sum + (f l[j]).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a l ih =>
    intro j hj x hx
    rcases j with _ | j
    · simp only [List.take_zero, List.sum_nil, zero_add, List.flatMap_cons, List.getElem_cons_zero]
      simp only [List.getElem_cons_zero] at hx
      refine ⟨List.getD_append _ _ _ _ hx, by simp⟩
    · simp only [List.length_cons] at hj
      have hj' : j < l.length := by omega
      simp only [List.getElem_cons_succ] at hx ⊢
      obtain ⟨h1, h2⟩ := ih j hj' x hx
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.flatMap_cons,
        List.length_append]
      refine ⟨?_, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [show (f a).length + ((l.map (fun a => (f a).length)).take j).sum + x - (f a).length =
        ((l.map (fun a => (f a).length)).take j).sum + x by omega]
      exact h1

def keys (K L : ℕ) : List (Fin K × Fin L) :=
  (List.finRange K).flatMap fun k => (List.finRange L).map fun i => (k, i)

theorem keys_length (K L : ℕ) : (keys K L).length = K * L := by
  simp [keys, List.length_flatMap, List.sum_replicate]

theorem flatMap_keys {β : Type} (K L : ℕ) (g : Fin K → Fin L → List β) :
    (List.finRange K).flatMap (fun k => (List.finRange L).flatMap (g k)) =
      (keys K L).flatMap (fun ki => g ki.1 ki.2) := by
  simp only [keys, List.flatMap_assoc, List.flatMap_map]

theorem map_keys {β : Type} (K L : ℕ) (g : Fin K × Fin L → β) :
    (keys K L).map g = (List.finRange K).flatMap (fun k => (List.finRange L).map fun i => g (k, i)) := by
  simp only [keys, List.map_flatMap, List.map_map]; rfl

section okData
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

noncomputable def pentry (j : Fin X.JJ) (ki : Fin X.KK × Fin X.LL) : List ℤ :=
  ((prt X runs j ki.1 ki.2).card : ℤ) :: (prt X runs j ki.1 ki.2).sort (· ≤ ·)
noncomputable def tentry (j : Fin X.JJ) (ki : Fin X.KK × Fin X.LL) : List ℤ :=
  ((tbl X Rl runs dr j ki.1 ki.2).length : ℤ) :: tbl X Rl runs dr j ki.1 ki.2
noncomputable def blk (j : Fin X.JJ) : List ℤ :=
  [((runs j).1 : ℤ)] ++ (keys X.KK X.LL).flatMap (pentry X runs j) ++
    (keys X.KK X.LL).flatMap (tentry X Rl runs dr j)

theorem plens_eq (j : Fin X.JJ) :
    plens X runs j = (keys X.KK X.LL).map (fun ki => (pentry X runs j ki).length) := by
  rw [map_keys]; unfold plens pentry
  simp [Finset.length_sort, add_comm]

theorem tlens_eq (j : Fin X.JJ) :
    tlens X Rl runs dr j = (keys X.KK X.LL).map (fun ki => (tentry X Rl runs dr j ki).length) := by
  rw [map_keys]; unfold tlens tentry
  simp [add_comm]

theorem blk_length (j : Fin X.JJ) : (blk X Rl runs dr j).length = runLen X Rl runs dr j := by
  unfold blk runLen
  simp only [List.length_append, List.length_singleton, List.length_flatMap, plens_eq, tlens_eq]

theorem ws_ok (hst : X.st = .ok Rl runs dr) :
    X.ws = [2, (X.as.length : ℤ), (X.JJ : ℤ), (X.KK : ℤ), (X.LL : ℤ), (X.TT : ℤ),
      (Rl.length : ℤ)] ++ (Bsort X ++ (Rl ++ (List.finRange X.JJ).flatMap (blk X Rl runs dr))) := by
  unfold QCtx.ws
  rw [hst]
  simp only [RecoveryStorage3SUM.Variant.storedWords, List.append_assoc]
  congr 3
  unfold blk pentry tentry prt tbl
  congr 1; funext j
  rw [flatMap_keys, flatMap_keys]
  simp only [List.cons_append, List.nil_append]

theorem bsort_length : (Bsort X).length = X.bs.toFinset.card := Finset.length_sort _

theorem ws_run (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) (x : ℕ)
    (hx : x < runLen X Rl runs dr j) :
    X.ws.getD (runStart X Rl runs dr j + x) 0 = (blk X Rl runs dr j).getD x 0 ∧
      runStart X Rl runs dr j + runLen X Rl runs dr j ≤ X.W := by
  have hl : (List.finRange X.JJ).map (fun a => (blk X Rl runs dr a).length) =
      (List.finRange X.JJ).map (runLen X Rl runs dr) := by
    congr 1; funext a; exact blk_length X Rl runs dr a
  have hj : (j : ℕ) < (List.finRange X.JJ).length := by simp
  have hfj : (List.finRange X.JJ)[(j : ℕ)] = j := by simp
  have H := getD_flatMap (List.finRange X.JJ) (blk X Rl runs dr) 0 j hj x
    (by rw [hfj, blk_length]; exact hx)
  rw [hl, hfj, blk_length] at H
  unfold QCtx.W
  rw [ws_ok X Rl runs dr hst]
  unfold runStart
  have hb := bsort_length X
  simp only [List.length_append, List.length_cons, List.length_nil, hb]
  constructor
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _
      (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_cons, List.length_nil, hb]
    rw [← H.1]; congr 1; omega
  · have := H.2; omega

end okData





open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

theorem prod_get {α β : Type} (l2 : List β) : ∀ (l1 : List α) (x : ℕ),
    (l1.flatMap fun a => l2.map fun b => (a, b))[x]? =
      (l1[x / l2.length]?).bind fun a => (l2[x % l2.length]?).map fun b => (a, b) := by
  rcases Nat.eq_zero_or_pos l2.length with h0 | hm
  · have : l2 = [] := List.eq_nil_of_length_eq_zero h0
    subst this; intro l1 x; simp
  intro l1
  induction l1 with
  | nil => intro x; simp
  | cons a l ih =>
    intro x
    rw [List.flatMap_cons]
    by_cases hx : x < l2.length
    · rw [List.getElem?_append_left (by simpa using hx), Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]
      simp
    · push Not at hx
      rw [List.getElem?_append_right (by simpa using hx), List.length_map, ih]
      have e1 : x / l2.length = (x - l2.length) / l2.length + 1 := by
        rw [← Nat.sub_add_cancel hx, Nat.add_div_right _ hm]; simp
      have e2 : x % l2.length = (x - l2.length) % l2.length := by
        conv_lhs => rw [← Nat.sub_add_cancel hx]
        simp
      rw [e1, e2]; simp

theorem keys_get (K L : ℕ) (k : Fin K) (i : Fin L) :
    (keys K L)[(k : ℕ) * L + i]? = some (k, i) := by
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold keys
  have := prod_get (List.finRange L) (List.finRange K) ((k : ℕ) * L + i)
  simp only [List.length_finRange] at this
  have e1 : ((k : ℕ) * L + i) / L = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt i.isLt]; simp
  have e2 : ((k : ℕ) * L + i) % L = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have h' : ((List.finRange K).flatMap fun k => (List.finRange L).map fun i => (k, i)) =
      ((List.finRange K).flatMap fun a => (List.finRange L).map fun b => (a, b)) := rfl
  rw [this, e1, e2]; simp

theorem partPairs_get (P B : Finset ℤ) (x : ℕ) (hx : x < P.card * B.card) :
    (partPairs P B)[x]? = some ((P.sort (· ≤ ·)).getD (x / B.card) 0,
      (B.sort (· ≤ ·)).getD (x % B.card) 0) ∧ x / B.card < P.card ∧ x % B.card < B.card := by
  have hB : 0 < B.card := by
    rcases Nat.eq_zero_or_pos B.card with h | h
    · rw [h] at hx; simp at hx
    · exact h
  have h1 : x / B.card < P.card := (Nat.div_lt_iff_lt_mul hB).mpr hx
  have h2 : x % B.card < B.card := Nat.mod_lt _ hB
  refine ⟨?_, h1, h2⟩
  unfold partPairs
  rw [prod_get, Finset.length_sort]
  have h1' : x / B.card < (P.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact h1
  have h2' : x % B.card < (B.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact h2
  rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2', List.getD_eq_getElem _ _ h1',
    List.getD_eq_getElem _ _ h2']
  rfl

theorem partPairs_none (P B : Finset ℤ) (x : ℕ) (hx : P.card * B.card ≤ x) :
    (partPairs P B)[x]? = none := by
  apply List.getElem?_eq_none
  unfold partPairs
  simp [List.length_flatMap, Finset.length_sort, List.sum_replicate]
  linarith [hx, mul_comm P.card B.card]


section okData
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem part_entry (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL)
    (x : ℕ) (hx : x < 1 + (prt X runs j k i).card) :
    X.ws.getD (partStart X Rl runs dr j k i + x) 0 = (pentry X runs j (k, i)).getD x 0 ∧
      partStart X Rl runs dr j k i + 1 + (prt X runs j k i).card ≤ X.W := by
  set u := (k : ℕ) * X.LL + i with hu
  have hg := keys_get X.KK X.LL k i
  rw [← hu] at hg
  have hk : u < (keys X.KK X.LL).length := by
    by_contra hc; push Not at hc; rw [List.getElem?_eq_none hc] at hg; simp at hg
  have hku : (keys X.KK X.LL)[u] = (k, i) := by
    rw [List.getElem?_eq_getElem hk] at hg; simpa using hg
  have hlen : (pentry X runs j (k, i)).length = 1 + (prt X runs j k i).card := by
    simp [pentry, Finset.length_sort, add_comm]
  have H := getD_flatMap (keys X.KK X.LL) (pentry X runs j) 0 u hk x (by rw [hku, hlen]; exact hx)
  rw [← plens_eq, hku, hlen] at H
  have hPF : ((plens X runs j).take u).sum + (1 + (prt X runs j k i).card) ≤ (plens X runs j).sum := by
    have := H.2; rw [List.length_flatMap, ← plens_eq] at this; exact this
  have hrl : runLen X Rl runs dr j = 1 + (plens X runs j).sum + (tlens X Rl runs dr j).sum := rfl
  have hlt : 1 + ((plens X runs j).take u).sum + x < runLen X Rl runs dr j := by omega
  obtain ⟨h1, h2⟩ := ws_run X Rl runs dr hst j _ hlt
  have hps : partStart X Rl runs dr j k i = runStart X Rl runs dr j + 1 + ((plens X runs j).take u).sum := rfl
  refine ⟨?_, by omega⟩
  rw [hps, show runStart X Rl runs dr j + 1 + ((plens X runs j).take u).sum + x =
    runStart X Rl runs dr j + (1 + ((plens X runs j).take u).sum + x) by ring, h1]
  unfold blk
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_singleton]
  rw [List.getD_append _ _ _ _ (by rw [List.length_flatMap, ← plens_eq]; omega)]
  rw [show 1 + ((plens X runs j).take u).sum + x - 1 = ((plens X runs j).take u).sum + x by omega]
  rw [← H.1]

end okData

theorem prt_sub (X : QCtx) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) : prt X runs j k i ⊆ X.as.toFinset := by
  intro v hv
  unfold prt part at hv
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hv
  obtain ⟨a, -, rfl⟩ := hv
  exact a.2

theorem prt_card (X : QCtx) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) : (prt X runs j k i).card ≤ X.n := by
  have h1 := Finset.card_le_card (prt_sub X runs j k i)
  have h2 := List.toFinset_card_le X.as
  have h3 := X.hleg.as_length
  omega

theorem prt_bound (X : QCtx) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) (v : ℤ) (hv : v ∈ prt X runs j k i) :
    |v| ≤ X.Mx := by
  have h1 := prt_sub X runs j k i hv
  rw [List.mem_toFinset] at h1
  have hb := X.hleg.as_bounded _ h1
  unfold PolyBounded at hb
  unfold QCtx.Mx; push_cast; exact hb

theorem sort_getD_mem (P : Finset ℤ) (t : ℕ) (ht : t < P.card) : (P.sort (· ≤ ·)).getD t 0 ∈ P := by
  rw [List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; exact ht)]
  exact (Finset.mem_sort _).mp (List.getElem_mem _)


def pre : HS := seqs [.udiv 59 58 0, .eget 60 37, .sub 61 59 60]
def outB : HS := seqs [.umod 62 58 24, .add 53 24 62]
def inPre : HS := seqs [.setc 62 1, .add 62 37 62, .add 62 62 59, .eget 62 62,
  .umod 63 58 0, .setc 60 8, .add 60 60 63, .eget 63 60, .add 56 62 63,
  .add 57 56 11, .add 57 57 11, .mul 57 57 13, .add 57 57 12, .eget 57 57,
  .setc 60 0, .sub 60 60 57]
def inB : HS := .seq inPre (.ite 60 outB (resHS 53 56 24 59))
def pmHS : HS := .seq pre (.ite 61 inB outB)

theorem pmHS_free : pmHS.CoinFree ∧ pmHS.EvalFree := by
  simp [pmHS, pre, outB, inPre, inB, resHS, seqs, HS.CoinFree, HS.EvalFree]

theorem pmHS_cost : zcost pmHS ≤ 200 := by
  have h := zcost_res 53 56 24 59
  have h8 : cC 8 ≤ 13 := by decide
  simp only [pmHS, pre, outB, inPre, inB, seqs, zcost, cC_0, cC_1] at h ⊢
  omega

theorem pmHS_wv (y : Fin NV) (hy : y.val < 56) (h53 : y ≠ 53) : pmHS.wv y = false := by
  revert y; decide

theorem pmHS_wa (t : Fin NA) : pmHS.wa t = false := by revert t; decide

theorem pmHS_we : pmHS.we = false := by decide

theorem pre_v (Y : ZS) : (zsl pre Y).v 59 = Y.v 58 / Y.v 0 ∧ (zsl pre Y).v 61 =
    Y.v 58 / Y.v 0 - Y.e (Y.v 37).toNat ∧ (∀ y : Fin NV, y.val < 59 → (zsl pre Y).v y = Y.v y) ∧
    (zsl pre Y).e = Y.e := by
  refine ⟨by simp [pre, seqs, zsl], by simp [pre, seqs, zsl], fun y hy => ?_, rfl⟩
  apply zsl_v_frame
  revert y; decide

theorem pre_zok (w : ℕ) (Y : ZS) (h1 : 0 ≤ Y.v 58) (h2 : Y.v 58 < 2 ^ (w - 1)) (h3 : 0 ≤ Y.v 0)
    (h4 : Y.v 0 < 2 ^ (w - 1)) (h5 : 0 ≤ Y.v 37) (h6 : Y.v 37 < 2 ^ (w - 1)) : zok w pre Y := by
  simp [pre, seqs, zok, zsl]; exact ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩

theorem outB_v (Y : ZS) : (zsl outB Y).v 53 = Y.v 24 + Y.v 58 % Y.v 24 := by
  simp [outB, seqs, zsl]

theorem outB_zok (w : ℕ) (Y : ZS) (h1 : 0 ≤ Y.v 58) (h2 : Y.v 58 < 2 ^ (w - 1)) (h3 : 0 ≤ Y.v 24)
    (h4 : Y.v 24 < 2 ^ (w - 1)) : zok w outB Y := by
  simp [outB, seqs, zok]; exact ⟨h1, h2, h3, h4⟩

theorem inPre_v (Y : ZS) :
    (zsl inPre Y).v 56 = Y.e (Y.v 37 + 1 + Y.v 59).toNat + Y.e (8 + Y.v 58 % Y.v 0).toNat ∧
    (zsl inPre Y).v 60 = 0 - Y.e ((Y.e (Y.v 37 + 1 + Y.v 59).toNat +
      Y.e (8 + Y.v 58 % Y.v 0).toNat + Y.v 11 + Y.v 11) * Y.v 13 + Y.v 12).toNat ∧
      (∀ y : Fin NV, y.val < 56 → (zsl inPre Y).v y = Y.v y) ∧ (zsl inPre Y).e = Y.e := by
  refine ⟨by simp [inPre, seqs, zsl], by simp [inPre, seqs, zsl], fun y hy => ?_, rfl⟩
  apply zsl_v_frame
  revert y; decide

theorem inPre_zok (w : ℕ) (Y : ZS) (h1 : 0 ≤ Y.v 37 + 1 + Y.v 59)
    (h2 : Y.v 37 + 1 + Y.v 59 < 2 ^ (w - 1)) (h3 : 0 ≤ Y.v 58) (h4 : Y.v 58 < 2 ^ (w - 1))
    (h5 : 0 ≤ Y.v 0) (h6 : Y.v 0 < 2 ^ (w - 1)) (h7 : 8 + Y.v 58 % Y.v 0 < 2 ^ (w - 1))
    (h8 : 0 ≤ (Y.e (Y.v 37 + 1 + Y.v 59).toNat + Y.e (8 + Y.v 58 % Y.v 0).toNat + Y.v 11 + Y.v 11) *
      Y.v 13 + Y.v 12)
    (h9 : (Y.e (Y.v 37 + 1 + Y.v 59).toNat + Y.e (8 + Y.v 58 % Y.v 0).toNat + Y.v 11 + Y.v 11) *
      Y.v 13 + Y.v 12 < 2 ^ (w - 1)) : zok w inPre Y := by
  have h7' : 0 ≤ 8 + Y.v 58 % Y.v 0 := by
    rcases eq_or_lt_of_le h5 with h | h
    · rw [← h]; simp; omega
    · have := Int.emod_nonneg (Y.v 58) h.ne'; omega
  simp [inPre, seqs, zok, zsl]
  exact ⟨⟨h1, h2⟩, ⟨h3, h4, h5, h6⟩, ⟨h7', h7⟩, h8, h9⟩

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

theorem ws_okB (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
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
  obtain ⟨hW, hg⟩ := ws_okB X Rl runs dr hst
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

theorem inB_spec (w : ℕ) (hw : 0 < w) (Y : ZS) (x n p Mx ub gb a b : ℤ) (mem : Bool)
    (h58 : Y.v 58 = x) (h0 : Y.v 0 = n) (h24 : Y.v 24 = p) (h11 : Y.v 11 = Mx) (h13 : Y.v 13 = ub)
    (h12 : Y.v 12 = gb) (hI1 : 0 ≤ Y.v 37 + 1 + Y.v 59) (hI2 : Y.v 37 + 1 + Y.v 59 < 2 ^ (w - 1))
    (hA : Y.e (Y.v 37 + 1 + Y.v 59).toNat = a) (hB : Y.e (8 + x % n).toNat = b)
    (hx0 : 0 ≤ x) (hx : x < 2 ^ (w - 1)) (hn0 : 0 < n) (hn : 8 + n < 2 ^ (w - 1)) (hp0 : 0 < p)
    (hp : p < 2 ^ (w - 1)) (hab : |a + b| ≤ 2 * Mx) (hMx2 : 2 * Mx < 2 ^ (w - 1)) (hub0 : 0 ≤ ub)
    (hgb0 : 0 ≤ gb) (hcellB : gb + ub * (4 * Mx) < 2 ^ (w - 1))
    (hF : Y.e ((a + b + Mx + Mx) * ub + gb).toNat = if mem then 1 else 0) :
    zok w inB Y ∧ (zsl inB Y).v 53 = if mem then p + x % p else (a + b) % p := by
  obtain ⟨e56, e60, efr, ee⟩ := inPre_v Y
  simp only [hA, h58, h0, hB, h11, h13, h12] at e56 e60
  rw [hF] at e60
  set Y2 := zsl inPre Y with hY2
  have hY58 : Y2.v 58 = x := by rw [hY2]; simp [inPre, seqs, zsl, h58]
  have hY24 : Y2.v 24 = p := by rw [efr 24 (by decide), h24]
  have hab' := abs_le.mp hab
  have hm0 : 0 ≤ a + b + Mx + Mx := by linarith
  have hm1 : (a + b + Mx + Mx) * ub ≤ ub * (4 * Mx) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hub0
  have hm2 : 0 ≤ (a + b + Mx + Mx) * ub := mul_nonneg hm0 hub0
  have hz1 : zok w inPre Y := by
    apply inPre_zok w Y hI1 hI2 (by rw [h58]; exact hx0) (by rw [h58]; exact hx)
      (by rw [h0]; linarith) (by rw [h0]; linarith)
    · rw [h58, h0]; have := Int.emod_lt_of_pos x hn0; linarith
    · rw [h58, h0, hA, hB, h11, h13, h12]; linarith
    · rw [h58, h0, hA, hB, h11, h13, h12]; linarith
  have hr60 : (iv w (Y2.v 60)).toInt = Y2.v 60 := by
    rw [e60]; apply toInt_iv' hw
    · have h2p : (0 : ℤ) < 2 ^ (w - 1) := by positivity
      cases mem <;> simp <;> linarith
    · have h2p : (0 : ℤ) < 2 ^ (w - 1) := by positivity
      cases mem <;> simp <;> linarith
  have hite : ∀ Z', zsl inB Y = Z' → Z' = if Y2.v 60 < 0 then zsl outB Y2 else
      zsl (resHS 53 56 24 59) Y2 := by
    rintro Z' rfl; show zsl (.ite 60 outB (resHS 53 56 24 59)) Y2 = _; simp only [zsl]
  cases mem
  · have hneg : ¬ Y2.v 60 < 0 := by rw [e60]; simp
    refine ⟨⟨hz1, hr60, ?_⟩, ?_⟩
    · rw [if_neg hneg]
      apply zok_res hw 53 56 24 59 (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [e56]; linarith
      · rw [e56]; linarith
      · rw [hY24]; exact hp0
      · rw [hY24]; exact hp
    · rw [hite _ rfl, if_neg hneg, zsl_res 53 56 24 59 (by decide) (by decide) (by decide)
        (by decide) (by decide) Y2 (by rw [hY24]; exact hp0)]
      simp [e56, hY24]
  · have hneg : Y2.v 60 < 0 := by rw [e60]; simp
    refine ⟨⟨hz1, hr60, ?_⟩, ?_⟩
    · rw [if_pos hneg]
      exact outB_zok _ _ (by rw [hY58]; exact hx0) (by rw [hY58]; exact hx)
        (by rw [hY24]; linarith) (by rw [hY24]; exact hp)
    · rw [hite _ rfl, if_pos hneg, outB_v, hY58, hY24]; simp

theorem pm_value (P B R : Finset ℤ) (p x : ℕ) (a b : ℤ) (hp0 : 0 < p)
    (hpp : (partPairs P B)[x]? = some (a, b)) : (paddedMap P B R p x : ℤ) =
      if decide (a + b ∈ markedSet R B) then (p : ℤ) + (x : ℤ) % (p : ℤ) else (a + b) % (p : ℤ) := by
  unfold paddedMap
  rw [hpp]
  by_cases hm : a + b ∈ markedSet R B
  · simp [hm]
  · simp only [hm, decide_false, not_false_eq_true, if_true, Bool.false_eq_true, if_false, residue]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp0.ne'))]

set_option maxHeartbeats 400000 in
theorem in_case (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) (Y : ZS) (x : ℕ)
    (hlo : ∀ q, 1 ≤ q → q < X.gb → Y.e q = X.Z0.e q) (hbit : BitOK X Rl Y.e)
    (h58 : Y.v 58 = x) (h0 : Y.v 0 = X.n) (h24 : Y.v 24 = (runs j).1) (h11 : Y.v 11 = X.Mx)
    (h13 : Y.v 13 = X.ub) (h12 : Y.v 12 = X.gb) (h37 : Y.v 37 = 1 + partStart X Rl runs dr j k i)
    (h59 : Y.v 59 = ((x / X.n : ℕ) : ℤ)) (hq : x / X.n < (prt X runs j k i).card)
    (hx : (x : ℤ) < 2 ^ (X.w - 1)) (hw16 : 16 ≤ X.w)
    (hgbB : (X.gb : ℤ) + X.ub * (4 * X.Mx + 1) < 2 ^ (X.w - 1)) (hnB : (X.n : ℤ) < 2 ^ (X.w - 1))
    (hpB : ((runs j).1 : ℤ) < 2 ^ (X.w - 1)) :
    zok X.w inB Y ∧ (zsl inB Y).v 53 =
      (paddedMap (part ((runs j).2 k) i) X.bs.toFinset Rl.toFinset (runs j).1 x : ℤ) := by
  have hw : 0 < X.w := by omega
  have hp0 : 0 < (runs j).1 := (p_mem X Rl runs dr hst j).1.pos
  have hcn := prt_card X runs j k i
  have hBc : X.bs.toFinset.card = X.n := by
    rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
  have hnp : 0 < X.n := by
    rcases Nat.eq_zero_or_pos X.n with h0 | h
    · rw [h0, Nat.div_zero] at hq; rw [h0] at hcn; omega
    · exact h
  have hxc : x < (prt X runs j k i).card * X.bs.toFinset.card := by
    rw [hBc]; exact (Nat.div_lt_iff_lt_mul hnp).mp hq
  obtain ⟨hpp, -, -⟩ := partPairs_get (prt X runs j k i) _ x hxc
  rw [hBc] at hpp
  have htn : x % X.n < X.n := Nat.mod_lt _ hnp
  have hqn : ((x / X.n : ℕ) : ℤ) = (x : ℤ) / (X.n : ℤ) := by push_cast; rfl
  have htn' : ((x % X.n : ℕ) : ℤ) = (x : ℤ) % (X.n : ℤ) := by push_cast; rfl
  generalize x / X.n = q at *
  generalize x % X.n = t at *
  have haP := sort_getD_mem (prt X runs j k i) (q) hq
  have haM := prt_bound X runs j k i _ haP
  have hub1 : 1 ≤ X.ub := by unfold QCtx.ub; omega
  have hM0 : (0 : ℤ) ≤ X.Mx := by positivity
  have hub1' : (1 : ℤ) ≤ X.ub := by exact_mod_cast hub1
  have hMub : (X.Mx : ℤ) * 4 ≤ X.ub * (4 * X.Mx) := by
    have := mul_le_mul_of_nonneg_right hub1' (by positivity : (0 : ℤ) ≤ 4 * X.Mx)
    linarith
  have hgb0 : (0 : ℤ) ≤ X.gb := by positivity
  have hdist : (X.ub : ℤ) * (4 * X.Mx + 1) = X.ub * (4 * X.Mx) + X.ub := by ring
  have hMx2 : 2 * (X.Mx : ℤ) < 2 ^ (X.w - 1) := by linarith
  have hcB : (X.gb : ℤ) + X.ub * (4 * X.Mx) < 2 ^ (X.w - 1) := by linarith
  have hMxw : X.Mx < 2 ^ (X.w - 1) := by
    have : (X.Mx : ℤ) < 2 ^ (X.w - 1) := by linarith
    exact_mod_cast this
  obtain ⟨hB8, hbM⟩ := z0_B X Rl runs dr hst hMxw hw (t) htn
  obtain ⟨hpeq, hPW⟩ := part_entry X Rl runs dr hst j k i (1 + q) (by omega)
  have hgbW : X.W + 4 ≤ X.gb := by unfold QCtx.gb; omega
  have h8n : 8 + X.n ≤ X.gb := by have := (ws_okB X Rl runs dr hst).1; omega
  have hA : Y.e (Y.v 37 + 1 + Y.v 59).toNat = ((prt X runs j k i).sort (· ≤ ·)).getD (q) 0 := by
    rw [h37, h59, show (1 + (partStart X Rl runs dr j k i : ℤ) + 1 + (q : ℤ)).toNat =
      partStart X Rl runs dr j k i + (1 + q) + 1 by omega,
      hlo _ (by omega) (by omega), z0e_stored X hw _ (by omega), hpeq]
    simp only [pentry, show 1 + q = q + 1 by ring, List.getD_cons_succ]
    apply toInt_small hw
    have : (X.Mx : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast hMxw
    linarith
  have hB : Y.e (8 + (x : ℤ) % (X.n : ℤ)).toNat = (Bsort X).getD (t) 0 := by
    rw [← htn', show (8 + (t : ℤ)).toNat = 8 + t by omega, hlo _ (by omega) (by omega), hB8]
  set a := ((prt X runs j k i).sort (· ≤ ·)).getD (q) 0 with ha
  set b := (Bsort X).getD (t) 0 with hb
  have hab : |a + b| ≤ 2 * (X.Mx : ℤ) := by
    have h1 := abs_le.mp haM; have h2 := abs_le.mp hbM
    rw [abs_le]; constructor <;> linarith
  have hF : Y.e ((a + b + X.Mx + X.Mx) * X.ub + X.gb).toNat =
      if decide (a + b ∈ markedSet Rl.toFinset X.bs.toFinset) then 1 else 0 := by
    have hc := hbit.1 (a + b) hab
    have hcell : ((a + b + X.Mx + X.Mx) * X.ub + X.gb).toNat = X.cell 0 (a + b + 2 * X.Mx).toNat := by
      unfold QCtx.cell
      have h1 := abs_le.mp hab
      have : 0 ≤ a + b + 2 * X.Mx := by linarith
      have h2 : ((a + b + 2 * X.Mx).toNat : ℤ) = a + b + 2 * X.Mx := Int.toNat_of_nonneg this
      have h3 : 0 ≤ (a + b + X.Mx + X.Mx) * X.ub := mul_nonneg (by linarith) (by positivity)
      zify
      rw [Int.toNat_of_nonneg (by linarith), h2]; ring
    rw [hcell, hc]; simp
  have hI1 : 0 ≤ Y.v 37 + 1 + Y.v 59 := by rw [h37, h59]; positivity
  have hI2 : Y.v 37 + 1 + Y.v 59 < 2 ^ (X.w - 1) := by
    have : (0 : ℤ) ≤ X.ub * (4 * X.Mx + 1) := by positivity
    rw [h37, h59]; push_cast; omega
  have hres := inB_spec X.w hw Y x X.n (runs j).1 X.Mx X.ub X.gb a b
    (decide (a + b ∈ markedSet Rl.toFinset X.bs.toFinset)) h58 h0 h24 h11 h13 h12
    hI1 hI2 hA hB (Int.natCast_nonneg x) hx
    (by exact_mod_cast hnp) (by linarith) (by exact_mod_cast hp0) hpB hab hMx2
    (Int.natCast_nonneg _) hgb0 hcB hF
  exact ⟨hres.1, hres.2.trans (pm_value _ _ _ _ x a b hp0 hpp).symm⟩

theorem main (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (E : Env) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) (Z : ZS)
    (hlo : ∀ q, 1 ≤ q → q < X.gb → Z.e q = X.Z0.e q) (hbit : BitOK X Rl Z.e)
    (hvn : Z.v vN = X.n) (hvmx : Z.v vMX = X.Mx) (hvgb : Z.v vGB = X.gb) (hvub : Z.v vUB = X.ub)
    (hvp : Z.v vP = (runs j).1) (hvop : Z.v vOP = 1 + partStart X Rl runs dr j k i)
    (x : ℕ) (hx : (x : ℤ) < 2 ^ (X.w - 2)) (hvx : Z.v vPMI = x) :
    ZRuns E X.w pmHS Z 200 (fun Z' => Z'.v vPMO =
          (paddedMap (part ((runs j).2 k) i) X.bs.toFinset Rl.toFinset (runs j).1 x : ℤ) ∧
        (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ vPMO → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) := by
  have hS' : X.S.OK := hXS ▸ hS
  obtain ⟨hbig, hw16⟩ := big_bound X hS'
  have hw : 0 < X.w := by omega
  obtain ⟨-, hRp, hp2⟩ := p_mem X Rl runs dr hst j
  set p := (runs j).1 with hp_def
  have hp0 : 0 < p := lt_of_lt_of_le (Nat.Prime.pos (p_mem X Rl runs dr hst j).1) le_rfl
  set P := prt X runs j k i with hP
  have hPdef : part ((runs j).2 k) i = P := rfl
  set c := P.card with hc
  have hcn : c ≤ X.n := prt_card X runs j k i
  set ps := partStart X Rl runs dr j k i with hps
  obtain ⟨hpe0, hPW⟩ := part_entry X Rl runs dr hst j k i 0 (by omega)
  rw [← hps] at hpe0 hPW
  rw [← hP, ← hc] at hPW
  have hgbW : X.W + 4 ≤ X.gb := by unfold QCtx.gb; omega
  have hpow : (2 : ℤ) ^ (X.w - 2) ≤ 2 ^ (X.w - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbigZ : ((X.gb + X.ub * (4 * X.Mx + 1) + 32 * (X.JJ * X.KK * X.LL + X.cs.length + X.JJ) +
      X.JJ + X.KK + X.LL + X.TT + 2 * X.Rp + X.n + X.KK * X.LL + 200 : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    exact_mod_cast hbig
  push_cast at hbigZ
  have hnB : (X.n : ℤ) < 2 ^ (X.w - 1) := by
    have : X.n < 2 ^ (X.w - 1) := by omega
    exact_mod_cast this
  have hgbB : (X.gb : ℤ) + X.ub * (4 * X.Mx + 1) < 2 ^ (X.w - 1) := by
    have : X.gb + X.ub * (4 * X.Mx + 1) < 2 ^ (X.w - 1) := by omega
    exact_mod_cast this
  have hRpB : 2 * (X.Rp : ℤ) < 2 ^ (X.w - 1) := by
    have : 2 * X.Rp < 2 ^ (X.w - 1) := by omega
    exact_mod_cast this
  clear hbigZ
  have hgbN : (X.gb : ℤ) < 2 ^ (X.w - 1) := by
    have : X.gb < 2 ^ (X.w - 1) := by omega
    exact_mod_cast this
  have hcard : (Z.e (Z.v vOP).toNat) = (c : ℤ) := by
    rw [hvop, show (1 + (ps : ℤ)).toNat = ps + 1 by omega, hlo _ (by omega) (by omega),
      z0e_stored X hw ps (by omega)]
    rw [show ps = ps + 0 from rfl, hpe0]
    simp only [pentry, List.getD_cons_zero]
    apply toInt_small hw
    rw [abs_of_nonneg (by positivity)]
    have : (c : ℤ) ≤ X.n := by exact_mod_cast hcn
    linarith
  have hBc : X.bs.toFinset.card = X.n := by
    rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
  set Y1 := zsl pre Z with hY1
  obtain ⟨hY59, hY61, hY1v, hY1e⟩ := pre_v Z
  rw [← hY1] at hY59 hY61 hY1v hY1e
  have hY1a : Y1.a = Z.a := by funext t; exact zsl_a_frame pre t (by revert t; decide) Z
  rw [hvx, hvn] at hY59 hY61
  rw [hcard] at hY61
  have hqn : (x : ℤ) / (X.n : ℤ) = ((x / X.n : ℕ) : ℤ) := by push_cast; rfl
  rw [hqn] at hY59 hY61
  have hpre : zok X.w pre Z := by
    apply pre_zok
    · rw [hvx]; positivity
    · rw [hvx]; linarith
    · rw [hvn]; positivity
    · rw [hvn]; linarith
    · rw [hvop]; positivity
    · rw [hvop]; push_cast; linarith
  have hqx : x / X.n ≤ x := Nat.div_le_self _ _
  have hqx' : ((x / X.n : ℕ) : ℤ) ≤ x := by exact_mod_cast hqx
  have h61r : (iv X.w (Y1.v 61)).toInt = Y1.v 61 := by
    apply toInt_small hw
    rw [hY61, abs_lt]
    have : (c : ℤ) ≤ X.n := by exact_mod_cast hcn
    constructor <;> linarith [Int.natCast_nonneg (x / X.n)]
  have hY58 : Y1.v 58 = x := by rw [hY1v 58 (by decide), hvx]
  have hY24 : Y1.v 24 = p := by rw [hY1v 24 (by decide), hvp]
  have hp2' : (p : ℤ) < 2 ^ (X.w - 1) := by
    have : (p : ℤ) < 2 * X.Rp := by exact_mod_cast hp2
    linarith
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp0
  have hfin : ∀ Z', Z' = zsl pmHS Z → (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ vPMO → Z'.v y = Z.v y) ∧
      Z'.a = Z.a ∧ Z'.e = Z.e := by
    rintro Z' rfl
    exact ⟨fun y hy h53 => zsl_v_frame pmHS y (pmHS_wv y hy h53) Z,
      by funext t; exact zsl_a_frame pmHS t (pmHS_wa t) Z, zsl_e_frame pmHS pmHS_we Z⟩
  have hzv : (zsl pmHS Z).v 53 = if Y1.v 61 < 0 then (zsl inB Y1).v 53 else (zsl outB Y1).v 53 := by
    show (zsl (.ite 61 inB outB) Y1).v 53 = _
    simp only [zsl]; split_ifs <;> rfl
  by_cases hin : Y1.v 61 < 0
  · -- in range
    have hq : x / X.n < c := by rw [hY61] at hin; omega
    have hgbB' : (X.gb : ℤ) + X.ub * (4 * X.Mx + 1) < 2 ^ (X.w - 1) := hgbB
    obtain ⟨hz, hv⟩ := in_case X Rl runs dr hst j k i Y1 x (fun q h1 h2 => by rw [hY1e]; exact hlo q h1 h2)
      (by rw [hY1e]; exact hbit) hY58 (by rw [hY1v 0 (by decide), hvn]) hY24
      (by rw [hY1v 11 (by decide), hvmx]) (by rw [hY1v 13 (by decide), hvub])
      (by rw [hY1v 12 (by decide), hvgb]) (by rw [hY1v 37 (by decide), hvop]) hY59 hq
      (by linarith) hw16 hgbB' hnB hp2'
    have hzok : zok X.w pmHS Z := ⟨hpre, h61r, by rw [if_pos hin]; exact hz⟩
    refine ZRuns.mono (zsl_runs (E := E) pmHS Z hzok (P := fun Z' => Z' = zsl pmHS Z) rfl)
      pmHS_cost ?_
    intro Z' hZ'
    refine ⟨?_, hfin Z' hZ'⟩
    rw [hZ', hzv, if_pos hin, hv]
  · -- out of range
    have hzok : zok X.w pmHS Z := ⟨hpre, h61r, by
      rw [if_neg hin]; exact outB_zok _ _ (by rw [hY58]; positivity) (by rw [hY58]; linarith)
        (by rw [hY24]; positivity) (by rw [hY24]; exact hp2')⟩
    refine ZRuns.mono (zsl_runs (E := E) pmHS Z hzok (P := fun Z' => Z' = zsl pmHS Z) rfl)
      pmHS_cost ?_
    intro Z' hZ'
    refine ⟨?_, hfin Z' hZ'⟩
    rw [hZ', hzv, if_neg hin, outB_v, hY58, hY24]
    have hge : c * X.bs.toFinset.card ≤ x := by
      rw [hBc]
      rcases Nat.eq_zero_or_pos X.n with h0 | hnp
      · rw [h0]; simp
      · rw [hY61] at hin; push Not at hin
        have h1 : c ≤ x / X.n := by omega
        exact le_trans (Nat.mul_le_mul_right _ h1) (Nat.div_mul_le_self x X.n)
    rw [hPdef]
    unfold paddedMap
    rw [partPairs_none P _ x hge]
    push_cast; rfl

end RS3_QT_pm

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ pm : HS, pm.CoinFree ∧ pm.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) (Z : ZS),
      (∀ q, 1 ≤ q → q < X.gb → Z.e q = X.Z0.e q) → BitOK X Rl Z.e →
      Z.v vN = X.n → Z.v vMX = X.Mx → Z.v vGB = X.gb → Z.v vUB = X.ub → Z.v vP = (runs j).1 →
      Z.v vOP = 1 + partStart X Rl runs dr j k i →
      ∀ x : ℕ, (x : ℤ) < 2 ^ (X.w - 2) → Z.v vPMI = x →
      ZRuns E X.w pm Z k₀ (fun Z' => Z'.v vPMO =
          (paddedMap (part ((runs j).2 k) i) X.bs.toFinset Rl.toFinset (runs j).1 x : ℤ) ∧
        (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ vPMO → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) :=
  ⟨RS3_QT_pm.pmHS, RS3_QT_pm.pmHS_free.1, RS3_QT_pm.pmHS_free.2, 200,
    fun X hXS E Rl runs dr hst j k i Z hlo hbit hvn hvmx hvgb hvub hvp hvop x hx hvx =>
      RS3_QT_pm.main S hS X hXS E Rl runs dr hst j k i Z hlo hbit hvn hvmx hvgb hvub hvp hvop x hx hvx⟩
