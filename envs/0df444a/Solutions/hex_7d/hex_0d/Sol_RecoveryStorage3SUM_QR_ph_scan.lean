-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.ph_scan
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:38:48.289572+00:00
-- url     : https://prove2.me/submissions/cb20caa9-a8e8-457f-93f4-ff6c70bb5a7b

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2


set_option autoImplicit false

namespace RS3_QR2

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

/-- The poly part of all addresses and read values is `< 2^(w-3)`. -/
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

/-- The stored words fit: `W < 2^(w-2)`. -/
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

/-- Everything we address or read is `< 2^(w-1)`. -/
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

/-! ### The query memory -/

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

end RS3_QR2

set_option autoImplicit false

namespace RS3_QR2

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

theorem plens_pos (j : Fin X.JJ) (u : ℕ) (hu : u < X.KK * X.LL) : 1 ≤ (plens X runs j).getD u 0 := by
  have hk : u < (keys X.KK X.LL).length := by rw [keys_length]; exact hu
  rw [plens_eq, List.getD_eq_getElem _ _ (by simpa using hk)]; simp [pentry]

theorem tlens_pos (j : Fin X.JJ) (u : ℕ) (hu : u < X.KK * X.LL) :
    1 ≤ (tlens X Rl runs dr j).getD u 0 := by
  have hk : u < (keys X.KK X.LL).length := by rw [keys_length]; exact hu
  rw [tlens_eq, List.getD_eq_getElem _ _ (by simpa using hk)]; simp [tentry]

theorem plens_length (j : Fin X.JJ) : (plens X runs j).length = X.KK * X.LL := by
  rw [plens_eq, List.length_map, keys_length]

theorem tlens_length (j : Fin X.JJ) : (tlens X Rl runs dr j).length = X.KK * X.LL := by
  rw [tlens_eq, List.length_map, keys_length]

theorem prime_word (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) :
    X.ws.getD (runStart X Rl runs dr j) 0 = ((runs j).1 : ℤ) := by
  have := (ws_run X Rl runs dr hst j 0 (by unfold runLen; omega)).1
  rw [Nat.add_zero] at this; rw [this]; rfl

theorem part_word (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) (u : ℕ) (hu : u < X.KK * X.LL) :
    X.ws.getD (runStart X Rl runs dr j + 1 + ((plens X runs j).take u).sum) 0 + 1 =
        (((plens X runs j).getD u 0 : ℕ) : ℤ) ∧
      runStart X Rl runs dr j + 1 + ((plens X runs j).take u).sum + (plens X runs j).getD u 0 ≤
        X.W := by
  have hk : u < (keys X.KK X.LL).length := by rw [keys_length]; exact hu
  have H := getD_flatMap (keys X.KK X.LL) (pentry X runs j) 0 u hk 0 (by simp [pentry])
  rw [← plens_eq] at H
  have hpl : (plens X runs j).getD u 0 = (pentry X runs j (keys X.KK X.LL)[u]).length := by
    rw [plens_eq, List.getD_eq_getElem _ _ (by simpa using hk)]; simp
  have hPF : ((plens X runs j).take u).sum + (plens X runs j).getD u 0 ≤ (plens X runs j).sum := by
    rw [hpl]; have := H.2; rw [List.length_flatMap, ← plens_eq] at this; exact this
  have hlen : 1 + ((plens X runs j).take u).sum < runLen X Rl runs dr j := by
    unfold runLen; rw [hpl] at hPF; simp [pentry] at hPF; omega
  obtain ⟨h1, h2⟩ := ws_run X Rl runs dr hst j _ hlen
  have hrl : runLen X Rl runs dr j = 1 + (plens X runs j).sum + (tlens X Rl runs dr j).sum := rfl
  refine ⟨?_, by omega⟩
  rw [add_assoc, h1]
  unfold blk
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_singleton, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by
    rw [List.length_flatMap, ← plens_eq]; rw [hpl] at hPF; simp [pentry] at hPF; omega)]
  have H1 := H.1; rw [Nat.add_zero] at H1
  rw [H1, hpl]
  simp [pentry, Finset.length_sort]

theorem tab_word (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) (u : ℕ) (hu : u < X.KK * X.LL) :
    X.ws.getD (runStart X Rl runs dr j + 1 + (plens X runs j).sum +
        ((tlens X Rl runs dr j).take u).sum) 0 + 1 = (((tlens X Rl runs dr j).getD u 0 : ℕ) : ℤ) ∧
      runStart X Rl runs dr j + 1 + (plens X runs j).sum + ((tlens X Rl runs dr j).take u).sum +
        (tlens X Rl runs dr j).getD u 0 ≤ X.W := by
  have hk : u < (keys X.KK X.LL).length := by rw [keys_length]; exact hu
  have H := getD_flatMap (keys X.KK X.LL) (tentry X Rl runs dr j) 0 u hk 0 (by simp [tentry])
  rw [← tlens_eq] at H
  have hpl : (tlens X Rl runs dr j).getD u 0 = (tentry X Rl runs dr j (keys X.KK X.LL)[u]).length := by
    rw [tlens_eq, List.getD_eq_getElem _ _ (by simpa using hk)]; simp
  have hPF : ((tlens X Rl runs dr j).take u).sum + (tlens X Rl runs dr j).getD u 0 ≤
      (tlens X Rl runs dr j).sum := by
    rw [hpl]; have := H.2; rw [List.length_flatMap, ← tlens_eq] at this; exact this
  have hlen : 1 + (plens X runs j).sum + ((tlens X Rl runs dr j).take u).sum <
      runLen X Rl runs dr j := by
    unfold runLen; rw [hpl] at hPF; simp [tentry] at hPF; omega
  obtain ⟨h1, h2⟩ := ws_run X Rl runs dr hst j _ hlen
  have hrl : runLen X Rl runs dr j = 1 + (plens X runs j).sum + (tlens X Rl runs dr j).sum := rfl
  refine ⟨?_, by omega⟩
  rw [show runStart X Rl runs dr j + 1 + (plens X runs j).sum +
    ((tlens X Rl runs dr j).take u).sum = runStart X Rl runs dr j + (1 + (plens X runs j).sum +
    ((tlens X Rl runs dr j).take u).sum) by ring, h1]
  unfold blk
  rw [List.getD_append_right _ _ _ _ (by
    simp only [List.length_append, List.length_singleton, List.length_flatMap, ← plens_eq]; omega)]
  simp only [List.length_append, List.length_singleton, List.length_flatMap, ← plens_eq]
  rw [show 1 + (plens X runs j).sum + ((tlens X Rl runs dr j).take u).sum -
    (1 + (plens X runs j).sum) = ((tlens X Rl runs dr j).take u).sum by omega]
  have H1 := H.1; rw [Nat.add_zero] at H1
  rw [H1, hpl]
  simp [tentry]

end okData

end RS3_QR2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace RS3_QR2

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

theorem sum_take_le' (l : List ℕ) (u : ℕ) : (l.take u).sum ≤ l.sum := by
  have := List.sum_take_add_sum_drop l u; omega

theorem varsOK_of (X : QCtx) (Rl : List ℤ) (g : ℕ) {Z Z' : ZS}
    (h : ∀ y : Fin NV, y.val < 15 → Z'.v y = Z.v y) (hV : VarsOK X Rl g Z) : VarsOK X Rl g Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hV
  exact ⟨by rw [h vN (by decide)]; exact h1, by rw [h vW (by decide)]; exact h2,
    by rw [h vQB (by decide)]; exact h3, by rw [h vNA (by decide)]; exact h4,
    by rw [h vNB (by decide)]; exact h5, by rw [h vNC (by decide)]; exact h6,
    by rw [h vJJ (by decide)]; exact h7, by rw [h vKK (by decide)]; exact h8,
    by rw [h vLL (by decide)]; exact h9, by rw [h vTT (by decide)]; exact h10,
    by rw [h vSS (by decide)]; exact h11, by rw [h vMX (by decide)]; exact h12,
    by rw [h vGB (by decide)]; exact h13, by rw [h vUB (by decide)]; exact h14,
    by rw [h vGK (by decide)]; exact h15⟩

theorem mixed (j j' u u' N : ℕ) (hu : u < N) (hu' : u' < N) (h : j * N + u = j' * N + u') :
    j = j' ∧ u = u' := by
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exfalso
    have : (j + 1) * N ≤ j' * N := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this; omega
  · exact ⟨rfl, by omega⟩
  · exfalso
    have : (j' + 1) * N ≤ j * N := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at this; omega

theorem kl_lt (K L : ℕ) (k : Fin K) (i : Fin L) : (k : ℕ) * L + i < K * L := by
  have h1 : ((k : ℕ) + 1) * L ≤ K * L := Nat.mul_le_mul_right _ k.2
  rw [Nat.succ_mul] at h1; have := i.2; omega

theorem flat_eq (X : QCtx) (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) :
    flat X j k i = (j : ℕ) * (X.KK * X.LL) + ((k : ℕ) * X.LL + i) := by
  unfold flat; ring

/-! ### Code -/

def mulsHS : ℕ → HS
  | 0 => .skip
  | k + 1 => .seq (.mul vMX vMX 24) (mulsHS k)

theorem zsl_muls : ∀ (k : ℕ) (Z : ZS), zsl (mulsHS k) Z = Z.setv vMX (Z.v vMX * Z.v 24 ^ k)
  | 0, Z => by
    apply ZS.ext' <;> intros <;> simp [mulsHS, zsl]
    rename_i x; intro h; rw [h]
  | k + 1, Z => by
    have h24 : (24 : Fin NV) ≠ vMX := by decide
    rw [mulsHS, zsl_seq, zsl_muls k]
    apply ZS.ext' <;> intros <;> simp [zsl, h24] <;> split_ifs <;> ring

theorem zok_muls (w : ℕ) : ∀ (k : ℕ) (Z : ZS), zok w (mulsHS k) Z
  | 0, _ => trivial
  | k + 1, _ => ⟨trivial, zok_muls w k _⟩

theorem zcost_muls : ∀ k, zcost (mulsHS k) = k
  | 0 => rfl
  | k + 1 => by simp only [mulsHS, zcost_seq, zcost_muls k]; simp [zcost]; omega

theorem muls_free : ∀ k, (mulsHS k).CoinFree ∧ (mulsHS k).EvalFree
  | 0 => ⟨trivial, trivial⟩
  | k + 1 => ⟨⟨trivial, (muls_free k).1⟩, ⟨trivial, (muls_free k).2⟩⟩

def head1 : HS := seqs [.setc 23 3, .eget vJJ 23, .setc 23 4, .eget vKK 23, .setc 23 5,
  .eget vLL 23, .setc 23 6, .eget vTT 23, .setc 23 7, .eget vSS 23, .setc 24 2, .add 24 vN 24]

def head3 : HS := seqs [.setc 25 4, .add vGB vW 25, .add vGB vGB vNA, .add vGB vGB vNB,
  .add vGB vGB vNC, .mul 26 vNC vKK, .mul 26 26 vLL, .setc 27 2, .add 26 26 27, .mul 26 26 vJJ,
  .setc 27 5, .add vUB 26 27, .setc vGK 0, .mul 31 vKK vLL, .setc 25 8, .add 32 vN vSS,
  .add 32 32 25]

def headHS (S : QSt) : HS := .seq head1 (.seq (.seq (.setc vMX S.H) (mulsHS S.kp)) head3)

def partBody (t : Fin NA) : HS :=
  seqs [.add 38 34 35, .aset t 38 32, .eget 33 32, .add 32 32 33, .setc 25 1, .add 32 32 25]

def runPre : HS := seqs [.eget 33 32, .aset aPR 28 33, .setc 25 1, .add 32 32 25, .mul 34 28 31]

def runBody : HS :=
  .seq runPre (.seq (forLoop 35 31 36 37 (partBody aOFFP)) (forLoop 35 31 36 37 (partBody aOFFT)))

def scanHS (S : QSt) : HS := .seq (headHS S) (forLoop 28 vJJ 29 30 runBody)

theorem scanHS_free (S : QSt) : (scanHS S).CoinFree ∧ (scanHS S).EvalFree := by
  refine ⟨?_, ?_⟩ <;>
  simp [scanHS, headHS, head1, head3, runBody, runPre, partBody, forLoop, seqs, HS.CoinFree,
    HS.EvalFree, (muls_free S.kp).1, (muls_free S.kp).2]

/-! ### Straight-line facts -/

theorem partBody_cost (t : Fin NA) : zcost (partBody t) ≤ 38 := by
  have := cA_le t
  simp [partBody, seqs, zcost, cC_1]; omega

theorem runPre_cost : zcost runPre ≤ 37 := by
  have := cA_le aPR
  simp [runPre, seqs, zcost, cC_1]; omega

theorem partBody_zsl (t : Fin NA) (Z : ZS) :
    (zsl (partBody t) Z).e = Z.e ∧
    (zsl (partBody t) Z).v 32 = Z.v 32 + Z.e (Z.v 32).toNat + 1 ∧
    (∀ y : Fin NV, y ≠ 38 → y ≠ 33 → y ≠ 32 → y ≠ 25 → (zsl (partBody t) Z).v y = Z.v y) ∧
    (∀ s l, (zsl (partBody t) Z).a s l =
      if s = t ∧ l = (Z.v 34 + Z.v 35).toNat then Z.v 32 else Z.a s l) := by
  refine ⟨by simp [partBody, seqs, zsl], by simp [partBody, seqs, zsl], ?_, ?_⟩
  · intro y h1 h2 h3 h4; simp [partBody, seqs, zsl, h1, h2, h3, h4]
  · intro s l; simp [partBody, seqs, zsl]

theorem partBody_zok {w : ℕ} (t : Fin NA) (Z : ZS) (h1 : 0 ≤ Z.v 34 + Z.v 35)
    (h2 : Z.v 34 + Z.v 35 < 2 ^ (w - 1)) (h3 : Win w (Z.v 34 + Z.v 35).toNat)
    (h4 : 0 ≤ Z.v 32) (h5 : Z.v 32 < 2 ^ (w - 1)) : zok w (partBody t) Z := by
  simp [partBody, seqs, zok, zsl]
  exact ⟨⟨h1, h2, h3⟩, h4, h5⟩

theorem runPre_zsl (Z : ZS) :
    (zsl runPre Z).e = Z.e ∧
    (zsl runPre Z).v 32 = Z.v 32 + 1 ∧ (zsl runPre Z).v 34 = Z.v 28 * Z.v 31 ∧
    (∀ y : Fin NV, y ≠ 33 → y ≠ 25 → y ≠ 32 → y ≠ 34 → (zsl runPre Z).v y = Z.v y) ∧
    (∀ s l, (zsl runPre Z).a s l =
      if s = aPR ∧ l = (Z.v 28).toNat then Z.e (Z.v 32).toNat else Z.a s l) := by
  refine ⟨by simp [runPre, seqs, zsl], by simp [runPre, seqs, zsl], by simp [runPre, seqs, zsl],
    ?_, ?_⟩
  · intro y h1 h2 h3 h4; simp [runPre, seqs, zsl, h1, h2, h3, h4]
  · intro s l; simp [runPre, seqs, zsl]

theorem runPre_zok {w : ℕ} (Z : ZS) (h1 : 0 ≤ Z.v 32) (h2 : Z.v 32 < 2 ^ (w - 1))
    (h3 : 0 ≤ Z.v 28) (h4 : Z.v 28 < 2 ^ (w - 1)) (h5 : Win w (Z.v 28).toNat) :
    zok w runPre Z := by
  simp [runPre, seqs, zok, zsl]
  exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

theorem low_ne (y : Fin NV) (hy : y.val < 15) :
    y ≠ 38 ∧ y ≠ 33 ∧ y ≠ 32 ∧ y ≠ 25 ∧ y ≠ 34 ∧ y ≠ 35 ∧ y ≠ 36 ∧ y ≠ 37 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hy (by decide)

section inner
variable {E : Env} (X : QCtx) (Rl : List ℤ)

theorem inner_runs (t : Fin NA) (jf : Fin X.JJ) (lens : List ℕ)
    (hlen : lens.length = X.KK * X.LL) (base : ℕ) (tg : Fin X.JJ → Fin X.KK → Fin X.LL → ℕ)
    (hrd : ∀ u < X.KK * X.LL, X.Z0.e (base + (lens.take u).sum) + 1 = ((lens.getD u 0 : ℕ) : ℤ))
    (hfit : base + lens.sum < 2 ^ (X.w - 1))
    (hwin : 32 * (X.JJ * X.KK * X.LL) + 200 < 2 ^ (X.w - 1))
    (htg : ∀ k i, tg jf k i = base + (lens.take ((k : ℕ) * X.LL + i)).sum)
    (Z : ZS) (hV : VarsOK X Rl 0 Z) (he : Z.e = X.Z0.e) (h31 : Z.v 31 = ((X.KK * X.LL : ℕ) : ℤ))
    (h28 : Z.v 28 = ((jf : ℕ) : ℤ)) (h30 : Z.v 30 = 1)
    (h34 : Z.v 34 = (((jf : ℕ) * (X.KK * X.LL) : ℕ) : ℤ))
    (h32 : Z.v 32 = ((base : ℕ) : ℤ))
    (hpd : ∀ j k i, flat X j k i < (jf : ℕ) * (X.KK * X.LL) → Z.a t (flat X j k i) = tg j k i) :
    ZRuns E X.w (forLoop 35 31 36 37 (partBody t)) Z (X.KK * X.LL * (38 + 7) + 12)
      (fun Z' => VarsOK X Rl 0 Z' ∧ Z'.e = X.Z0.e ∧ Z'.v 31 = ((X.KK * X.LL : ℕ) : ℤ) ∧
        Z'.v 28 = ((jf : ℕ) : ℤ) ∧ Z'.v 30 = 1 ∧
        Z'.v 34 = (((jf : ℕ) * (X.KK * X.LL) : ℕ) : ℤ) ∧
        Z'.v 32 = ((base + lens.sum : ℕ) : ℤ) ∧
        (∀ s, s ≠ t → Z'.a s = Z.a s) ∧
        ∀ j k i, flat X j k i < (jf : ℕ) * (X.KK * X.LL) + X.KK * X.LL →
          Z'.a t (flat X j k i) = tg j k i) := by
  obtain ⟨KL, hKL⟩ : ∃ KL, KL = X.KK * X.LL := ⟨_, rfl⟩
  rw [← hKL] at hlen hrd h31 h34 hpd ⊢
  have hJ1 : 1 ≤ X.JJ := by have := jf.2; omega
  have hKLJ : KL ≤ X.JJ * X.KK * X.LL := by
    rw [mul_assoc, ← hKL]; exact Nat.le_mul_of_pos_left _ hJ1
  have hjKL : ((jf : ℕ) + 1) * KL ≤ X.JJ * X.KK * X.LL := by
    rw [mul_assoc, ← hKL]; exact Nat.mul_le_mul_right _ jf.2
  have hKLw : ((KL : ℕ) : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast (show KL < 2 ^ (X.w - 1) by omega)
  let Inv : ℕ → ZS → Prop := fun u Y => VarsOK X Rl 0 Y ∧ Y.e = X.Z0.e ∧ Y.v 31 = ((KL : ℕ) : ℤ) ∧
    Y.v 28 = ((jf : ℕ) : ℤ) ∧ Y.v 30 = 1 ∧ Y.v 34 = (((jf : ℕ) * KL : ℕ) : ℤ) ∧
    Y.v 32 = ((base + (lens.take u).sum : ℕ) : ℤ) ∧
    (∀ s, s ≠ t → Y.a s = Z.a s) ∧
    ∀ j k i, flat X j k i < (jf : ℕ) * KL + u → Y.a t (flat X j k i) = tg j k i
  have H := zfor (E := E) (w := X.w) 35 31 36 37 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (partBody t) KL 38 hKLw Inv
    (by
      rintro k Y x u hx ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      have hne : ∀ y : Fin NV, y.val < 35 → y ≠ x := by
        rcases hx with rfl | rfl | rfl <;> intro y hy h <;> subst h <;> exact absurd hy (by decide)
      have e : ∀ y : Fin NV, y.val < 35 → (Y.setv x u).v y = Y.v y := fun y hy => by
        rw [ZS.setv_v, if_neg (hne y hy)]
      exact ⟨varsOK_of X Rl 0 (fun y hy => e y (by omega)) h1, h2, by rw [e 31 (by decide)]; exact h3,
        by rw [e 28 (by decide)]; exact h4, by rw [e 30 (by decide)]; exact h5,
        by rw [e 34 (by decide)]; exact h6, by rw [e 32 (by decide)]; exact h7, h8, h9⟩)
    (by
      rintro u hu Y ⟨hV, he, h31, h28, h30, h34, h32, hoth, hpd⟩ hu35 h37 h31'
      have hidxN : (jf : ℕ) * KL + u < X.JJ * X.KK * X.LL := by
        have : (jf : ℕ) * KL + u < ((jf : ℕ) + 1) * KL := by rw [Nat.succ_mul]; omega
        omega
      have hidx : Y.v 34 + Y.v 35 = (((jf : ℕ) * KL + u : ℕ) : ℤ) := by
        rw [h34, hu35]; push_cast; ring
      have hul : u < lens.length := by omega
      have hst := List.sum_take_succ lens u hul
      have hgd : lens.getD u 0 = lens[u] := List.getD_eq_getElem _ _ hul
      have hposle : base + (lens.take u).sum + lens.getD u 0 ≤ base + lens.sum := by
        have := sum_take_le' lens (u + 1); omega
      have hrdu := hrd u hu
      have hepos : Y.e (Y.v 32).toNat = ((lens.getD u 0 : ℕ) : ℤ) - 1 := by
        rw [h32, he, Int.toNat_natCast]; linarith
      have hok : zok X.w (partBody t) Y := by
        apply partBody_zok t Y
        · rw [hidx]; positivity
        · rw [hidx]; exact_mod_cast (show (jf : ℕ) * KL + u < 2 ^ (X.w - 1) by omega)
        · rw [hidx, Int.toNat_natCast]; unfold Win; omega
        · rw [h32]; positivity
        · rw [h32]; exact_mod_cast (show base + (lens.take u).sum < 2 ^ (X.w - 1) by omega)
      refine (zsl_runs (partBody t) Y hok ?_).mono (partBody_cost t) (fun _ h => h)
      obtain ⟨pe, p32, pv, pa⟩ := partBody_zsl t Y
      have pv' : ∀ y : Fin NV, y.val < 15 ∨ y = 31 ∨ y = 28 ∨ y = 30 ∨ y = 34 ∨ y = 35 ∨ y = 37 →
          (zsl (partBody t) Y).v y = Y.v y := by
        intro y hy
        apply pv <;> rcases hy with hy | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | decide | exact (low_ne y hy).1 | exact (low_ne y hy).2.1 |
            exact (low_ne y hy).2.2.1 | exact (low_ne y hy).2.2.2.1
      refine ⟨⟨varsOK_of X Rl 0 (fun y hy => pv' y (Or.inl hy)) hV, by rw [pe]; exact he,
        by rw [pv' 31 (by decide)]; exact h31, by rw [pv' 28 (by decide)]; exact h28,
        by rw [pv' 30 (by decide)]; exact h30, by rw [pv' 34 (by decide)]; exact h34, ?_, ?_, ?_⟩,
        pv' 35 (by decide), pv' 31 (by decide), pv' 37 (by decide)⟩
      · rw [p32, hepos, h32, hst, ← hgd]; push_cast; ring
      · intro s hs; funext l; rw [pa, if_neg (fun h => hs h.1), hoth s hs]
      · intro j k i hf
        rw [pa]
        by_cases heq : flat X j k i = (jf : ℕ) * KL + u
        · rw [if_pos ⟨rfl, by rw [hidx, Int.toNat_natCast, heq]⟩, h32]
          rw [flat_eq, ← hKL] at heq
          obtain ⟨hj, hki⟩ := mixed _ _ _ _ KL (by rw [hKL]; exact kl_lt _ _ k i) hu heq
          have hjf : j = jf := Fin.ext hj
          subst hjf
          rw [htg, hki]
        · rw [if_neg (fun h => heq (by
            have h2 := h.2; rw [hidx, Int.toNat_natCast] at h2; exact h2))]
          exact hpd j k i (by omega))
    Z ⟨hV, he, h31, h28, h30, h34, by simpa using h32, fun s _ => rfl, by simpa using hpd⟩ h31
  refine H.mono le_rfl (fun Z' hZ' => ?_)
  obtain ⟨⟨hV, he, h31, h28, h30, h34, h32, hoth, hpd⟩, -⟩ := hZ'
  rw [List.take_of_length_le (by omega)] at h32
  exact ⟨hV, he, h31, h28, h30, h34, h32, hoth, hpd⟩

end inner

section outer
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem wf_ok (hst : X.st = .ok Rl runs dr) :
    Rl.length ≤ X.n ∧ ∀ j, (runs j).1 < 2 * X.Rp := by
  have hwf := X.hwf
  rw [hst] at hwf
  obtain ⟨-, hRl, -, -, hruns, -⟩ := hwf
  refine ⟨?_, fun j => ?_⟩
  · rw [hRl, ← X.hleg.as_length]; exact min_le_right _ _
  · have := hruns j
    simp only [passingAttemptsP, attemptSpaceP, primeSpaceP, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Ico] at this
    exact this.1.1.1.2

noncomputable def rsN (j : ℕ) : ℕ :=
  8 + X.n + Rl.length + (((List.finRange X.JJ).map (runLen X Rl runs dr)).take j).sum

theorem card_bs : X.bs.toFinset.card = X.n := by
  rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]

theorem rsN_eq (j : Fin X.JJ) : rsN X Rl runs dr j = runStart X Rl runs dr j + 1 := by
  unfold rsN runStart; rw [card_bs]; omega

theorem rsN_succ (j : Fin X.JJ) :
    rsN X Rl runs dr ((j : ℕ) + 1) = rsN X Rl runs dr j + runLen X Rl runs dr j := by
  unfold rsN
  rw [List.sum_take_succ _ _ (by simp)]
  simp; omega

def OI (j : ℕ) (Z : ZS) : Prop :=
  VarsOK X Rl 0 Z ∧ Z.e = X.Z0.e ∧ Z.v 31 = ((X.KK * X.LL : ℕ) : ℤ) ∧
    Z.v 32 = ((rsN X Rl runs dr j : ℕ) : ℤ) ∧
    (∀ j' : Fin X.JJ, (j' : ℕ) < j → Z.a aPR j' = (runs j').1) ∧
    (∀ j' k i, flat X j' k i < j * (X.KK * X.LL) →
      Z.a aOFFP (flat X j' k i) = 1 + partStart X Rl runs dr j' k i) ∧
    (∀ j' k i, flat X j' k i < j * (X.KK * X.LL) →
      Z.a aOFFT (flat X j' k i) = 1 + tabStart X Rl runs dr j' k i)

def cRunS : ℕ := 37 + (X.KK * X.LL * (38 + 7) + 12 + (X.KK * X.LL * (38 + 7) + 12))

theorem run_step {E : Env} (hS : X.S.OK) (hst : X.st = .ok Rl runs dr) (j : ℕ) (hj : j < X.JJ)
    (Z : ZS) (hI : OI X Rl runs dr j Z) (h28 : Z.v 28 = j) (h30 : Z.v 30 = 1) :
    ZRuns E X.w runBody Z (cRunS X) (fun Z' => OI X Rl runs dr (j + 1) Z' ∧
      Z'.v 28 = Z.v 28 ∧ Z'.v vJJ = Z.v vJJ ∧ Z'.v 30 = Z.v 30) := by
  obtain ⟨hV, he, h31, h32, hPR, hPP, hPT⟩ := hI
  obtain ⟨hbig, hw16⟩ := big_bound X hS
  have hw0 : 0 < X.w := by omega
  obtain ⟨-, hp⟩ := wf_ok X Rl runs dr hst
  set jf : Fin X.JJ := ⟨j, hj⟩ with hjf
  have hjv : (jf : ℕ) = j := rfl
  have hrs : rsN X Rl runs dr j = runStart X Rl runs dr jf + 1 := rsN_eq X Rl runs dr jf
  have hrl : runLen X Rl runs dr jf = 1 + (plens X runs jf).sum + (tlens X Rl runs dr jf).sum :=
    rfl
  obtain ⟨-, hfitR⟩ := ws_run X Rl runs dr hst jf 0 (by omega)
  have hWgb : X.W ≤ X.gb := by unfold QCtx.gb; omega
  have hWlt : X.W + 1 < 2 ^ (X.w - 1) := by omega
  -- the prime
  have hpw := prime_word X Rl runs dr hst jf
  have hep : Z.e (Z.v 32).toNat = ((runs jf).1 : ℤ) := by
    rw [h32, Int.toNat_natCast, hrs, he, z0e_stored X hw0 _ (by omega), hpw]
    apply toInt_small hw0
    have := hp jf
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show (runs jf).1 < 2 ^ (X.w - 1) by omega)
  have hJw : 100 + 32 * j + 32 ≤ 2 ^ (X.w - 1) := by omega
  have hok : zok X.w runPre Z := by
    apply runPre_zok Z
    · rw [h32]; positivity
    · rw [h32]; exact_mod_cast (show rsN X Rl runs dr j < 2 ^ (X.w - 1) by omega)
    · rw [h28]; positivity
    · rw [h28]; exact_mod_cast (show j < 2 ^ (X.w - 1) by omega)
    · rw [h28, Int.toNat_natCast]; exact hJw
  have hwin : 32 * (X.JJ * X.KK * X.LL) + 200 < 2 ^ (X.w - 1) := by omega
  have hWz : ((X.W : ℕ) : ℤ) + 1 < 2 ^ (X.w - 1) := by exact_mod_cast hWlt
  refine (ZRuns.seq (k2 := X.KK * X.LL * (38 + 7) + 12 + (X.KK * X.LL * (38 + 7) + 12))
    (zsl_runs runPre Z hok (P := fun Y => Y = zsl runPre Z) rfl)
    (fun Z1 hZ1 => ?_)).mono (by unfold cRunS; have := runPre_cost; omega) (fun _ h => h)
  subst hZ1
  obtain ⟨r_e, r32, r34, rv, ra⟩ := runPre_zsl Z
  have hv1 : ∀ y : Fin NV, y.val < 15 ∨ y = 31 ∨ y = 28 ∨ y = 30 → (zsl runPre Z).v y = Z.v y := by
    intro y hy
    apply rv <;> rcases hy with hy | rfl | rfl | rfl <;>
      first | decide | exact (low_ne y hy).2.1 | exact (low_ne y hy).2.2.2.1 |
        exact (low_ne y hy).2.2.1 | exact (low_ne y hy).2.2.2.2.1
  have hrdP : ∀ u < X.KK * X.LL, X.Z0.e (rsN X Rl runs dr j + 1 + ((plens X runs jf).take u).sum)
      + 1 = (((plens X runs jf).getD u 0 : ℕ) : ℤ) := by
    intro u hu
    obtain ⟨hw1, hw2⟩ := part_word X Rl runs dr hst jf u hu
    have hpos := plens_pos X runs jf u hu
    have hpz : (1 : ℤ) ≤ (((plens X runs jf).getD u 0 : ℕ) : ℤ) := by exact_mod_cast hpos
    have hpW : (((plens X runs jf).getD u 0 : ℕ) : ℤ) ≤ ((X.W : ℕ) : ℤ) := by
      exact_mod_cast (show (plens X runs jf).getD u 0 ≤ X.W by omega)
    rw [show rsN X Rl runs dr j + 1 + ((plens X runs jf).take u).sum =
      (runStart X Rl runs dr jf + 1 + ((plens X runs jf).take u).sum) + 1 by omega,
      z0e_stored X hw0 _ (by omega), toInt_small hw0]
    · exact hw1
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hrdT : ∀ u < X.KK * X.LL, X.Z0.e (rsN X Rl runs dr j + 1 + (plens X runs jf).sum +
      ((tlens X Rl runs dr jf).take u).sum) + 1 = (((tlens X Rl runs dr jf).getD u 0 : ℕ) : ℤ) := by
    intro u hu
    obtain ⟨hw1, hw2⟩ := tab_word X Rl runs dr hst jf u hu
    have hpos := tlens_pos X Rl runs dr jf u hu
    have hpz : (1 : ℤ) ≤ (((tlens X Rl runs dr jf).getD u 0 : ℕ) : ℤ) := by exact_mod_cast hpos
    have hpW : (((tlens X Rl runs dr jf).getD u 0 : ℕ) : ℤ) ≤ ((X.W : ℕ) : ℤ) := by
      exact_mod_cast (show (tlens X Rl runs dr jf).getD u 0 ≤ X.W by omega)
    rw [show rsN X Rl runs dr j + 1 + (plens X runs jf).sum + ((tlens X Rl runs dr jf).take u).sum =
      (runStart X Rl runs dr jf + 1 + (plens X runs jf).sum +
        ((tlens X Rl runs dr jf).take u).sum) + 1 by omega,
      z0e_stored X hw0 _ (by omega), toInt_small hw0]
    · exact hw1
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hneP : ¬ (aOFFP = aPR) := by decide
  have hneT : ¬ (aOFFT = aPR) := by decide
  have hpd1 : ∀ j' k i, flat X j' k i < (jf : ℕ) * (X.KK * X.LL) →
      (zsl runPre Z).a aOFFP (flat X j' k i) = ((1 + partStart X Rl runs dr j' k i : ℕ) : ℤ) := by
    intro j' k i hf
    rw [ra, if_neg (fun h => hneP h.1), hPP j' k i hf]; push_cast; ring
  refine ZRuns.seq (inner_runs X Rl aOFFP jf (plens X runs jf) (plens_length X runs jf)
    (rsN X Rl runs dr j + 1) (fun j k i => 1 + partStart X Rl runs dr j k i) hrdP (by omega) hwin
    (fun k i => by show 1 + partStart X Rl runs dr jf k i = _; unfold partStart; omega) (zsl runPre Z)
    (varsOK_of X Rl 0 (fun y hy => hv1 y (Or.inl hy)) hV) (r_e.trans he)
    ((hv1 31 (by decide)).trans h31) ((hv1 28 (by decide)).trans h28)
    ((hv1 30 (by decide)).trans h30) (by rw [r34, h28, h31]; push_cast; ring)
    (by rw [r32, h32]; push_cast; ring) hpd1) (fun Z2 hZ2 => ?_)
  obtain ⟨hV2, he2, h312, h282, h302, h342, h322, hoth2, hpd2⟩ := hZ2
  have hpdT : ∀ j' k i, flat X j' k i < (jf : ℕ) * (X.KK * X.LL) →
      Z2.a aOFFT (flat X j' k i) = ((1 + tabStart X Rl runs dr j' k i : ℕ) : ℤ) := by
    intro j' k i hf
    rw [hoth2 aOFFT (by decide), ra, if_neg (fun h => hneT h.1), hPT j' k i hf]; push_cast; ring
  refine (inner_runs X Rl aOFFT jf (tlens X Rl runs dr jf) (tlens_length X Rl runs dr jf)
    (rsN X Rl runs dr j + 1 + (plens X runs jf).sum) (fun j k i => 1 + tabStart X Rl runs dr j k i)
    hrdT (by omega) hwin (fun k i => by show 1 + tabStart X Rl runs dr jf k i = _; unfold tabStart; omega) Z2 hV2 he2 h312 h282 h302
    h342 h322 hpdT).mono le_rfl (fun Z3 hZ3 => ?_)
  obtain ⟨hV3, he3, h313, h283, h303, h343, h323, hoth3, hpd3⟩ := hZ3
  have hsucc : rsN X Rl runs dr (j + 1) = rsN X Rl runs dr j + runLen X Rl runs dr jf :=
    rsN_succ X Rl runs dr jf
  refine ⟨⟨hV3, he3, h313, by rw [h323, hsucc, hrl]; push_cast; ring, ?_, ?_, ?_⟩,
    by rw [h283, h28], by rw [hV3.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.1], by rw [h303, h30]⟩
  · intro j' hj'
    rw [hoth3 aPR (by decide), hoth2 aPR (by decide), ra, h28, Int.toNat_natCast]
    by_cases hjj : (j' : ℕ) = j
    · rw [if_pos ⟨rfl, hjj⟩, hep]
      have : j' = jf := Fin.ext hjj
      rw [this]
    · rw [if_neg (fun h => hjj h.2)]; exact hPR j' (by omega)
  · intro j' k i hf
    rw [hoth3 aOFFP (by decide), hpd2 j' k i (by rw [Nat.succ_mul] at hf; exact hf)]
    push_cast; ring
  · intro j' k i hf
    rw [hpd3 j' k i (by rw [Nat.succ_mul] at hf; exact hf)]
    push_cast; ring

theorem head1_zsl (Z : ZS) :
    (zsl head1 Z).e = Z.e ∧ (zsl head1 Z).v vJJ = Z.e 3 ∧ (zsl head1 Z).v vKK = Z.e 4 ∧
    (zsl head1 Z).v vLL = Z.e 5 ∧ (zsl head1 Z).v vTT = Z.e 6 ∧ (zsl head1 Z).v vSS = Z.e 7 ∧
    (zsl head1 Z).v 24 = Z.v vN + 2 ∧
    ∀ y : Fin NV, y ≠ 23 → y ≠ 24 → y ≠ vJJ → y ≠ vKK → y ≠ vLL → y ≠ vTT → y ≠ vSS →
      (zsl head1 Z).v y = Z.v y := by
  refine ⟨by simp [head1, seqs, zsl, vN, vW, vQB, vNA, vNB, vNC, vJJ, vKK, vLL, vTT, vSS, vMX, vGB, vUB, vGK], by simp [head1, seqs, zsl, vN, vW, vQB, vNA, vNB, vNC, vJJ, vKK, vLL, vTT, vSS, vMX, vGB, vUB, vGK], by simp [head1, seqs, zsl, vN, vW, vQB, vNA, vNB, vNC, vJJ, vKK, vLL, vTT, vSS, vMX, vGB, vUB, vGK],
    by simp [head1, seqs, zsl, vN, vW, vQB, vNA, vNB, vNC, vJJ, vKK, vLL, vTT, vSS, vMX, vGB, vUB, vGK], by simp [head1, seqs, zsl, vN, vW, vQB, vNA, vNB, vNC, vJJ, vKK, vLL, vTT, vSS, vMX, vGB, vUB, vGK], by simp [head1, seqs, zsl, vN, vW, vQB, vNA, vNB, vNC, vJJ, vKK, vLL, vTT, vSS, vMX, vGB, vUB, vGK],
    by simp [head1, seqs, zsl, vN, vW, vQB, vNA, vNB, vNC, vJJ, vKK, vLL, vTT, vSS, vMX, vGB, vUB, vGK], ?_⟩
  intro y h1 h2 h3 h4 h5 h6 h7
  simp [head1, seqs, zsl, h1, h2, h3, h4, h5, h6, h7]

theorem h3_e (Y : ZS) : (zsl head3 Y).e = Y.e := zsl_e_frame head3 (by decide) Y
theorem h3_gb (Y : ZS) : (zsl head3 Y).v vGB = Y.v vW + 4 + Y.v vNA + Y.v vNB + Y.v vNC := rfl
theorem h3_ub (Y : ZS) :
    (zsl head3 Y).v vUB = (Y.v vNC * Y.v vKK * Y.v vLL + 2) * Y.v vJJ + 5 := rfl
theorem h3_gk (Y : ZS) : (zsl head3 Y).v vGK = 0 := rfl
theorem h3_31 (Y : ZS) : (zsl head3 Y).v 31 = Y.v vKK * Y.v vLL := rfl
theorem h3_32 (Y : ZS) : (zsl head3 Y).v 32 = Y.v vN + Y.v vSS + 8 := rfl
theorem h3_wv : ∀ y : Fin NV, y.val < 12 → head3.wv y = false := by decide
theorem h3_fr (Y : ZS) (y : Fin NV) (hy : y.val < 12) : (zsl head3 Y).v y = Y.v y :=
  zsl_v_frame head3 y (h3_wv y hy) Y

theorem head_zok (S : QSt) {w : ℕ} (Z : ZS) (h8 : (8 : ℤ) < 2 ^ (w - 1)) :
    zok w (headHS S) Z := by
  simp [headHS, head1, head3, seqs, zok, zsl, zok_muls]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem head_runs {E : Env} (hS : X.S.OK) (hst : X.st = .ok Rl runs dr) (Z : ZS) (hZ : Hdr X Z) :
    ZRuns E X.w (headHS X.S) Z (zcost (headHS X.S)) (OI X Rl runs dr 0) := by
  obtain ⟨he, ha, hW, hQB, hNA, hNB, hNC, -, -, -, -, hN⟩ := hZ
  have hmt : modeTag X.st = 2 := by rw [hst]; rfl
  have hN' : Z.v vN = X.n := hN (by rw [hmt]; decide)
  obtain ⟨hbig, hw16⟩ := big_bound X hS
  have hw0 : 0 < X.w := by omega
  obtain ⟨hRl, -⟩ := wf_ok X Rl runs dr hst
  have hws := ws_ok X Rl runs dr hst
  have hW7 : 7 ≤ X.W := by unfold QCtx.W; rw [hws]; simp
  have hWgb : X.W ≤ X.gb := by unfold QCtx.gb; omega
  have hw' : ∀ v : ℕ, v + 1 < 2 ^ (X.w - 1) → |(v : ℤ)| < 2 ^ (X.w - 1) := fun v hv => by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show v < 2 ^ (X.w - 1) by omega)
  have hrd : ∀ a < 7, Z.e (a + 1) = (iv X.w (X.ws.getD a 0)).toInt := fun a ha => by
    rw [he]; exact z0e_stored X hw0 a (by omega)
  have e3 : Z.e 3 = X.JJ := by
    rw [hrd 2 (by omega), hws]; simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
    exact toInt_small hw0 (hw' _ (by omega))
  have e4 : Z.e 4 = X.KK := by
    rw [hrd 3 (by omega), hws]; simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
    exact toInt_small hw0 (hw' _ (by omega))
  have e5 : Z.e 5 = X.LL := by
    rw [hrd 4 (by omega), hws]; simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
    exact toInt_small hw0 (hw' _ (by omega))
  have e6 : Z.e 6 = X.TT := by
    rw [hrd 5 (by omega), hws]; simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
    exact toInt_small hw0 (hw' _ (by omega))
  have e7 : Z.e 7 = Rl.length := by
    rw [hrd 6 (by omega), hws]; simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
    exact toInt_small hw0 (hw' _ (by omega))
  have h8 : (8 : ℤ) < 2 ^ (X.w - 1) := by exact_mod_cast (show 8 < 2 ^ (X.w - 1) by omega)
  refine zsl_runs (headHS X.S) Z (head_zok X.S Z h8) ?_
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := head1_zsl Z
  set Z1 := zsl head1 Z
  set Z2 := zsl (mulsHS X.S.kp) (Z1.setv vMX X.S.H) with hZ2
  have hZ2' : Z2 = (Z1.setv vMX X.S.H).setv vMX (X.S.H * (Z1.v 24) ^ X.S.kp) := by
    rw [hZ2, zsl_muls]; simp [show (24 : Fin NV) ≠ vMX by decide]
  have b : ∀ y : Fin NV, y ≠ vMX → Z2.v y = Z1.v y := fun y hy => by rw [hZ2']; simp [hy]
  have bM : Z2.v vMX = X.S.H * (Z1.v 24) ^ X.S.kp := by rw [hZ2']; simp
  have he2 : Z2.e = Z.e := by rw [hZ2', ZS.setv_e, ZS.setv_e, a1]
  have c1 := h3_e Z2
  have c2 := h3_gb Z2
  have c3 := h3_ub Z2
  have c4 := h3_gk Z2
  have c5 := h3_31 Z2
  have c6 := h3_32 Z2
  have c7 := h3_fr Z2
  have hfull : zsl (headHS X.S) Z = zsl head3 Z2 := rfl
  rw [hfull]
  have k : ∀ y : Fin NV, y.val < 6 → (zsl head3 Z2).v y = Z.v y := by
    intro y hy
    have g4 : y ≠ vMX := by rintro rfl; exact absurd hy (by decide)
    have n23 : y ≠ 23 := by rintro rfl; exact absurd hy (by decide)
    have n24 : y ≠ 24 := by rintro rfl; exact absurd hy (by decide)
    have g5 : y ≠ vJJ := by rintro rfl; exact absurd hy (by decide)
    have g6 : y ≠ vKK := by rintro rfl; exact absurd hy (by decide)
    have g7 : y ≠ vLL := by rintro rfl; exact absurd hy (by decide)
    have g8 : y ≠ vTT := by rintro rfl; exact absurd hy (by decide)
    have g9 : y ≠ vSS := by rintro rfl; exact absurd hy (by decide)
    rw [c7 y (by omega), b y g4, a8 y n23 n24 g5 g6 g7 g8 g9]
  have kJ : (zsl head3 Z2).v vJJ = X.JJ := by
    rw [c7 vJJ (by decide), b vJJ (by decide), a2, e3]
  have kK : (zsl head3 Z2).v vKK = X.KK := by
    rw [c7 vKK (by decide), b vKK (by decide), a3, e4]
  have kL : (zsl head3 Z2).v vLL = X.LL := by
    rw [c7 vLL (by decide), b vLL (by decide), a4, e5]
  have kT : (zsl head3 Z2).v vTT = X.TT := by
    rw [c7 vTT (by decide), b vTT (by decide), a5, e6]
  have kS : (zsl head3 Z2).v vSS = Rl.length := by
    rw [c7 vSS (by decide), b vSS (by decide), a6, e7]
  have kM : (zsl head3 Z2).v vMX = X.Mx := by
    rw [c7 vMX (by decide), bM, a7, hN']
    unfold QCtx.Mx; push_cast; ring
  have z2v : ∀ y : Fin NV, y = vW ∨ y = vNA ∨ y = vNB ∨ y = vNC ∨ y = vN → Z2.v y = Z.v y := by
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
      rw [b _ (by decide), a8 _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
  refine ⟨⟨by rw [k vN (by decide)]; exact hN',
    by rw [k vW (by decide)]; exact hW,
    by rw [k vQB (by decide)]; exact hQB,
    by rw [k vNA (by decide)]; exact hNA,
    by rw [k vNB (by decide)]; exact hNB,
    by rw [k vNC (by decide)]; exact hNC,
    kJ, kK, kL, kT, kS, kM, ?_, ?_, c4⟩, by rw [c1, he2, he], ?_, ?_,
    fun j' hj' => absurd hj' (Nat.not_lt_zero _),
    fun j' k i hf => absurd hf (by simp), fun j' k i hf => absurd hf (by simp)⟩
  · rw [c2, z2v vW (by simp), z2v vNA (by simp), z2v vNB (by simp), z2v vNC (by simp), hW, hNA,
      hNB, hNC]
    unfold QCtx.gb; push_cast; ring
  · rw [c3, z2v vNC (by simp), hNC, b vKK (by decide), b vLL (by decide), b vJJ (by decide),
      a2, a3, a4, e3, e4, e5]
    unfold QCtx.ub; push_cast; ring
  · rw [c5, b vKK (by decide), b vLL (by decide), a3, a4, e4, e5]; push_cast; ring
  · rw [c6, z2v vN (by simp), hN', b vSS (by decide), a6, e7]
    unfold rsN; simp; ring

noncomputable def k0 (S : QSt) : ℕ := zcost (headHS S) + 300

theorem scan_main {E : Env} (hS : X.S.OK) (hst : X.st = .ok Rl runs dr) (Z : ZS) (hZ : Hdr X Z) :
    ZRuns E X.w (scanHS X.S) Z (k0 X.S * shScan X) (Scanned X Rl runs dr) := by
  obtain ⟨hbig, hw16⟩ := big_bound X hS
  have hw0 : 0 < X.w := by omega
  have hJw : ((X.JJ : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    exact_mod_cast (show X.JJ < 2 ^ (X.w - 1) by omega)
  have hcost : zcost (headHS X.S) + (X.JJ * (cRunS X + 7) + 12) ≤ k0 X.S * shScan X := by
    unfold k0 shScan
    have h1 : X.JJ * (cRunS X + 7) = 68 * X.JJ + 90 * (X.JJ * X.KK * X.LL) := by
      unfold cRunS; ring
    have a1 : 300 * (X.JJ * X.KK * X.LL) ≤ (zcost (headHS X.S) + 300) * (X.JJ * X.KK * X.LL) :=
      Nat.mul_le_mul_right _ (by omega)
    have a2 : 300 * X.JJ ≤ (zcost (headHS X.S) + 300) * X.JJ := Nat.mul_le_mul_right _ (by omega)
    have a3 : (zcost (headHS X.S) + 300) * (X.JJ * X.KK * X.LL + X.JJ + 1) =
        (zcost (headHS X.S) + 300) * (X.JJ * X.KK * X.LL) + (zcost (headHS X.S) + 300) * X.JJ +
          (zcost (headHS X.S) + 300) := by ring
    omega
  refine (ZRuns.seq (head_runs X Rl runs dr hS hst Z hZ) (fun Z1 h1 => ?_)).mono hcost
    (fun _ h => h)
  have H := zfor (E := E) (w := X.w) 28 vJJ 29 30 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) runBody X.JJ (cRunS X) hJw (OI X Rl runs dr)
    (by
      rintro k Y x u hx ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have hne : ∀ y : Fin NV, y.val < 28 ∨ y = 31 ∨ y = 32 → y ≠ x := by
        rcases hx with rfl | rfl | rfl <;> intro y hy h <;> subst h <;>
          rcases hy with hy | hy | hy <;> exact absurd hy (by decide)
      have e : ∀ y : Fin NV, y.val < 28 ∨ y = 31 ∨ y = 32 → (Y.setv x u).v y = Y.v y :=
        fun y hy => by rw [ZS.setv_v, if_neg (hne y hy)]
      exact ⟨varsOK_of X Rl 0 (fun y hy => e y (Or.inl (by omega))) h1, h2,
        by rw [e 31 (by decide)]; exact h3, by rw [e 32 (by decide)]; exact h4, h5, h6, h7⟩)
    (fun j hj Y hI h28 h30 _ => run_step X Rl runs dr hS hst j hj Y hI h28 h30)
    Z1 h1 h1.1.2.2.2.2.2.2.1
  refine H.mono le_rfl (fun Z' hZ' => ?_)
  obtain ⟨⟨hV, he, -, -, hPR, hPP, hPT⟩, -⟩ := hZ'
  have hlt : ∀ (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL), flat X j k i < X.JJ * (X.KK * X.LL) := by
    intro j k i
    rw [flat_eq]
    have h1 := kl_lt X.KK X.LL k i
    have h2 : ((j : ℕ) + 1) * (X.KK * X.LL) ≤ X.JJ * (X.KK * X.LL) := Nat.mul_le_mul_right _ j.2
    rw [Nat.succ_mul] at h2; omega
  refine ⟨hV, fun k _ _ => by rw [he], fun k m hk => ?_, fun j => hPR j j.2,
    fun j k i => ⟨hPP j k i (hlt j k i), hPT j k i (hlt j k i)⟩⟩
  rw [he]; exact z0e_fresh X hw0 _ (by unfold QCtx.cell; omega)

end outer

end RS3_QR2

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ Z : ZS, Hdr X Z → ZRuns E X.w ph Z (k₀ * shScan X) (Scanned X Rl runs dr) := by
  refine ⟨RS3_QR2.scanHS S, (RS3_QR2.scanHS_free S).1, (RS3_QR2.scanHS_free S).2, RS3_QR2.k0 S, ?_⟩
  intro X hXS E Rl runs dr hst Z hZ
  subst hXS
  exact RS3_QR2.scan_main X Rl runs dr hS hst Z hZ

