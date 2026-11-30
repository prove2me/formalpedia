-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.ph_maps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:15.679049+00:00
-- url     : https://prove2.me/submissions/e723cde9-5162-4b42-b65b-2bd909fdb295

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
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace RS3_QR2

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR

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

theorem cell_inj (X : QCtx) (k k' m m' : ℕ) (hk : k < X.ub) (hk' : k' < X.ub)
    (h : X.cell k m = X.cell k' m') : k = k' ∧ m = m' := by
  unfold QCtx.cell at h
  have := mixed m m' k k' X.ub hk hk' (by rw [mul_comm m, mul_comm m']; omega)
  exact ⟨this.2, this.1⟩

theorem ub_ge (X : QCtx) : 5 ≤ X.ub := by unfold QCtx.ub; omega

/-! ### Code -/

def cBody : HS := seqs [.setc 29 8, .add 30 29 vN, .add 30 30 23, .eget 31 30, .add 30 29 26,
  .eget 32 30, .add 33 31 32, .add 33 33 vMX, .add 33 33 vMX, .mul 33 33 vUB, .add 33 33 vGB,
  .setc 34 1, .eset 33 34]

def tBody (reg : ℤ) : HS := seqs [.add 30 35 23, .eget 31 30, .add 33 31 vMX, .mul 33 33 vUB,
  .add 33 33 vGB, .setc 34 reg, .add 33 33 34, .setc 34 1, .eset 33 34]

def ansBody : HS := seqs [.setc 29 1, .aset aANS 23 29]

def mapsHS : HS := seqs [forLoop 23 vSS 24 25 (forLoop 26 vN 27 28 cBody), .setc 29 3,
  .add 35 vQB 29, forLoop 23 vNA 24 25 (tBody ((1 : ℕ) : ℤ)), .add 35 35 vNA,
  forLoop 23 vNB 24 25 (tBody ((2 : ℕ) : ℤ)), forLoop 23 vNC 24 25 ansBody, .setc vGK 4]

theorem mapsHS_free : mapsHS.CoinFree ∧ mapsHS.EvalFree := by
  refine ⟨?_, ?_⟩ <;>
  simp [mapsHS, cBody, tBody, ansBody, forLoop, seqs, HS.CoinFree, HS.EvalFree]

theorem cBody_cost : zcost cBody ≤ 60 := by decide
theorem tBody_cost1 : zcost (tBody 1) ≤ 60 := by decide
theorem tBody_cost2 : zcost (tBody 2) ≤ 60 := by decide
theorem ansBody_cost : zcost ansBody ≤ 40 := by decide

/-- The C⋆ address computed by `cBody`. -/
def addrC (Z : ZS) : ℤ :=
  (Z.e (8 + Z.v vN + Z.v 23).toNat + Z.e (8 + Z.v 26).toNat + Z.v vMX + Z.v vMX) * Z.v vUB + Z.v vGB

theorem cBody_e (Z : ZS) : (zsl cBody Z).e = Function.update Z.e (addrC Z).toNat 1 := rfl
theorem cBody_wv : ∀ y : Fin NV, y.val < 29 → cBody.wv y = false := by decide
theorem cBody_wa : ∀ t : Fin NA, cBody.wa t = false := by decide
theorem cBody_zok {w : ℕ} (Z : ZS) (h1 : 0 ≤ 8 + Z.v vN + Z.v 23)
    (h2 : 8 + Z.v vN + Z.v 23 < 2 ^ (w - 1)) (h3 : 0 ≤ 8 + Z.v 26) (h4 : 8 + Z.v 26 < 2 ^ (w - 1))
    (h5 : 0 ≤ addrC Z) (h6 : addrC Z < 2 ^ (w - 1)) : zok w cBody Z :=
  ⟨trivial, trivial, trivial, ⟨h1, h2⟩, trivial, ⟨h3, h4⟩, trivial, trivial, trivial, trivial,
    trivial, trivial, ⟨h5, h6⟩, trivial⟩

def addrT (reg : ℤ) (Z : ZS) : ℤ :=
  (Z.e (Z.v 35 + Z.v 23).toNat + Z.v vMX) * Z.v vUB + Z.v vGB + reg

theorem tBody_e (reg : ℤ) (Z : ZS) :
    (zsl (tBody reg) Z).e = Function.update Z.e (addrT reg Z).toNat 1 := rfl
theorem tBody_wv (reg : ℤ) : ∀ y : Fin NV, y.val < 30 ∨ y = 35 → (tBody reg).wv y = false := by
  intro y hy
  have : ∀ y : Fin NV, y.val < 30 ∨ y = 35 → (tBody 0).wv y = false := by decide
  exact this y hy
theorem tBody_wa (reg : ℤ) : ∀ t : Fin NA, (tBody reg).wa t = false := by
  have : ∀ t : Fin NA, (tBody 0).wa t = false := by decide
  exact this
theorem tBody_zok {w : ℕ} (reg : ℤ) (Z : ZS) (h1 : 0 ≤ Z.v 35 + Z.v 23)
    (h2 : Z.v 35 + Z.v 23 < 2 ^ (w - 1)) (h5 : 0 ≤ addrT reg Z) (h6 : addrT reg Z < 2 ^ (w - 1)) :
    zok w (tBody reg) Z :=
  ⟨trivial, ⟨h1, h2⟩, trivial, trivial, trivial, trivial, trivial, trivial, ⟨h5, h6⟩, trivial⟩

theorem ansBody_eq (Z : ZS) : zsl ansBody Z = (Z.setv 29 1).seta aANS (Z.v 23).toNat 1 := rfl

/-! ### Pure facts -/

section pure
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem bsort_len : (Bsort X).length = X.n := by
  unfold Bsort; rw [Finset.length_sort, List.toFinset_card_of_nodup X.hleg.bs_nodup,
    X.hleg.bs_length]

theorem ws_prefix (hst : X.st = .ok Rl runs dr) : ∃ rest : List ℤ,
    X.ws = [2, (X.as.length : ℤ), (X.JJ : ℤ), (X.KK : ℤ), (X.LL : ℤ), (X.TT : ℤ),
      (Rl.length : ℤ)] ++ (Bsort X ++ (Rl ++ rest)) := by
  unfold QCtx.ws
  rw [hst]
  simp only [RecoveryStorage3SUM.Variant.storedWords, List.append_assoc]
  exact ⟨_, rfl⟩

theorem W_ge (hst : X.st = .ok Rl runs dr) : 7 + X.n + Rl.length ≤ X.W := by
  obtain ⟨rest, h⟩ := ws_prefix X Rl runs dr hst
  unfold QCtx.W; rw [h]; simp [bsort_len]; omega

theorem mx_cast : ((X.Mx : ℕ) : ℤ) = (X.H : ℤ) * ((X.n : ℤ) + 2) ^ X.kp := by
  unfold QCtx.Mx; push_cast; ring

theorem bnd_as (x : ℤ) (hx : x ∈ X.as) : |x| ≤ X.Mx := by
  have := X.hleg.as_bounded x hx; unfold PolyBounded at this; rw [mx_cast]; exact this

theorem bnd_bs (x : ℤ) (hx : x ∈ X.bs) : |x| ≤ X.Mx := by
  have := X.hleg.bs_bounded x hx; unfold PolyBounded at this; rw [mx_cast]; exact this

theorem getD_mem' (l : List ℤ) (t : ℕ) (ht : t < l.length) : l.getD t 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht

theorem bnd_B (u : ℕ) (hu : u < X.n) : |(Bsort X).getD u 0| ≤ X.Mx := by
  apply bnd_bs
  have h := getD_mem' (Bsort X) u (by rw [bsort_len]; exact hu)
  unfold Bsort at h; rw [Finset.mem_sort, List.mem_toFinset] at h; exact h

theorem bnd_R (hst : X.st = .ok Rl runs dr) (t : ℕ) (ht : t < Rl.length) : |Rl.getD t 0| ≤ X.Mx := by
  have hwf := X.hwf
  rw [hst] at hwf
  exact bnd_as X _ (hwf.2.2.2.1 _ (getD_mem' Rl t ht))

theorem bnd_A' (t : ℕ) (ht : t < X.as'.length) : |X.as'.getD t 0| ≤ X.Mx :=
  bnd_as X _ (X.hq.as'_subset _ (getD_mem' _ t ht))

theorem bnd_B' (t : ℕ) (ht : t < X.bs'.length) : |X.bs'.getD t 0| ≤ X.Mx :=
  bnd_bs X _ (X.hq.bs'_subset _ (getD_mem' _ t ht))

theorem mx_lt (hS : X.S.OK) : (X.Mx : ℤ) * 4 + 1 < 2 ^ (X.w - 1) := by
  obtain ⟨hb, -⟩ := big_bound X hS
  have : X.Mx * 4 + 1 ≤ X.ub * (4 * X.Mx + 1) := by
    have := ub_ge X; nlinarith
  exact_mod_cast (show X.Mx * 4 + 1 < 2 ^ (X.w - 1) by omega)

theorem read_B (hS : X.S.OK) (hst : X.st = .ok Rl runs dr) (u : ℕ) (hu : u < X.n) :
    X.Z0.e (8 + u) = (Bsort X).getD u 0 := by
  obtain ⟨hb, hw16⟩ := big_bound X hS
  have hW := W_ge X Rl runs dr hst
  obtain ⟨rest, h⟩ := ws_prefix X Rl runs dr hst
  rw [show 8 + u = (7 + u) + 1 by omega, z0e_stored X (by omega) _ (by omega), h,
    List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp [bsort_len]; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 7 + u - 7 = u by omega]
  apply toInt_small (by omega)
  have := bnd_B X u hu; have := mx_lt X hS; linarith

theorem read_R (hS : X.S.OK) (hst : X.st = .ok Rl runs dr) (t : ℕ) (ht : t < Rl.length) :
    X.Z0.e (8 + X.n + t) = Rl.getD t 0 := by
  obtain ⟨hb, hw16⟩ := big_bound X hS
  have hW := W_ge X Rl runs dr hst
  obtain ⟨rest, h⟩ := ws_prefix X Rl runs dr hst
  rw [show 8 + X.n + t = (7 + X.n + t) + 1 by omega, z0e_stored X (by omega) _ (by omega), h,
    List.getD_append_right _ _ _ _ (by simp; omega),
    List.getD_append_right _ _ _ _ (by simp [bsort_len]; omega), List.getD_append _ _ _ _
      (by simp [bsort_len]; omega)]
  simp only [List.length_cons, List.length_nil, bsort_len]
  rw [show 7 + X.n + t - 7 - X.n = t by omega]
  apply toInt_small (by omega)
  have := bnd_R X Rl runs dr hst t ht; have := mx_lt X hS; linarith

theorem read_A' (hS : X.S.OK) (t : ℕ) (ht : t < X.as'.length) :
    X.Z0.e (X.W + 4 + t) = X.as'.getD t 0 := by
  obtain ⟨hb, hw16⟩ := big_bound X hS
  rw [show X.W + 4 + t = X.W + 1 + (3 + t) by omega, z0e_query X (by omega)]
  have : X.qi.getD (3 + t) 0 = X.as'.getD t 0 := by
    unfold QCtx.qi queryInput
    rw [show 3 + t = t + 1 + 1 + 1 by omega]
    simp only [List.getD_cons_succ, List.append_assoc]
    rw [List.getD_append _ _ _ _ ht]
  rw [this]
  apply toInt_small (by omega)
  have := bnd_A' X t ht; have := mx_lt X hS; linarith

theorem read_B' (hS : X.S.OK) (t : ℕ) (ht : t < X.bs'.length) :
    X.Z0.e (X.W + 4 + X.as'.length + t) = X.bs'.getD t 0 := by
  obtain ⟨hb, hw16⟩ := big_bound X hS
  rw [show X.W + 4 + X.as'.length + t = X.W + 1 + (3 + X.as'.length + t) by omega,
    z0e_query X (by omega)]
  have : X.qi.getD (3 + X.as'.length + t) 0 = X.bs'.getD t 0 := by
    unfold QCtx.qi queryInput
    rw [show 3 + X.as'.length + t = X.as'.length + t + 1 + 1 + 1 by omega]
    simp only [List.getD_cons_succ, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    congr 1; omega
  rw [this]
  apply toInt_small (by omega)
  have := bnd_B' X t ht; have := mx_lt X hS; linarith

theorem cell_toNat (k : ℕ) (v : ℤ) (hv : 0 ≤ v) :
    (v * (X.ub : ℤ) + (X.gb : ℤ) + (k : ℤ)).toNat = X.cell k v.toNat := by
  unfold QCtx.cell
  have : v * (X.ub : ℤ) + (X.gb : ℤ) + (k : ℤ) = ((X.gb + k + X.ub * v.toNat : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg hv]; ring
  rw [this, Int.toNat_natCast]

theorem cell_lt (hS : X.S.OK) (k : ℕ) (hk : k ≤ 2) (m : ℕ) (hm : m ≤ 4 * X.Mx) :
    X.cell k m < 2 ^ (X.w - 1) := by
  obtain ⟨hb, -⟩ := big_bound X hS
  have h5 := ub_ge X
  unfold QCtx.cell
  have : X.ub * m ≤ X.ub * (4 * X.Mx) := Nat.mul_le_mul_left _ hm
  have : X.ub * (4 * X.Mx + 1) = X.ub * (4 * X.Mx) + X.ub := by ring
  omega

end pure

/-! ### Address predicates -/

section preds
variable (X : QCtx) (Rl : List ℤ)
open Classical

def QC (m x : ℕ) : Prop := ∃ t' u', t' * X.n + u' < m ∧ u' < X.n ∧
  x = X.cell 0 (Rl.getD t' 0 + (Bsort X).getD u' 0 + 2 * X.Mx).toNat

def QT (reg : ℕ) (vals : List ℤ) (m x : ℕ) : Prop :=
  ∃ t' < m, x = X.cell reg (vals.getD t' 0 + X.Mx).toNat

theorem QC_succ (t u : ℕ) (hu : u < X.n) (x : ℕ) :
    QC X Rl (t * X.n + u + 1) x ↔ QC X Rl (t * X.n + u) x ∨
      x = X.cell 0 (Rl.getD t 0 + (Bsort X).getD u 0 + 2 * X.Mx).toNat := by
  constructor
  · rintro ⟨t', u', h1, h2, h3⟩
    by_cases h : t' * X.n + u' = t * X.n + u
    · obtain ⟨rfl, rfl⟩ := mixed _ _ _ _ _ h2 hu h
      exact Or.inr h3
    · exact Or.inl ⟨t', u', by omega, h2, h3⟩
  · rintro (⟨t', u', h1, h2, h3⟩ | h)
    · exact ⟨t', u', by omega, h2, h3⟩
    · exact ⟨t, u, by omega, hu, h⟩

theorem QT_succ (reg : ℕ) (vals : List ℤ) (t x : ℕ) :
    QT X reg vals (t + 1) x ↔ QT X reg vals t x ∨ x = X.cell reg (vals.getD t 0 + X.Mx).toNat := by
  constructor
  · rintro ⟨t', h1, h2⟩
    by_cases h : t' = t
    · subst h; exact Or.inr h2
    · exact Or.inl ⟨t', by omega, h2⟩
  · rintro (⟨t', h1, h2⟩ | h)
    · exact ⟨t', by omega, h2⟩
    · exact ⟨t, by omega, h⟩

theorem QC_ge (m x : ℕ) (h : QC X Rl m x) : X.gb ≤ x := by
  obtain ⟨_, _, _, _, rfl⟩ := h; unfold QCtx.cell; omega

theorem QT_ge (reg : ℕ) (vals : List ℤ) (m x : ℕ) (h : QT X reg vals m x) : X.gb ≤ x := by
  obtain ⟨_, _, rfl⟩ := h; unfold QCtx.cell; omega

theorem mem_upd (P P' : ℕ → Prop) [DecidablePred P] [DecidablePred P'] (E0 e : ℕ → ℤ) (A : ℕ) (he : ∀ x, e x = if P x then 1 else E0 x)
    (hP : ∀ x, P' x ↔ P x ∨ x = A) (x : ℕ) :
    Function.update e A 1 x = if P' x then 1 else E0 x := by
  rw [Function.update_apply]
  by_cases hx : x = A
  · rw [if_pos hx, if_pos ((hP x).2 (Or.inr hx))]
  · rw [if_neg hx, he x]
    by_cases hp : P x
    · rw [if_pos hp, if_pos ((hP x).2 (Or.inl hp))]
    · rw [if_neg hp, if_neg (fun h => ((hP x).1 h).elim hp hx)]

end preds

theorem tBody_cost (reg : ℕ) (h : reg ≤ 2) : zcost (tBody (reg : ℤ)) ≤ 60 := by
  interval_cases reg <;> decide

/-! ### Loops -/

section loops
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)
open Classical

theorem c_inner {E : Env} (hS : X.S.OK) (hst : X.st = .ok Rl runs dr) (E0 : ℕ → ℤ)
    (hE0 : ∀ k, 1 ≤ k → k < X.gb → E0 k = X.Z0.e k) (A0 : Fin NA → ℕ → ℤ) (t : ℕ)
    (ht : t < Rl.length) (Z : ZS) (hV : VarsOK X Rl 0 Z) (ha : Z.a = A0)
    (hm : ∀ x, Z.e x = if QC X Rl (t * X.n) x then 1 else E0 x) (h23 : Z.v 23 = t)
    (h25 : Z.v 25 = 1) :
    ZRuns E X.w (forLoop 26 vN 27 28 cBody) Z (X.n * (60 + 7) + 12) (fun Z' =>
      VarsOK X Rl 0 Z' ∧ Z'.a = A0 ∧
      (∀ x, Z'.e x = if QC X Rl ((t + 1) * X.n) x then 1 else E0 x) ∧ Z'.v 23 = t ∧
        Z'.v 25 = 1) := by
  obtain ⟨hb, hw16⟩ := big_bound X hS
  have hw0 : 0 < X.w := by omega
  have hWg := W_ge X Rl runs dr hst
  have hgb : X.W + 4 ≤ X.gb := by unfold QCtx.gb; omega
  have hnw : ((X.n : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    exact_mod_cast (show X.n < 2 ^ (X.w - 1) by omega)
  let Inv : ℕ → ZS → Prop := fun u Y => VarsOK X Rl 0 Y ∧ Y.a = A0 ∧
    (∀ x, Y.e x = if QC X Rl (t * X.n + u) x then 1 else E0 x) ∧ Y.v 23 = t ∧ Y.v 25 = 1
  have H := zfor (E := E) (w := X.w) 26 vN 27 28 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) cBody X.n 60 hnw Inv
    (by
      rintro k Y x u hx ⟨h1, h2, h3, h4, h5⟩
      have hne : ∀ y : Fin NV, y.val < 26 → y ≠ x := by
        rcases hx with rfl | rfl | rfl <;> intro y hy h <;> subst h <;> exact absurd hy (by decide)
      have e : ∀ y : Fin NV, y.val < 26 → (Y.setv x u).v y = Y.v y := fun y hy => by
        rw [ZS.setv_v, if_neg (hne y hy)]
      exact ⟨varsOK_of X Rl 0 (fun y hy => e y (by omega)) h1, h2, h3,
        by rw [e 23 (by decide)]; exact h4, by rw [e 25 (by decide)]; exact h5⟩)
    (by
      rintro u hu Y ⟨hV, ha, hm, h23, h25⟩ h26 h28 hN
      obtain ⟨hvN, -, -, -, -, -, -, -, -, -, -, hvMX, hvGB, hvUB, -⟩ := id hV
      have hr : Y.e (8 + Y.v vN + Y.v 23).toNat = Rl.getD t 0 := by
        rw [hvN, h23, show (8 + (X.n : ℤ) + (t : ℤ)).toNat = 8 + X.n + t by omega, hm,
          if_neg (fun h => absurd (QC_ge X Rl _ _ h) (by omega)), hE0 _ (by omega) (by omega),
          read_R X Rl runs dr hS hst t ht]
      have hbv : Y.e (8 + Y.v 26).toNat = (Bsort X).getD u 0 := by
        rw [h26, show (8 + (u : ℤ)).toNat = 8 + u by omega, hm,
          if_neg (fun h => absurd (QC_ge X Rl _ _ h) (by omega)), hE0 _ (by omega) (by omega),
          read_B X Rl runs dr hS hst u hu]
      have hR := bnd_R X Rl runs dr hst t ht
      have hB := bnd_B X u hu
      obtain ⟨v, hv⟩ : ∃ v, v = Rl.getD t 0 + (Bsort X).getD u 0 + 2 * X.Mx := ⟨_, rfl⟩
      have hv0 : 0 ≤ v := by rw [abs_le] at hR hB; omega
      have hv4 : v ≤ 4 * X.Mx := by rw [abs_le] at hR hB; omega
      have haddr : addrC Y = v * X.ub + X.gb + ((0 : ℕ) : ℤ) := by
        unfold addrC; rw [hr, hbv, hvMX, hvUB, hvGB, hv]; push_cast; ring
      have hcell : (v * X.ub + X.gb + ((0 : ℕ) : ℤ) : ℤ) = ((X.cell 0 v.toNat : ℕ) : ℤ) := by
        unfold QCtx.cell; push_cast; rw [Int.toNat_of_nonneg hv0]; ring
      have hA : (addrC Y).toNat = X.cell 0 v.toNat := by rw [haddr, hcell, Int.toNat_natCast]
      have hclt := cell_lt X hS 0 (by omega) v.toNat (by omega)
      have hok : zok X.w cBody Y := by
        apply cBody_zok Y
        · rw [hvN, h23]; positivity
        · rw [hvN, h23]; exact_mod_cast (show 8 + X.n + t < 2 ^ (X.w - 1) by omega)
        · rw [h26]; positivity
        · rw [h26]; exact_mod_cast (show 8 + u < 2 ^ (X.w - 1) by omega)
        · rw [haddr, hcell]; positivity
        · rw [haddr, hcell]; exact_mod_cast hclt
      refine (zsl_runs cBody Y hok ?_).mono cBody_cost (fun _ h => h)
      have fv : ∀ y : Fin NV, y.val < 29 → (zsl cBody Y).v y = Y.v y :=
        fun y hy => zsl_v_frame cBody y (cBody_wv y hy) Y
      have fa : (zsl cBody Y).a = Y.a := by funext s; exact zsl_a_frame cBody s (cBody_wa s) Y
      refine ⟨⟨varsOK_of X Rl 0 (fun y hy => fv y (by omega)) hV, by rw [fa]; exact ha, ?_,
        by rw [fv 23 (by decide)]; exact h23, by rw [fv 25 (by decide)]; exact h25⟩,
        fv 26 (by decide), fv vN (by decide), fv 28 (by decide)⟩
      intro x
      rw [cBody_e, hA]
      have hv' : v = Rl.getD t 0 + (Bsort X).getD u 0 + 2 * X.Mx := hv
      exact mem_upd (QC X Rl (t * X.n + u)) (QC X Rl (t * X.n + (u + 1))) E0 Y.e _ hm
        (fun x => by rw [← add_assoc, hv']; exact QC_succ X Rl t u hu x) x)
    Z ⟨hV, ha, by simpa using hm, h23, h25⟩ hV.1
  refine H.mono le_rfl (fun Z' hZ' => ?_)
  obtain ⟨⟨hV', ha', hm', h23', h25'⟩, -⟩ := hZ'
  exact ⟨hV', ha', fun x => by rw [hm' x, Nat.succ_mul], h23', h25'⟩

theorem c_outer {E : Env} (hS : X.S.OK) (hst : X.st = .ok Rl runs dr) (E0 : ℕ → ℤ)
    (hE0 : ∀ k, 1 ≤ k → k < X.gb → E0 k = X.Z0.e k) (A0 : Fin NA → ℕ → ℤ)
    (Z : ZS) (hV : VarsOK X Rl 0 Z) (ha : Z.a = A0) (hm : Z.e = E0) :
    ZRuns E X.w (forLoop 23 vSS 24 25 (forLoop 26 vN 27 28 cBody)) Z
      (Rl.length * (X.n * (60 + 7) + 12 + 7) + 12) (fun Z' =>
      VarsOK X Rl 0 Z' ∧ Z'.a = A0 ∧
      (∀ x, Z'.e x = if QC X Rl (Rl.length * X.n) x then 1 else E0 x)) := by
  obtain ⟨hb, hw16⟩ := big_bound X hS
  have hWg := W_ge X Rl runs dr hst
  have hRw : ((Rl.length : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    exact_mod_cast (show Rl.length < 2 ^ (X.w - 1) by unfold QCtx.gb at hb; omega)
  let Inv : ℕ → ZS → Prop := fun t Y => VarsOK X Rl 0 Y ∧ Y.a = A0 ∧
    (∀ x, Y.e x = if QC X Rl (t * X.n) x then 1 else E0 x)
  have H := zfor (E := E) (w := X.w) 23 vSS 24 25 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (forLoop 26 vN 27 28 cBody) Rl.length (X.n * (60 + 7) + 12) hRw Inv
    (by
      rintro k Y x u hx ⟨h1, h2, h3⟩
      have hne : ∀ y : Fin NV, y.val < 23 → y ≠ x := by
        rcases hx with rfl | rfl | rfl <;> intro y hy h <;> subst h <;> exact absurd hy (by decide)
      exact ⟨varsOK_of X Rl 0 (fun y hy => by rw [ZS.setv_v, if_neg (hne y (by omega))]) h1, h2, h3⟩)
    (by
      rintro t ht Y ⟨hV, ha, hm⟩ h23 h25 hS'
      refine (c_inner X Rl runs dr hS hst E0 hE0 A0 t ht Y hV ha hm h23 h25).mono le_rfl ?_
      rintro Z' ⟨h1, h2, h3, h4, h5⟩
      refine ⟨⟨h1, h2, h3⟩, by rw [h4, h23], ?_, by rw [h5, h25]⟩
      rw [h1.2.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.2.1])
    Z ⟨hV, ha, fun x => by simp [QC, hm]⟩ hV.2.2.2.2.2.2.2.2.2.2.1
  exact H.mono le_rfl (fun Z' hZ' => hZ'.1)

theorem t_loop {E : Env} (hS : X.S.OK) (E0 : ℕ → ℤ) (A0 : Fin NA → ℕ → ℤ) (reg : ℕ)
    (hreg : reg ≤ 2) (cntv : Fin NV) (hc : cntv = vNA ∨ cntv = vNB) (vals : List ℤ) (base : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ x, P x → X.gb ≤ x)
    (hrd : ∀ t < vals.length, E0 (base + t) = vals.getD t 0)
    (hbd : ∀ t < vals.length, |vals.getD t 0| ≤ X.Mx) (hbase : base + vals.length ≤ X.gb)
    (Z : ZS) (hV : VarsOK X Rl 0 Z) (ha : Z.a = A0) (hm : ∀ x, Z.e x = if P x then 1 else E0 x)
    (h35 : Z.v 35 = base) (hcnt : Z.v cntv = vals.length) :
    ZRuns E X.w (forLoop 23 cntv 24 25 (tBody (reg : ℤ))) Z (vals.length * (60 + 7) + 12)
      (fun Z' => VarsOK X Rl 0 Z' ∧ Z'.a = A0 ∧
        (∀ x, Z'.e x = if P x ∨ QT X reg vals vals.length x then 1 else E0 x) ∧
        Z'.v 35 = base) := by
  obtain ⟨hb, hw16⟩ := big_bound X hS
  have hlw : ((vals.length : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    exact_mod_cast (show vals.length < 2 ^ (X.w - 1) by omega)
  have hc1 : (23 : Fin NV) ≠ cntv := by rcases hc with rfl | rfl <;> decide
  have hc2 : cntv ≠ 24 := by rcases hc with rfl | rfl <;> decide
  have hc3 : cntv ≠ 25 := by rcases hc with rfl | rfl <;> decide
  let Inv : ℕ → ZS → Prop := fun t Y => VarsOK X Rl 0 Y ∧ Y.a = A0 ∧
    (∀ x, Y.e x = if P x ∨ QT X reg vals t x then 1 else E0 x) ∧ Y.v 35 = base
  have H := zfor (E := E) (w := X.w) 23 cntv 24 25 hc1 (by decide) (by decide) hc2 hc3 (by decide)
    (tBody (reg : ℤ)) vals.length 60 hlw Inv
    (by
      rintro k Y x u hx ⟨h1, h2, h3, h4⟩
      have hne : ∀ y : Fin NV, y.val < 23 ∨ y = 35 → y ≠ x := by
        rcases hx with rfl | rfl | rfl <;> intro y hy h <;> subst h <;>
          rcases hy with hy | hy <;> exact absurd hy (by decide)
      exact ⟨varsOK_of X Rl 0 (fun y hy => by rw [ZS.setv_v, if_neg (hne y (by omega))]) h1, h2,
        h3, by rw [ZS.setv_v, if_neg (hne 35 (by decide))]; exact h4⟩)
    (by
      rintro t ht Y ⟨hV, ha, hm, h35⟩ h23 h25 hN
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvMX, hvGB, hvUB, -⟩ := id hV
      have hr : Y.e (Y.v 35 + Y.v 23).toNat = vals.getD t 0 := by
        rw [h35, h23, show ((base : ℤ) + (t : ℤ)).toNat = base + t by omega, hm,
          if_neg (fun h => h.elim (fun h => absurd (hP _ h) (by omega))
            (fun h => absurd (QT_ge X _ _ _ _ h) (by omega))), hrd t ht]
      have hB := hbd t ht
      obtain ⟨v, hv⟩ : ∃ v, v = vals.getD t 0 + X.Mx := ⟨_, rfl⟩
      have hv0 : 0 ≤ v := by rw [abs_le] at hB; omega
      have hv4 : v ≤ 4 * X.Mx := by rw [abs_le] at hB; omega
      have haddr : addrT (reg : ℤ) Y = v * X.ub + X.gb + (reg : ℤ) := by
        unfold addrT; rw [hr, hvMX, hvUB, hvGB, hv]
      have hcell : (v * X.ub + X.gb + (reg : ℤ) : ℤ) = ((X.cell reg v.toNat : ℕ) : ℤ) := by
        unfold QCtx.cell; push_cast; rw [Int.toNat_of_nonneg hv0]; ring
      have hA : (addrT (reg : ℤ) Y).toNat = X.cell reg v.toNat := by
        rw [haddr, hcell, Int.toNat_natCast]
      have hclt := cell_lt X hS reg hreg v.toNat (by omega)
      have hok : zok X.w (tBody (reg : ℤ)) Y := by
        apply tBody_zok _ Y
        · rw [h35, h23]; positivity
        · rw [h35, h23]; exact_mod_cast (show base + t < 2 ^ (X.w - 1) by omega)
        · rw [haddr, hcell]; positivity
        · rw [haddr, hcell]; exact_mod_cast hclt
      refine (zsl_runs _ Y hok ?_).mono (tBody_cost reg hreg) (fun _ h => h)
      have fv : ∀ y : Fin NV, y.val < 30 ∨ y = 35 → (zsl (tBody (reg : ℤ)) Y).v y = Y.v y :=
        fun y hy => zsl_v_frame _ y (tBody_wv _ y hy) Y
      have fa : (zsl (tBody (reg : ℤ)) Y).a = Y.a := by
        funext s; exact zsl_a_frame _ s (tBody_wa _ s) Y
      have hcl : cntv.val < 30 := by rcases hc with rfl | rfl <;> decide
      refine ⟨⟨varsOK_of X Rl 0 (fun y hy => fv y (by omega)) hV, by rw [fa]; exact ha, ?_,
        by rw [fv 35 (by decide)]; exact h35⟩,
        fv 23 (by decide), fv cntv (Or.inl hcl), fv 25 (by decide)⟩
      intro x
      rw [tBody_e, hA]
      exact mem_upd (fun x => P x ∨ QT X reg vals t x) (fun x => P x ∨ QT X reg vals (t + 1) x)
        E0 Y.e _ hm (fun x => by rw [QT_succ, hv]; tauto) x)
    Z ⟨hV, ha, fun x => by
      rw [hm x]; congr 1; apply propext; simp [QT], h35⟩ hcnt
  refine H.mono le_rfl (fun Z' hZ' => hZ'.1)

theorem ans_loop {E : Env} (hS : X.S.OK) (e1 : ℕ → ℤ) (A0 : Fin NA → ℕ → ℤ) (Z : ZS)
    (hV : VarsOK X Rl 0 Z) (he : Z.e = e1) (ha : ∀ s, s ≠ aANS → Z.a s = A0 s) :
    ZRuns E X.w (forLoop 23 vNC 24 25 ansBody) Z (X.cs.length * (40 + 7) + 12)
      (fun Z' => VarsOK X Rl 0 Z' ∧ Z'.e = e1 ∧ (∀ s, s ≠ aANS → Z'.a s = A0 s) ∧
        ∀ i < X.cs.length, Z'.a aANS i = 1) := by
  obtain ⟨hb, hw16⟩ := big_bound X hS
  have hcw : ((X.cs.length : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    exact_mod_cast (show X.cs.length < 2 ^ (X.w - 1) by omega)
  let Inv : ℕ → ZS → Prop := fun t Y => VarsOK X Rl 0 Y ∧ Y.e = e1 ∧
    (∀ s, s ≠ aANS → Y.a s = A0 s) ∧ ∀ i < t, Y.a aANS i = 1
  have H := zfor (E := E) (w := X.w) 23 vNC 24 25 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ansBody X.cs.length 40 hcw Inv
    (by
      rintro k Y x u hx ⟨h1, h2, h3, h4⟩
      have hne : ∀ y : Fin NV, y.val < 23 → y ≠ x := by
        rcases hx with rfl | rfl | rfl <;> intro y hy h <;> subst h <;> exact absurd hy (by decide)
      exact ⟨varsOK_of X Rl 0 (fun y hy => by rw [ZS.setv_v, if_neg (hne y (by omega))]) h1, h2,
        h3, h4⟩)
    (by
      rintro t ht Y ⟨hV, he, ha, hans⟩ h23 h25 hN
      have hok : zok X.w ansBody Y := by
        refine ⟨trivial, ⟨?_, ?_, ?_⟩, trivial⟩
        · show 0 ≤ Y.v 23; rw [h23]; positivity
        · show Y.v 23 < 2 ^ (X.w - 1); rw [h23]
          exact_mod_cast (show t < 2 ^ (X.w - 1) by omega)
        · show Win X.w (Y.v 23).toNat; rw [h23, Int.toNat_natCast]; unfold Win; omega
      refine (zsl_runs ansBody Y hok ?_).mono ansBody_cost (fun _ h => h)
      rw [ansBody_eq]
      have fv : ∀ y : Fin NV, y ≠ 29 → ((Y.setv 29 1).seta aANS (Y.v 23).toNat 1).v y = Y.v y :=
        fun y hy => by simp [hy]
      refine ⟨⟨varsOK_of X Rl 0 (fun y hy => fv y (by rintro rfl; exact absurd hy (by decide))) hV,
        by simp [he], fun s hs => ?_, fun i hi => ?_⟩, fv 23 (by decide), fv vNC (by decide),
        fv 25 (by decide)⟩
      · funext l; simp [hs, ha s hs]
      · simp only [ZS.seta_a, ZS.setv_a, h23, Int.toNat_natCast, true_and]
        by_cases hit : i = t
        · rw [if_pos hit]
        · rw [if_neg hit]; exact hans i (by omega))
    Z ⟨hV, he, ha, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ hV.2.2.2.2.2.1
  exact H.mono le_rfl (fun Z' hZ' => hZ'.1)

end loops

/-! ### Final assembly -/

section final
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)
open Classical

theorem zskip' {E : Env} {w : ℕ} {Z : ZS} {P : ZS → Prop} (h : P Z) : ZRuns E w .skip Z 0 P :=
  fun _ => Runs.done ⟨rfl, Z, rfl, h⟩

theorem ite_ne (c : Prop) [Decidable c] : ((if c then (1 : ℤ) else 0) ≠ 0) ↔ c := by
  split_ifs <;> simp_all

theorem qt_not (reg : ℕ) (vals : List ℤ) (m k M : ℕ) (hk : k < X.ub) (hreg : reg < X.ub)
    (hne : k ≠ reg) : ¬ QT X reg vals m (X.cell k M) := by
  rintro ⟨t, _, h⟩; exact hne (cell_inj X k reg M _ hk hreg h).1

theorem qc_not (m k M : ℕ) (hk : k < X.ub) (hne : k ≠ 0) : ¬ QC X Rl m (X.cell k M) := by
  rintro ⟨_, _, _, _, h⟩; exact hne (cell_inj X k 0 M _ hk (by have := ub_ge X; omega) h).1

theorem qc_iff (hst : X.st = .ok Rl runs dr) (v : ℤ) (hv : |v| ≤ 2 * X.Mx) :
    QC X Rl (Rl.length * X.n) (X.cell 0 (v + 2 * X.Mx).toNat) ↔
      v ∈ markedSet Rl.toFinset X.bs.toFinset := by
  have hub := ub_ge X
  simp only [markedSet, Finset.mem_image, Finset.mem_product, List.mem_toFinset, Prod.exists]
  constructor
  · rintro ⟨t', u', h1, h2, h3⟩
    have ht' : t' < Rl.length := by
      by_contra h
      have := Nat.mul_le_mul_right X.n (not_lt.mp h); omega
    obtain ⟨-, hM⟩ := cell_inj X 0 0 _ _ (by omega) (by omega) h3
    have hR := bnd_R X Rl runs dr hst t' ht'
    have hB := bnd_B X u' h2
    refine ⟨Rl.getD t' 0, (Bsort X).getD u' 0, ⟨getD_mem' _ _ ht', ?_⟩, ?_⟩
    · have h := getD_mem' (Bsort X) u' (by rw [bsort_len]; exact h2)
      unfold Bsort at h; rw [Finset.mem_sort, List.mem_toFinset] at h; exact h
    · rw [abs_le] at hv hR hB; omega
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp ha
    have hbs : b ∈ Bsort X := by unfold Bsort; rw [Finset.mem_sort, List.mem_toFinset]; exact hb
    obtain ⟨u', hu', rfl⟩ := List.mem_iff_getElem.mp hbs
    have hu'' : u' < X.n := by rw [bsort_len] at hu'; exact hu'
    refine ⟨t', u', ?_, hu'', ?_⟩
    · have : (t' + 1) * X.n ≤ Rl.length * X.n := Nat.mul_le_mul_right _ ht'
      rw [Nat.succ_mul] at this; omega
    · rw [List.getD_eq_getElem _ _ ht', List.getD_eq_getElem _ _ hu']

theorem qt_iff (reg : ℕ) (hreg : reg < X.ub) (vals : List ℤ)
    (hb : ∀ t < vals.length, |vals.getD t 0| ≤ X.Mx) (v : ℤ) (hv : |v| ≤ X.Mx) :
    QT X reg vals vals.length (X.cell reg (v + X.Mx).toNat) ↔ v ∈ vals.toFinset := by
  rw [List.mem_toFinset]
  constructor
  · rintro ⟨t', ht', h⟩
    obtain ⟨-, hM⟩ := cell_inj X reg reg _ _ hreg hreg h
    have := hb t' ht'
    rw [abs_le] at hv this
    have hvt : v = vals.getD t' 0 := by omega
    rw [hvt]; exact getD_mem' _ _ ht'
  · intro hm
    obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨t', ht', by rw [List.getD_eq_getElem _ _ ht']⟩

theorem maps_main {E : Env} (hS : X.S.OK) (hst : X.st = .ok Rl runs dr) (Zs : ZS)
    (hZ : Scanned X Rl runs dr Zs) :
    ZRuns E X.w mapsHS Zs (200 * shMaps X) (RunInv X Rl runs dr 0) := by
  obtain ⟨hV, hlow, hfresh, hPR, hOFF⟩ := hZ
  obtain ⟨hb, hw16⟩ := big_bound X hS
  have hWg := W_ge X Rl runs dr hst
  have hgb : X.gb = X.W + 4 + X.as'.length + X.bs'.length + X.cs.length := rfl
  have hub := ub_ge X
  have hRs : Rl.length = X.cfg.s X.as.length := by
    have hwf := X.hwf; rw [hst] at hwf; exact hwf.2.1
  have hRn' : Rl.length ≤ X.n := by
    have h1 : X.cfg.s X.as.length ≤ X.as.length := min_le_right _ _
    have h2 := X.hleg.as_length
    omega
  have hRn : Rl.length ≤ Rl.length * X.n := by
    rcases Nat.eq_zero_or_pos X.n with h | h
    · have : Rl.length = 0 := by omega
      simp [this]
    · exact Nat.le_mul_of_pos_right _ h
  have hc3 : zcost (HS.setc 29 3) ≤ 12 := by decide
  have hc4 : zcost (HS.setc vGK 4) ≤ 12 := by decide
  have hcost : Rl.length * (X.n * (60 + 7) + 12 + 7) + 12 + (zcost (HS.setc 29 3) +
      (zcost (HS.add 35 vQB 29) + (X.as'.length * (60 + 7) + 12 + (zcost (HS.add 35 35 vNA) +
      (X.bs'.length * (60 + 7) + 12 + (X.cs.length * (40 + 7) + 12 +
      (zcost (HS.setc vGK 4) + 0))))))) ≤ 200 * shMaps X := by
    unfold shMaps
    rw [← hRs]
    have e1 : Rl.length * (X.n * (60 + 7) + 12 + 7) = 67 * (Rl.length * X.n) + 19 * Rl.length := by
      ring
    have e2 : zcost (HS.add 35 vQB 29) = 1 := rfl
    have e3 : zcost (HS.add 35 35 vNA) = 1 := rfl
    omega
  refine ZRuns.mono ?_ hcost (fun _ h => h)
  unfold mapsHS
  simp only [seqs]
  refine ZRuns.seq (c_outer X Rl runs dr hS hst Zs.e hlow Zs.a Zs hV rfl rfl) (fun Z1 h1 => ?_)
  obtain ⟨hV1, ha1, hm1⟩ := h1
  refine ZRuns.seq (zsl_runs (.setc 29 3) Z1 trivial (P := fun Y => Y = Z1.setv 29 3) rfl)
    (fun Z2 h2 => ?_)
  subst h2
  refine ZRuns.seq (zsl_runs (.add 35 vQB 29) _ trivial
    (P := fun Y => Y = (Z1.setv 29 3).setv 35 (Z1.v vQB + 3)) rfl) (fun Z3 h3 => ?_)
  subst h3
  have f3 : ∀ y : Fin NV, y.val < 15 → ((Z1.setv 29 3).setv 35 (Z1.v vQB + 3)).v y = Z1.v y := by
    intro y hy
    have a1 : y ≠ 35 := by rintro rfl; exact absurd hy (by decide)
    have a2 : y ≠ 29 := by rintro rfl; exact absurd hy (by decide)
    simp [a1, a2]
  have hV3 := varsOK_of X Rl 0 f3 hV1
  have hQB : Z1.v vQB = (X.W : ℤ) + 1 := hV1.2.2.1
  refine ZRuns.seq (t_loop X Rl hS Zs.e Zs.a 1 (by norm_num) vNA (Or.inl rfl) X.as' (X.W + 4)
    (QC X Rl (Rl.length * X.n)) (QC_ge X Rl _)
    (fun t ht => by rw [hlow _ (by omega) (by omega)]; exact read_A' X hS t ht)
    (bnd_A' X) (by omega) _ hV3 ha1 hm1 (by simp [hQB]; ring)
    hV3.2.2.2.1) (fun Z4 h4 => ?_)
  obtain ⟨hV4, ha4, hm4, h354⟩ := h4
  refine ZRuns.seq (zsl_runs (.add 35 35 vNA) Z4 trivial
    (P := fun Y => Y = Z4.setv 35 (Z4.v 35 + Z4.v vNA)) rfl) (fun Z5 h5 => ?_)
  subst h5
  have f5 : ∀ y : Fin NV, y.val < 15 → (Z4.setv 35 (Z4.v 35 + Z4.v vNA)).v y = Z4.v y := by
    intro y hy
    have a1 : y ≠ 35 := by rintro rfl; exact absurd hy (by decide)
    simp [a1]
  have hV5 := varsOK_of X Rl 0 f5 hV4
  refine ZRuns.seq (t_loop X Rl hS Zs.e Zs.a 2 (by norm_num) vNB (Or.inr rfl) X.bs'
    (X.W + 4 + X.as'.length)
    (fun x => QC X Rl (Rl.length * X.n) x ∨ QT X 1 X.as' X.as'.length x)
    (fun x h => h.elim (QC_ge X Rl _ x) (QT_ge X _ _ _ x))
    (fun t ht => by rw [hlow _ (by omega) (by omega)]; exact read_B' X hS t ht)
    (bnd_B' X) (by omega) _ hV5 ha4 hm4
    (by simp [h354, hV4.2.2.2.1]) hV5.2.2.2.2.1) (fun Z6 h6 => ?_)
  obtain ⟨hV6, ha6, hm6, -⟩ := h6
  refine ZRuns.seq (ans_loop X Rl hS Z6.e Zs.a Z6 hV6 rfl (fun s _ => by rw [ha6]))
    (fun Z7 h7 => ?_)
  obtain ⟨hV7, he7, ha7, hans7⟩ := h7
  refine ZRuns.seq (zsl_runs (.setc vGK 4) Z7 trivial (P := fun Y => Y = Z7.setv vGK 4) rfl)
    (fun Z8 h8 => ?_)
  subst h8
  refine zskip' ?_
  have hgr : X.gRun 0 = 4 := by unfold QCtx.gRun; simp
  have hmem := fun x => (show (Z7.setv vGK 4).e x = Z6.e x by rw [ZS.setv_e, he7]).trans (hm6 x)
  have ha8 : ∀ s, s ≠ aANS → (Z7.setv vGK 4).a s = Zs.a s := ha7
  have hw0 : 0 < X.w := by omega
  unfold RunInv
  rw [hgr]
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, -⟩ := hV7
  have fv : ∀ y : Fin NV, y ≠ vGK → (Z7.setv vGK 4).v y = Z7.v y := fun y hy => by simp [hy]
  refine ⟨⟨by rw [fv _ (by decide)]; exact g1, by rw [fv _ (by decide)]; exact g2,
    by rw [fv _ (by decide)]; exact g3, by rw [fv _ (by decide)]; exact g4,
    by rw [fv _ (by decide)]; exact g5, by rw [fv _ (by decide)]; exact g6,
    by rw [fv _ (by decide)]; exact g7, by rw [fv _ (by decide)]; exact g8,
    by rw [fv _ (by decide)]; exact g9, by rw [fv _ (by decide)]; exact g10,
    by rw [fv _ (by decide)]; exact g11, by rw [fv _ (by decide)]; exact g12,
    by rw [fv _ (by decide)]; exact g13, by rw [fv _ (by decide)]; exact g14,
    by simp⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, ?_, ?_⟩
  · intro k hk1 hk2
    rw [hmem, if_neg, hlow k hk1 hk2]
    rintro ((h | h) | h)
    · exact absurd (QC_ge X Rl _ _ h) (by omega)
    · exact absurd (QT_ge X _ _ _ _ h) (by omega)
    · exact absurd (QT_ge X _ _ _ _ h) (by omega)
  · intro j; rw [ha8 aPR (by decide)]; exact hPR j
  · intro j k i; rw [ha8 aOFFP (by decide), ha8 aOFFT (by decide)]; exact hOFF j k i
  · intro v hv
    rw [hmem, hfresh 0 _ (by omega)]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ((h | h) | h)
      · exact (qc_iff X Rl runs dr hst v hv).mp h
      · exact absurd h (qt_not X 1 _ _ 0 _ (by omega) (by omega) (by omega))
      · exact absurd h (qt_not X 2 _ _ 0 _ (by omega) (by omega) (by omega))
    · intro h; exact Or.inl (Or.inl ((qc_iff X Rl runs dr hst v hv).mpr h))
  · intro v hv
    rw [hmem, hfresh 1 _ (by omega)]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ((h | h) | h)
      · exact absurd h (qc_not X Rl _ 1 _ (by omega) (by omega))
      · exact (qt_iff X 1 (by omega) X.as' (bnd_A' X) v hv).mp h
      · exact absurd h (qt_not X 2 _ _ 1 _ (by omega) (by omega) (by omega))
    · intro h; exact Or.inl (Or.inr ((qt_iff X 1 (by omega) X.as' (bnd_A' X) v hv).mpr h))
  · intro v hv
    rw [hmem, hfresh 2 _ (by omega)]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ((h | h) | h)
      · exact absurd h (qc_not X Rl _ 2 _ (by omega) (by omega))
      · exact absurd h (qt_not X 1 _ _ 2 _ (by omega) (by omega) (by omega))
      · exact (qt_iff X 2 (by omega) X.bs' (bnd_B' X) v hv).mp h
    · intro h; exact Or.inr ((qt_iff X 2 (by omega) X.bs' (bnd_B' X) v hv).mpr h)
  · intro k hk4 hk m
    rw [hmem, hfresh k m hk, if_neg]
    rintro ((h | h) | h)
    · exact qc_not X Rl _ k _ hk (by omega) h
    · exact qt_not X 1 _ _ k _ hk (by omega) (by omega) h
    · exact qt_not X 2 _ _ k _ hk (by omega) (by omega) h
  · intro m
    rw [hmem, hfresh 3 m (by omega), if_neg]
    · simp
    rintro ((h | h) | h)
    · exact qc_not X Rl _ 3 _ (by omega) (by omega) h
    · exact qt_not X 1 _ _ 3 _ (by omega) (by omega) (by omega) h
    · exact qt_not X 2 _ _ 3 _ (by omega) (by omega) (by omega) h
  · intro i hi
    rw [if_pos (fun j' h => absurd h (Nat.not_lt_zero _))]
    exact hans7 i hi

end final

end RS3_QR2

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ Z : ZS, Scanned X Rl runs dr Z → ZRuns E X.w ph Z (k₀ * shMaps X) (RunInv X Rl runs dr 0) := by
  refine ⟨RS3_QR2.mapsHS, RS3_QR2.mapsHS_free.1, RS3_QR2.mapsHS_free.2, 200, ?_⟩
  intro X hXS E Rl runs dr hst Z hZ
  subst hXS
  exact RS3_QR2.maps_main X Rl runs dr hS hst Z hZ
