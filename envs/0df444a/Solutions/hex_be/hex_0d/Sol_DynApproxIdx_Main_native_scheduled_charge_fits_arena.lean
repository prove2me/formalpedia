-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_charge_fits_arena
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:07:44.333981+00:00
-- url     : https://prove2.me/submissions/f1385ac4-6447-4594-a06c-06cb66f67c4e

import Definitions.hex_fa.hex_0a.Def_DynApproxIdx_Main_NativeScheduledChargeFitsArena

set_option maxHeartbeats 3000000

open DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.NativeNumericBatch DynApproxIdx.Main.NativeScheduledChargeFitsArena

theorem solution : DynApproxIdx.Main.NativeScheduledChargeFitsArena.Spec := by
  intro b s power H baseCount rawOld rawNew hs hbase hraw hH hp
  let A := b+16
  let M := baseCount + H*(rawOld+2*H+2) + rawOld+rawNew+4*H+4
  have hAall : ∀ b : ℕ, b+16 ≤ 2^(b+4) := by
    intro b
    induction b with
    | zero => norm_num
    | succ b ih =>
      have hmul : b+17 ≤ 2*(b+16) := by omega
      calc
        b+1+16 = b+17 := by omega
        _ ≤ 2*(b+16) := hmul
        _ ≤ 2*(2^(b+4)) := Nat.mul_le_mul_left 2 ih
        _ = 2^(b+5) := by
          rw [show b+5=(b+4)+1 by omega, Nat.pow_succ]
          ring
  have hA : A ≤ 2^(b+4) := by simpa [A] using hAall b
  have hApos : 1 ≤ A := by dsimp [A]; omega
  have hspos : 1 ≤ s := by omega
  have hHbound : H ≤ 6*A*s := by dsimp [A]; omega
  have hM : M+3 ≤ 131*A^2*s^2 := by
    have hrawOld : rawOld ≤ 1 := by omega
    have hrawSum : rawOld+rawNew ≤ 1 := hraw
    have hHsq : H^2 ≤ (6*A*s)^2 := Nat.pow_le_pow_left hHbound 2
    have hterm : H*(rawOld+2*H+2) ≤ 2*H^2+3*H := by
      calc
        H*(rawOld+2*H+2) ≤ H*(2*H+3) := Nat.mul_le_mul_left H (by omega)
        _ = 2*H^2+3*H := by ring
    have hAs : A*s ≤ A^2*s^2 := by
      have hA2 : A ≤ A^2 := by nlinarith [hApos]
      have hs2 : s ≤ s^2 := by nlinarith [hspos]
      exact Nat.mul_le_mul hA2 hs2
    have hK : 1 ≤ A^2*s^2 := by nlinarith [hApos, hspos]
    have hsK : s ≤ A^2*s^2 := by nlinarith [hK, hspos]
    have hbnd : baseCount ≤ 8*A^2*s^2 := by
      calc
        baseCount ≤ 8*s := hbase
        _ ≤ 8*(A^2*s^2) := Nat.mul_le_mul_left 8 hsK
        _ = 8*A^2*s^2 := by ring
    have ht : H*(rawOld+2*H+2) ≤ 90*A^2*s^2 := by
      calc
        H*(rawOld+2*H+2) ≤ 2*H^2+3*H := hterm
        _ ≤ 72*A^2*s^2+18*A*s := by nlinarith [hHsq, hHbound]
        _ ≤ 90*A^2*s^2 := by nlinarith [hAs]
    have hfour : 4*H ≤ 24*A^2*s^2 := by
      calc
        4*H ≤ 4*(6*A*s) := Nat.mul_le_mul_left 4 hHbound
        _ = 24*(A*s) := by ring
        _ ≤ 24*(A^2*s^2) := Nat.mul_le_mul_left 24 hAs
        _ = 24*A^2*s^2 := by ring
    have hraw7 : rawOld+rawNew+7 ≤ 8*(A^2*s^2) := by omega
    have hleft : baseCount + H*(rawOld+2*H+2) ≤ 98*(A^2*s^2) := by
      calc
        baseCount + H*(rawOld+2*H+2) ≤ 8*(A^2*s^2)+90*(A^2*s^2) :=
          Nat.add_le_add (by simpa [Nat.mul_assoc] using hbnd) (by simpa [Nat.mul_assoc] using ht)
        _ = 98*(A^2*s^2) := by ring
    have hright : rawOld+rawNew+4*H+7 ≤ 32*(A^2*s^2) := by
      calc
        rawOld+rawNew+4*H+7 = (rawOld+rawNew+7)+4*H := by omega
        _ ≤ 8*(A^2*s^2)+24*(A^2*s^2) :=
          Nat.add_le_add hraw7 (by simpa [Nat.mul_assoc] using hfour)
        _ = 32*(A^2*s^2) := by ring
    have hsum : baseCount + H*(rawOld+2*H+2) + rawOld+rawNew+4*H+7 ≤
        130*(A^2*s^2) := by
      calc
        _ = (baseCount+H*(rawOld+2*H+2))+(rawOld+rawNew+4*H+7) := by omega
        _ ≤ 98*(A^2*s^2)+32*(A^2*s^2) := Nat.add_le_add hleft hright
        _ = 130*(A^2*s^2) := by ring
    have hcoeff : 130*(A^2*s^2) ≤ 131*(A^2*s^2) :=
      Nat.mul_le_mul_right _ (by norm_num)
    have hm' := hsum.trans hcoeff
    change baseCount + H*(rawOld+2*H+2) + rawOld+rawNew+4*H+4+3 ≤ 131*A^2*s^2
    calc
      baseCount + H*(rawOld+2*H+2) + rawOld+rawNew+4*H+4+3 ≤
          baseCount + H*(rawOld+2*H+2) + rawOld+rawNew+4*H+7 := by omega
      _ ≤ 131*(A^2*s^2) := hm'
      _ = 131*A^2*s^2 := by ring
  have hZ : H*(rawOld+rawNew+4*H+4) ≤ 180*A^2*s^2 := by
    have hrawSum : rawOld+rawNew ≤ 1 := hraw
    have hHsq : H^2 ≤ (6*A*s)^2 := Nat.pow_le_pow_left hHbound 2
    have hterm : H*(rawOld+rawNew+4*H+4) ≤ 4*H^2+5*H := by
      calc
        H*(rawOld+rawNew+4*H+4) ≤ H*(4*H+5) := Nat.mul_le_mul_left H (by omega)
        _ = 4*H^2+5*H := by ring
    have hAs : A*s ≤ A^2*s^2 := by
      have hA2 : A ≤ A^2 := by nlinarith [hApos]
      have hs2 : s ≤ s^2 := by nlinarith [hspos]
      exact Nat.mul_le_mul hA2 hs2
    calc
      H*(rawOld+rawNew+4*H+4) ≤ 4*H^2+5*H := hterm
      _ ≤ 144*A^2*s^2+30*A*s := by nlinarith [hHsq, hHbound]
      _ ≤ 180*A^2*s^2 := by nlinarith [hAs]
  have hlog : logBound M ≤ M+3 := by
    unfold logBound
    have := Nat.log_le_self 2 (M+2)
    omega
  have hcharge : wordCharge M ≤ 1120*(M+3)^2 := by
    unfold wordCharge
    exact Nat.mul_le_mul_left 1120 (Nat.pow_le_pow_left hlog 2)
  have hproduct : wordCharge M*(H*(rawOld+rawNew+4*H+4)) ≤
      3500000000*A^6*s^6 := by
    calc
      wordCharge M*(H*(rawOld+rawNew+4*H+4)) ≤
          (1120*(M+3)^2)*(180*A^2*s^2) := Nat.mul_le_mul hcharge hZ
      _ ≤ (1120*(131*A^2*s^2)^2)*(180*A^2*s^2) := by
        exact Nat.mul_le_mul_right (180*A^2*s^2)
          (Nat.mul_le_mul_left 1120 (Nat.pow_le_pow_left hM 2))
      _ ≤ 3500000000*A^6*s^6 := by norm_num <;> ring_nf <;> omega
  have hA5 : A^5 ≤ 2^(5*b+20) := by
    calc
      A^5 ≤ (2^(b+4))^5 := Nat.pow_le_pow_left hA 5
      _ = 2^(5*b+20) := by
        rw [← Nat.pow_mul]
        congr 1 <;> omega
  have hs5 : s^5 ≤ (s+3)^5 := Nat.pow_le_pow_left (by omega) 5
  have hpowExp : 5*b+25 ≤ power := by omega
  have hrem : 5*b+95 ≤ power-5 := by omega
  have hfive : 2^(5*b+20) ≤ 5^(5*b+20) := Nat.pow_le_pow_left (by omega) (5*b+20)
  have hconst : 3500000000 ≤ 4080*5^75 := by norm_num
  have hpowRem : 5^(5*b+95) ≤ (s+3)^(power-5) := by
    have hbase : 5^(5*b+95) ≤ (s+3)^(5*b+95) := Nat.pow_le_pow_left (by omega) (5*b+95)
    exact hbase.trans (Nat.pow_le_pow_right (by omega) hrem)
  have hdom : 3500000000*A^5*s^5 ≤ 4080*(s+3)^power := by
    have hfactor : 3500000000*2^(5*b+20)*(s+3)^5 ≤ 4080*(s+3)^power := by
      have hcoeff : 3500000000*2^(5*b+20) ≤
          4080*(s+3)^(power-5) := by
        calc
          3500000000*2^(5*b+20) ≤ 3500000000*5^(5*b+20) := Nat.mul_le_mul_left _ hfive
          _ ≤ (4080*5^75)*5^(5*b+20) := Nat.mul_le_mul_right _ hconst
          _ = 4080*(5^75*5^(5*b+20)) := by ring
          _ = 4080*5^(5*b+95) := by rw [← Nat.pow_add]; congr 2 <;> omega
          _ ≤ 4080*(s+3)^(power-5) := Nat.mul_le_mul_left 4080 hpowRem
      calc
        3500000000*2^(5*b+20)*(s+3)^5 ≤
            (4080*(s+3)^(power-5))*(s+3)^5 :=
              Nat.mul_le_mul_right _ hcoeff
        _ = 4080*((s+3)^(power-5)*(s+3)^5) := by ring
        _ = 4080*(s+3)^((power-5)+5) := by rw [← Nat.pow_add]
        _ = 4080*(s+3)^power := by rw [Nat.sub_add_cancel (by omega : 5 ≤ power)]
    calc
      3500000000*A^5*s^5 = 3500000000*(A^5*s^5) := by ring
      _ ≤ 3500000000*(2^(5*b+20)*(s+3)^5) := Nat.mul_le_mul_left 3500000000 (Nat.mul_le_mul hA5 hs5)
      _ = 3500000000*2^(5*b+20)*(s+3)^5 := by ring
      _ ≤ 4080*(s+3)^power := hfactor
  have hmain : 3500000000*A^6*s^6 ≤ 4080*A*s*(s+3)^power := by
    calc
      3500000000*A^6*s^6 = (A*s)*(3500000000*A^5*s^5) := by ring
      _ ≤ (A*s)*(4080*(s+3)^power) := Nat.mul_le_mul_left _ hdom
      _ = 4080*A*s*(s+3)^power := by ring
  change wordCharge M*(H*(rawOld+rawNew+4*H+4)) ≤
    68*((256+60*(b+16)*s)*(s+3)^power)
  have hbaseCoeff : 4080*A*s ≤ 68*(256+60*A*s) := by
    calc
      4080*A*s = 68*(60*A*s) := by ring
      _ ≤ 68*(256+60*A*s) := Nat.mul_le_mul_left 68 (by omega)
  have hbaseU : 4080*A*s*(s+3)^power ≤
      68*((256+60*A*s)*(s+3)^power) := by
    calc
      4080*A*s*(s+3)^power ≤ 68*(256+60*A*s)*(s+3)^power :=
        Nat.mul_le_mul_right _ (by simpa [Nat.mul_assoc] using hbaseCoeff)
      _ = 68*((256+60*A*s)*(s+3)^power) := by ring
  have hfinish := hproduct.trans (hmain.trans hbaseU)
  simpa [A, DynApproxIdx.Main.FixedScaleController.arenaSize] using hfinish

