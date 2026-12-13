-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_single_charge_bound
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T09:29:43.600373+00:00
-- url     : https://prove2.me/submissions/af607722-ea5a-4bf4-b266-b15695484f17

import Definitions.hex_44.hex_c3.Def_DynApproxIdx_Main_NativeScheduledSingleChargeBound
import Theorems.hex_be.hex_0d.Thm_DynApproxIdx_Main_native_scheduled_charge_fits_arena

set_option maxHeartbeats 5000000

open DynApproxIdx.Main FixedScaleController NativeNumericBatch NativeScheduledSingleChargeBound

theorem solution : NativeScheduledSingleChargeBound.Spec := by
  intro b s power H baseCount rawOld rawNew j N n hs hbase hraw hH hp hj hN hn
  let M := baseCount + H*(rawOld+2*H+2) + rawOld+rawNew+4*H+4
  have hscale := native_scheduled_charge_fits_arena b s power H baseCount rawOld rawNew
    hs hbase hraw hH hp
  have hscale' : wordCharge M*(H*(rawOld+rawNew+4*H+4)) ≤
      68*arenaSize b power s := by simpa [M] using hscale
  by_cases hlarge : 36 ≤ H
  · have hcharge : wordCharge N ≤ wordCharge M := by
      unfold wordCharge
      apply Nat.mul_le_mul_left 1120
      have hlog : logBound N ≤ logBound M := by
        unfold logBound
        exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      exact Nat.pow_le_pow_left hlog 2
    have hn' : n ≤ 2*H+3 := by omega
    have hcoeff : 68*n ≤ H*(rawOld+rawNew+4*H+4) := by
      have hterm : 4*H+4 ≤ rawOld+rawNew+4*H+4 := by omega
      have hquad : 68*(2*H+3) ≤ 4*H^2+4*H := by nlinarith
      calc
        68*n ≤ 68*(2*H+3) := Nat.mul_le_mul_left 68 hn'
        _ ≤ 4*H^2+4*H := hquad
        _ = H*(4*H+4) := by ring
        _ ≤ H*(rawOld+rawNew+4*H+4) := Nat.mul_le_mul_left H hterm
    have hprod : 68*(wordCharge N*n) ≤
        wordCharge M*(H*(rawOld+rawNew+4*H+4)) := by
      calc
        68*(wordCharge N*n) = wordCharge N*(68*n) := by ring
        _ ≤ wordCharge M*(H*(rawOld+rawNew+4*H+4)) :=
          Nat.mul_le_mul hcharge hcoeff
    have hlast : 68*(wordCharge N*n) ≤ 68*arenaSize b power s := hprod.trans hscale'
    exact (Nat.le_of_mul_le_mul_left hlast) (by norm_num)
  · have hsmall : H ≤ 35 := by omega
    have hrawOld : rawOld ≤ 1 := by omega
    have hrawNew : rawNew ≤ 1 := by omega
    have hHfactor : rawOld+2*H+2 ≤ 73 := by omega
    have hHterm : H*(rawOld+2*H+2) ≤ 2555 := by
      calc
        H*(rawOld+2*H+2) ≤ 35*73 := Nat.mul_le_mul hsmall hHfactor
        _ = 2555 := by norm_num
    have hcountM : M+3 ≤ 8*s+2703 := by
      dsimp [M]
      have hbase' : baseCount ≤ 8*s := hbase
      omega
    have hcountM' : M+3 ≤ 1000*(s+3) := by omega
    have hNlog : logBound N ≤ 1000*(s+3) := by
      unfold logBound
      have hself := Nat.log_le_self 2 (N+2)
      omega
    have hword : wordCharge N ≤ 1120*(1000*(s+3))^2 := by
      unfold wordCharge
      apply Nat.mul_le_mul_left 1120
      exact Nat.pow_le_pow_left hNlog 2
    have hn' : n ≤ 73 := by omega
    have hcharge : wordCharge N*n ≤ 81760000000*(s+3)^2 := by
      calc
        wordCharge N*n ≤ (1120*(1000*(s+3))^2)*73 :=
          Nat.mul_le_mul hword hn'
        _ = 81760000000*(s+3)^2 := by norm_num <;> ring
    have hcoeff : 81760000000 ≤ 5^16 := by norm_num
    have hpowbase : 5^16 ≤ (s+3)^16 := Nat.pow_le_pow_left (by omega) 16
    have hexp : 18 ≤ power := by omega
    have hpow : (s+3)^18 ≤ (s+3)^power := Nat.pow_le_pow_right (by omega) hexp
    have hU : (s+3)^power ≤ arenaSize b power s := by
      simp [FixedScaleController.arenaSize]
      omega
    calc
      wordCharge N*n ≤ 81760000000*(s+3)^2 := hcharge
      _ ≤ 5^16*(s+3)^2 := Nat.mul_le_mul_right _ hcoeff
      _ ≤ (s+3)^18 := by
        rw [show (s+3)^18=(s+3)^16*(s+3)^2 by rw [← Nat.pow_add]]
        exact Nat.mul_le_mul_right _ hpowbase
      _ ≤ (s+3)^power := hpow
      _ ≤ arenaSize b power s := hU

