-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_coefficient_derivative_single_crossing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:39:14.378037+00:00
-- url     : https://prove2.me/submissions/9d1a3df0-877d-465e-a1de-be59783e01f1

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution (wx wy gx gy Ix Iy kx ky α β c : ℝ)
    (hwx : 0 < wx) (hwy : 0 < wy) (hgx : 0 < gx) (hgy : 0 < gy)
    (hIx : 0 ≤ Ix) (hIy : 0 ≤ Iy) (hk : kx ≤ ky)
    (hlo : kx*(wy-wx) ≤ gy-gx) (hhi : gy-gx ≤ ky*(wy-wx))
    (hW : ky*(Iy-Ix) ≤ wy-wx)
    (hDx : 0 ≤ gx-kx*wx) (hDy : 0 ≤ gy-ky*wy)
    (hTx : gx*Ix ≤ wx^2) (hTy : gy*Iy ≤ wy^2)
    (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (hleft : α*(gx-kx*wx)-β*(wx-kx*Ix)-c*kx ≤ 0) :
    α*(gy-ky*wy)-β*(wy-ky*Iy)-c*ky ≤ 0 := by
  let Dx := gx-kx*wx
  let Dy := gy-ky*wy
  let Qx := wx-kx*Ix
  let Qy := wy-ky*Iy
  let δ := ky-kx
  have hδ : 0 ≤ δ := sub_nonneg.mpr hk
  have hQx : 0 ≤ Qx := by
    apply nonneg_of_mul_nonneg_right _ hwx
    dsimp [Qx]
    nlinarith [mul_le_mul_of_nonneg_right hDx hIx]
  have hQy : 0 ≤ Qy := by
    apply nonneg_of_mul_nonneg_right _ hwy
    dsimp [Qy]
    nlinarith [mul_le_mul_of_nonneg_right hDy hIy]
  have hDyBound : Dy ≤ Dx-δ*wx := by dsimp [Dx,Dy,δ]; linarith
  have hQyBound : Qx-δ*Ix ≤ Qy := by dsimp [Qx,Qy,δ]; linarith
  have hQC : Qx*Dy ≤ Qy*Dx := by
    calc
      _ ≤ Qx*(Dx-δ*wx) := mul_le_mul_of_nonneg_left hDyBound hQx
      _ ≤ (Qx-δ*Ix)*Dx := by
        have hGap : 0 ≤ Qx*wx-Ix*Dx := by dsimp [Qx,Dx]; nlinarith
        nlinarith [mul_nonneg hδ hGap]
      _ ≤ _ := mul_le_mul_of_nonneg_right hQyBound hDx
  have hKC : kx*Dy ≤ ky*Dx := by
    by_cases h : 0 ≤ kx
    · have hD : Dy ≤ Dx := hDyBound.trans (sub_le_self _ (mul_nonneg hδ hwx.le))
      exact (mul_le_mul_of_nonneg_left hD h).trans (mul_le_mul_of_nonneg_right hk hDx)
    · by_cases h' : ky ≤ 0
      · have hh : ky*gx ≥ ky*(gy-kx*(wy-wx)) :=
          mul_le_mul_of_nonpos_left (by linarith) h'
        have hh' : kx*gy ≤ ky*gy := mul_le_mul_of_nonneg_right hk hgy.le
        dsimp [Dx,Dy]
        nlinarith
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hDy).trans
          (mul_nonneg (le_of_not_ge h') hDx)
  change α*Dy-β*Qy-c*ky ≤ 0
  by_cases h : Dx = 0
  · have hzero : Dy = 0 := le_antisymm (hDyBound.trans (by rw [h]; simpa using mul_nonneg hδ hwx.le)) hDy
    have hkx : 0 < kx := by
      have hh : kx*wx = gx := by dsimp [Dx] at h; linarith
      exact pos_of_mul_pos_left (show 0 < kx*wx by rwa [hh]) hwx.le
    rw [hzero,mul_zero,zero_sub]
    linarith [mul_nonneg hβ hQy,mul_nonneg hc (hkx.le.trans hk)]
  · have hd : 0 < Dx := lt_of_le_of_ne hDx (Ne.symm h)
    apply nonpos_of_mul_nonpos_right _ hd
    change α*Dx-β*Qx-c*kx ≤ 0 at hleft
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hleft hDy,
      mul_le_mul_of_nonneg_left hQC hβ,mul_le_mul_of_nonneg_left hKC hc]
