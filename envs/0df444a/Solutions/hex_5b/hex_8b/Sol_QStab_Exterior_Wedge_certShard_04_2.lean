-- Prove2me | solution 2 for QStab.Exterior.Wedge.certShard_04
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T06:12:42.289569+00:00
-- url     : https://prove2.me/submissions/74a1da19-0e52-4e9b-aadd-2b5b3c20c7a2

import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
import Definitions.hex_3e.hex_18.Def_QStab_Exterior_WedgeCert_S04

set_option autoImplicit false

namespace YuQ9.Exterior.HighRhoPoly3D.S04

open YuQ9.Cert.Poly3D
open YuQ9.Exterior.HighRhoPoly3D.S04

theorem leaf8_cm1_ok : checkPoly3D leaf8_cm1_spec leaf8_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=32, sq2=27, max_ctxBits=160

theorem leaf8_c0_ok : checkPoly3D leaf8_c0_spec leaf8_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=29, sq2=28, max_ctxBits=160

theorem leaf8_cp1_ok : checkPoly3D leaf8_cp1_spec leaf8_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=28, max_ctxBits=160

theorem leaf17_cm1_ok : checkPoly3D leaf17_cm1_spec leaf17_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=27, max_ctxBits=160

theorem leaf17_c0_ok : checkPoly3D leaf17_c0_spec leaf17_c0_cert = true := by
  decide +kernel

-- State c = 1: 3 leaves (1 Bern + 2 SOS), sq3=64, sq2=58, max_ctxBits=160

theorem leaf17_cp1_ok : checkPoly3D leaf17_cp1_spec leaf17_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf22_cm1_ok : checkPoly3D leaf22_cm1_spec leaf22_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=32, sq2=27, max_ctxBits=160

theorem leaf22_c0_ok : checkPoly3D leaf22_c0_spec leaf22_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=29, sq2=28, max_ctxBits=160

theorem leaf22_cp1_ok : checkPoly3D leaf22_cp1_spec leaf22_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf32_cm1_ok : checkPoly3D leaf32_cm1_spec leaf32_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=27, sq2=26, max_ctxBits=160

theorem leaf32_c0_ok : checkPoly3D leaf32_c0_spec leaf32_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf32_cp1_ok : checkPoly3D leaf32_cp1_spec leaf32_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf42_cm1_ok : checkPoly3D leaf42_cm1_spec leaf42_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=27, max_ctxBits=160

theorem leaf42_c0_ok : checkPoly3D leaf42_c0_spec leaf42_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf42_cp1_ok : checkPoly3D leaf42_cp1_spec leaf42_cp1_cert = true := by
  decide +kernel


private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp only [List.all_cons, hx, hxs, Bool.and_true]

theorem entries_ok : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true :=
  all_cons_ok leaf8_cm1_ok (
  all_cons_ok leaf8_c0_ok (
  all_cons_ok leaf8_cp1_ok (
  all_cons_ok leaf17_cm1_ok (
  all_cons_ok leaf17_c0_ok (
  all_cons_ok leaf17_cp1_ok (
  all_cons_ok leaf22_cm1_ok (
  all_cons_ok leaf22_c0_ok (
  all_cons_ok leaf22_cp1_ok (
  all_cons_ok leaf32_cm1_ok (
  all_cons_ok leaf32_c0_ok (
  all_cons_ok leaf32_cp1_ok (
  all_cons_ok leaf42_cm1_ok (
  all_cons_ok leaf42_c0_ok (
  all_cons_ok leaf42_cp1_ok (
  rfl)))))))))))))))

end YuQ9.Exterior.HighRhoPoly3D.S04

theorem solution :
YuQ9.Exterior.HighRhoPoly3D.S04.entries.all
        (fun e => YuQ9.Cert.Poly3D.checkPoly3D e.2.2.1 e.2.2.2) = true := by
  exact YuQ9.Exterior.HighRhoPoly3D.S04.entries_ok
