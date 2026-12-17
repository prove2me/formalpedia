-- Prove2me | solution 1 for QStab.Exterior.Wedge.certShard_01
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T05:52:25.173484+00:00
-- url     : https://prove2.me/submissions/6851b9b4-6a40-4bc1-9210-9f9215e7c192

import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
import Definitions.hex_ff.hex_25.Def_QStab_Exterior_WedgeCert_S01

set_option autoImplicit false

namespace YuQ9.Exterior.HighRhoPoly3D.S01

open YuQ9.Cert.Poly3D
open YuQ9.Exterior.HighRhoPoly3D.S01

theorem leaf5_cm1_ok : checkPoly3D leaf5_cm1_spec leaf5_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=27, max_ctxBits=160

theorem leaf5_c0_ok : checkPoly3D leaf5_c0_spec leaf5_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf5_cp1_ok : checkPoly3D leaf5_cp1_spec leaf5_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=34, sq2=29, max_ctxBits=160

theorem leaf14_cm1_ok : checkPoly3D leaf14_cm1_spec leaf14_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf14_c0_ok : checkPoly3D leaf14_c0_spec leaf14_c0_cert = true := by
  decide +kernel

-- State c = 1: 3 leaves (1 Bern + 2 SOS), sq3=59, sq2=57, max_ctxBits=160

theorem leaf14_cp1_ok : checkPoly3D leaf14_cp1_spec leaf14_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=34, sq2=28, max_ctxBits=160

theorem leaf18_cm1_ok : checkPoly3D leaf18_cm1_spec leaf18_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=27, max_ctxBits=160

theorem leaf18_c0_ok : checkPoly3D leaf18_c0_spec leaf18_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf18_cp1_ok : checkPoly3D leaf18_cp1_spec leaf18_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf28_cm1_ok : checkPoly3D leaf28_cm1_spec leaf28_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=27, max_ctxBits=160

theorem leaf28_c0_ok : checkPoly3D leaf28_c0_spec leaf28_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=26, sq2=28, max_ctxBits=160

theorem leaf28_cp1_ok : checkPoly3D leaf28_cp1_spec leaf28_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=34, sq2=28, max_ctxBits=160

theorem leaf39_cm1_ok : checkPoly3D leaf39_cm1_spec leaf39_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=32, sq2=27, max_ctxBits=160

theorem leaf39_c0_ok : checkPoly3D leaf39_c0_spec leaf39_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=32, sq2=28, max_ctxBits=160

theorem leaf39_cp1_ok : checkPoly3D leaf39_cp1_spec leaf39_cp1_cert = true := by
  decide +kernel


private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp only [List.all_cons, hx, hxs, Bool.and_true]

theorem entries_ok : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true :=
  all_cons_ok leaf5_cm1_ok (
  all_cons_ok leaf5_c0_ok (
  all_cons_ok leaf5_cp1_ok (
  all_cons_ok leaf14_cm1_ok (
  all_cons_ok leaf14_c0_ok (
  all_cons_ok leaf14_cp1_ok (
  all_cons_ok leaf18_cm1_ok (
  all_cons_ok leaf18_c0_ok (
  all_cons_ok leaf18_cp1_ok (
  all_cons_ok leaf28_cm1_ok (
  all_cons_ok leaf28_c0_ok (
  all_cons_ok leaf28_cp1_ok (
  all_cons_ok leaf39_cm1_ok (
  all_cons_ok leaf39_c0_ok (
  all_cons_ok leaf39_cp1_ok (
  rfl)))))))))))))))

end YuQ9.Exterior.HighRhoPoly3D.S01

theorem solution :
YuQ9.Exterior.HighRhoPoly3D.S01.entries.all
        (fun e => YuQ9.Cert.Poly3D.checkPoly3D e.2.2.1 e.2.2.2) = true := by
  exact YuQ9.Exterior.HighRhoPoly3D.S01.entries_ok
