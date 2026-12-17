-- Prove2me | solution 1 for QStab.Exterior.Wedge.certShard_06
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T06:19:48.212514+00:00
-- url     : https://prove2.me/submissions/3c6f5b74-c0d3-42fa-928c-dce98504fa86

import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
import Definitions.hex_c7.hex_4b.Def_QStab_Exterior_WedgeCert_S06

set_option autoImplicit false

namespace YuQ9.Exterior.HighRhoPoly3D.S06

open YuQ9.Cert.Poly3D
open YuQ9.Exterior.HighRhoPoly3D.S06

theorem leaf0_cm1_ok : checkPoly3D leaf0_cm1_spec leaf0_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=27, max_ctxBits=160

theorem leaf0_c0_ok : checkPoly3D leaf0_c0_spec leaf0_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=29, sq2=28, max_ctxBits=160

theorem leaf0_cp1_ok : checkPoly3D leaf0_cp1_spec leaf0_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf2_cm1_ok : checkPoly3D leaf2_cm1_spec leaf2_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=27, max_ctxBits=160

theorem leaf2_c0_ok : checkPoly3D leaf2_c0_spec leaf2_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf2_cp1_ok : checkPoly3D leaf2_cp1_spec leaf2_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf11_cm1_ok : checkPoly3D leaf11_cm1_spec leaf11_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=27, max_ctxBits=160

theorem leaf11_c0_ok : checkPoly3D leaf11_c0_spec leaf11_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=29, sq2=28, max_ctxBits=160

theorem leaf11_cp1_ok : checkPoly3D leaf11_cp1_spec leaf11_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=36, sq2=28, max_ctxBits=160

theorem leaf24_cm1_ok : checkPoly3D leaf24_cm1_spec leaf24_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=26, max_ctxBits=160

theorem leaf24_c0_ok : checkPoly3D leaf24_c0_spec leaf24_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf24_cp1_ok : checkPoly3D leaf24_cp1_spec leaf24_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf34_cm1_ok : checkPoly3D leaf34_cm1_spec leaf34_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=27, sq2=26, max_ctxBits=160

theorem leaf34_c0_ok : checkPoly3D leaf34_c0_spec leaf34_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=30, max_ctxBits=160

theorem leaf34_cp1_ok : checkPoly3D leaf34_cp1_spec leaf34_cp1_cert = true := by
  decide +kernel


private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp only [List.all_cons, hx, hxs, Bool.and_true]

theorem entries_ok : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true :=
  all_cons_ok leaf0_cm1_ok (
  all_cons_ok leaf0_c0_ok (
  all_cons_ok leaf0_cp1_ok (
  all_cons_ok leaf2_cm1_ok (
  all_cons_ok leaf2_c0_ok (
  all_cons_ok leaf2_cp1_ok (
  all_cons_ok leaf11_cm1_ok (
  all_cons_ok leaf11_c0_ok (
  all_cons_ok leaf11_cp1_ok (
  all_cons_ok leaf24_cm1_ok (
  all_cons_ok leaf24_c0_ok (
  all_cons_ok leaf24_cp1_ok (
  all_cons_ok leaf34_cm1_ok (
  all_cons_ok leaf34_c0_ok (
  all_cons_ok leaf34_cp1_ok (
  rfl)))))))))))))))

end YuQ9.Exterior.HighRhoPoly3D.S06

theorem solution :
YuQ9.Exterior.HighRhoPoly3D.S06.entries.all
        (fun e => YuQ9.Cert.Poly3D.checkPoly3D e.2.2.1 e.2.2.2) = true := by
  exact YuQ9.Exterior.HighRhoPoly3D.S06.entries_ok
