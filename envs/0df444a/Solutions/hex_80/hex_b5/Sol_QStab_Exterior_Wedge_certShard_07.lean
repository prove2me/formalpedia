-- Prove2me | solution 1 for QStab.Exterior.Wedge.certShard_07
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T06:21:21.027408+00:00
-- url     : https://prove2.me/submissions/c74683ab-8082-4acb-8c56-437f8059f3a5

import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
import Definitions.hex_5b.hex_8f.Def_QStab_Exterior_WedgeCert_S07

set_option autoImplicit false

namespace YuQ9.Exterior.HighRhoPoly3D.S07

open YuQ9.Cert.Poly3D
open YuQ9.Exterior.HighRhoPoly3D.S07

theorem leaf1_cm1_ok : checkPoly3D leaf1_cm1_spec leaf1_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=27, max_ctxBits=160

theorem leaf1_c0_ok : checkPoly3D leaf1_c0_spec leaf1_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=29, sq2=28, max_ctxBits=160

theorem leaf1_cp1_ok : checkPoly3D leaf1_cp1_spec leaf1_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf3_cm1_ok : checkPoly3D leaf3_cm1_spec leaf3_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=27, max_ctxBits=160

theorem leaf3_c0_ok : checkPoly3D leaf3_c0_spec leaf3_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf3_cp1_ok : checkPoly3D leaf3_cp1_spec leaf3_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf12_cm1_ok : checkPoly3D leaf12_cm1_spec leaf12_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=27, max_ctxBits=160

theorem leaf12_c0_ok : checkPoly3D leaf12_c0_spec leaf12_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=28, max_ctxBits=160

theorem leaf12_cp1_ok : checkPoly3D leaf12_cp1_spec leaf12_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf26_cm1_ok : checkPoly3D leaf26_cm1_spec leaf26_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=32, sq2=27, max_ctxBits=160

theorem leaf26_c0_ok : checkPoly3D leaf26_c0_spec leaf26_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=28, max_ctxBits=160

theorem leaf26_cp1_ok : checkPoly3D leaf26_cp1_spec leaf26_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf35_cm1_ok : checkPoly3D leaf35_cm1_spec leaf35_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=27, sq2=26, max_ctxBits=160

theorem leaf35_c0_ok : checkPoly3D leaf35_c0_spec leaf35_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=32, sq2=28, max_ctxBits=160

theorem leaf35_cp1_ok : checkPoly3D leaf35_cp1_spec leaf35_cp1_cert = true := by
  decide +kernel


private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp only [List.all_cons, hx, hxs, Bool.and_true]

theorem entries_ok : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true :=
  all_cons_ok leaf1_cm1_ok (
  all_cons_ok leaf1_c0_ok (
  all_cons_ok leaf1_cp1_ok (
  all_cons_ok leaf3_cm1_ok (
  all_cons_ok leaf3_c0_ok (
  all_cons_ok leaf3_cp1_ok (
  all_cons_ok leaf12_cm1_ok (
  all_cons_ok leaf12_c0_ok (
  all_cons_ok leaf12_cp1_ok (
  all_cons_ok leaf26_cm1_ok (
  all_cons_ok leaf26_c0_ok (
  all_cons_ok leaf26_cp1_ok (
  all_cons_ok leaf35_cm1_ok (
  all_cons_ok leaf35_c0_ok (
  all_cons_ok leaf35_cp1_ok (
  rfl)))))))))))))))

end YuQ9.Exterior.HighRhoPoly3D.S07

theorem solution :
YuQ9.Exterior.HighRhoPoly3D.S07.entries.all
        (fun e => YuQ9.Cert.Poly3D.checkPoly3D e.2.2.1 e.2.2.2) = true := by
  exact YuQ9.Exterior.HighRhoPoly3D.S07.entries_ok
