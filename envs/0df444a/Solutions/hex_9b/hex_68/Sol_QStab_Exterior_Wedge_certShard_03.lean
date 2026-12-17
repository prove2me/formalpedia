-- Prove2me | solution 1 for QStab.Exterior.Wedge.certShard_03
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T05:56:39.62224+00:00
-- url     : https://prove2.me/submissions/f36cc067-7de1-410d-b14e-baf6ec3cd55a

import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
import Definitions.hex_f9.hex_bd.Def_QStab_Exterior_WedgeCert_S03

set_option autoImplicit false

namespace YuQ9.Exterior.HighRhoPoly3D.S03

open YuQ9.Cert.Poly3D
open YuQ9.Exterior.HighRhoPoly3D.S03

theorem leaf7_cm1_ok : checkPoly3D leaf7_cm1_spec leaf7_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=32, sq2=27, max_ctxBits=160

theorem leaf7_c0_ok : checkPoly3D leaf7_c0_spec leaf7_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=29, sq2=28, max_ctxBits=160

theorem leaf7_cp1_ok : checkPoly3D leaf7_cp1_spec leaf7_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=28, max_ctxBits=160

theorem leaf16_cm1_ok : checkPoly3D leaf16_cm1_spec leaf16_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=29, sq2=27, max_ctxBits=160

theorem leaf16_c0_ok : checkPoly3D leaf16_c0_spec leaf16_c0_cert = true := by
  decide +kernel

-- State c = 1: 3 leaves (1 Bern + 2 SOS), sq3=59, sq2=56, max_ctxBits=160

theorem leaf16_cp1_ok : checkPoly3D leaf16_cp1_spec leaf16_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf21_cm1_ok : checkPoly3D leaf21_cm1_spec leaf21_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=27, max_ctxBits=160

theorem leaf21_c0_ok : checkPoly3D leaf21_c0_spec leaf21_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf21_cp1_ok : checkPoly3D leaf21_cp1_spec leaf21_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=28, max_ctxBits=160

theorem leaf31_cm1_ok : checkPoly3D leaf31_cm1_spec leaf31_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=27, max_ctxBits=160

theorem leaf31_c0_ok : checkPoly3D leaf31_c0_spec leaf31_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=28, max_ctxBits=160

theorem leaf31_cp1_ok : checkPoly3D leaf31_cp1_spec leaf31_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=37, sq2=30, max_ctxBits=160

theorem leaf41_cm1_ok : checkPoly3D leaf41_cm1_spec leaf41_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=27, max_ctxBits=160

theorem leaf41_c0_ok : checkPoly3D leaf41_c0_spec leaf41_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf41_cp1_ok : checkPoly3D leaf41_cp1_spec leaf41_cp1_cert = true := by
  decide +kernel


private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp only [List.all_cons, hx, hxs, Bool.and_true]

theorem entries_ok : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true :=
  all_cons_ok leaf7_cm1_ok (
  all_cons_ok leaf7_c0_ok (
  all_cons_ok leaf7_cp1_ok (
  all_cons_ok leaf16_cm1_ok (
  all_cons_ok leaf16_c0_ok (
  all_cons_ok leaf16_cp1_ok (
  all_cons_ok leaf21_cm1_ok (
  all_cons_ok leaf21_c0_ok (
  all_cons_ok leaf21_cp1_ok (
  all_cons_ok leaf31_cm1_ok (
  all_cons_ok leaf31_c0_ok (
  all_cons_ok leaf31_cp1_ok (
  all_cons_ok leaf41_cm1_ok (
  all_cons_ok leaf41_c0_ok (
  all_cons_ok leaf41_cp1_ok (
  rfl)))))))))))))))

end YuQ9.Exterior.HighRhoPoly3D.S03

theorem solution :
YuQ9.Exterior.HighRhoPoly3D.S03.entries.all
        (fun e => YuQ9.Cert.Poly3D.checkPoly3D e.2.2.1 e.2.2.2) = true := by
  exact YuQ9.Exterior.HighRhoPoly3D.S03.entries_ok
