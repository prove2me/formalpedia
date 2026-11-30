-- Prove2me | solution 1 for ZFC.omega_succ
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T12:52:42.630247+00:00
-- url     : https://prove2.me/submissions/e4aa079e-377a-4926-8367-b375a7a77920

import Mathlib.SetTheory.ZFC.Basic
import Definitions.hex_69.hex_cc.Def_ZFC_insert_omega


universe u
namespace ZFC

theorem _root_.solution {n : ZFC.{u}} : n ∈ omega.{u} → insert n n ∈ omega.{u} := by
  exact _root_.ZFSet.omega_succ


end ZFC
