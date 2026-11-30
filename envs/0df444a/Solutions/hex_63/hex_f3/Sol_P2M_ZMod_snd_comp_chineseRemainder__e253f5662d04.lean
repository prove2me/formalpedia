-- Prove2me | solution 1 for P2M_ZMod_snd_comp_chineseRemainder__e253f5662d04
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T06:16:08.746921+00:00
-- url     : https://prove2.me/submissions/606171e8-8385-4b05-85b2-c57550f22ce1

import Mathlib.Data.ZMod.Units
import Definitions.hex_ed.hex_be.Def_MillerRabin_Mathlib_Data_ZMod_Basic
import Definitions.hex_96.hex_24.Def_MillerRabin_Mathlib_Data_ZMod_Units
import Theorems.hex_46.hex_b4.Thm_P2M_ZMod_fst_chineseRemainder__e38dff19d888
import Theorems.hex_84.hex_53.Thm_P2M_ZMod_unitsMap_chineseRemainder__symm_e0b61d79a158
import Theorems.hex_cd.hex_5f.Thm_P2M_ZMod_snd_chineseRemainder__54cb5b0df9be
import Theorems.hex_9c.hex_9a.Thm_ZMod_fst_chineseRemainder
import Theorems.hex_2a.hex_dc.Thm_ZMod_snd_chineseRemainder
attribute [local simp] ZMod.fst_chineseRemainder
attribute [local simp] ZMod.snd_chineseRemainder


attribute [local simp] ZMod.fst_chineseRemainderₓ
attribute [local simp] ZMod.unitsMap_chineseRemainderₓ_symm
attribute [local simp] ZMod.snd_chineseRemainderₓ

set_option autoImplicit false
open ZMod
namespace ZMod
theorem _root_.solution {m n : ℕ} (h : m.Coprime n) :
    (MonoidHom.snd (ZMod m)ˣ (ZMod n)ˣ).comp (chineseRemainderₓ h) =
      unitsMap (dvd_mul_left n m) :=
  MonoidHom.ext fun _ ↦ snd_chineseRemainderₓ h
end ZMod
