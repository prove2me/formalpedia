-- Prove2me | solution 1 for FirstPassageLinearTransport.mem_prefixBad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:58:40.781663+00:00
-- url     : https://prove2.me/submissions/5de8e647-5f15-455a-b430-3d9f33a5948f

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
import Definitions.hex_1d.hex_7e.Def_FirstPassageLinearTransport_Density
import Theorems.hex_d9.hex_17.Thm_FirstPassageLinearTransport_mem_dyadicShell
import Theorems.hex_1e.hex_27.Thm_FirstPassageLinearTransport_oddCount_zero
import Theorems.hex_23.hex_f4.Thm_FirstPassageLinearTransport_orbit_zero
import Theorems.hex_b4.hex_93.Thm_FirstPassageLinearTransport_parityBit_zero
import Theorems.hex_69.hex_4c.Thm_FirstPassageLinearTransport_shortcut_zero
attribute [local simp] FirstPassageLinearTransport.mem_dyadicShell
attribute [local simp] FirstPassageLinearTransport.oddCount_zero
attribute [local simp] FirstPassageLinearTransport.orbit_zero
attribute [local simp] FirstPassageLinearTransport.parityBit_zero
attribute [local simp] FirstPassageLinearTransport.shortcut_zero



set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section
namespace FirstPassageLinearTransport
theorem _root_.solution {S : Set ℕ} {X n : ℕ} :
    n ∈ prefixBad S X ↔ 1 ≤ n ∧ n ≤ X ∧ n ∉ S := by
  classical
  simp [prefixBad, and_assoc]
end FirstPassageLinearTransport
