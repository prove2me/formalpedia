-- Prove2me | solution 1 for SZ.gIsRun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T02:16:12.969876+00:00
-- url     : https://prove2.me/submissions/8f0bec4b-7ace-45a7-ae0f-83e8298c5103

import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
import Mathlib.Algebra.AlgebraicCard
import Mathlib.SetTheory.Cardinal.Continuum
import Definitions.hex_cf.hex_c5.Def_SZ_CoverTree
import Theorems.hex_16.hex_f5.Thm_SZ_evenDigit_pick
import Theorems.hex_a3.hex_21.Thm_SZ_gVal_mem
import Theorems.hex_81.hex_4e.Thm_SZ_runState_gDigit
import Theorems.hex_1c.hex_10.Thm_SZ_pick_residual_mem


set_option autoImplicit false
open SZ
open Filter Topology
namespace SZ
theorem _root_.solution {s : ℤ × ℤ} (h : GStart s) : IsRun s (gDigit s) := by
  intro k
  rw [runState_gDigit]
  obtain ⟨hlo, hhi⟩ := pick_residual_mem (gVal_mem h k).1 (gVal_mem h k).2
  exact ⟨evenDigit_pick _, hlo, hhi⟩
end SZ
