-- Prove2me | solution 1 for TaoFinitaryISP.isp0_imp_fisp1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T13:37:18.511343+00:00
-- url     : https://prove2.me/submissions/f912f293-696d-4cca-8607-c3b3ef94dbdc

import Mathlib
import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
import Definitions.hex_ef.hex_47.Def_IspL2_Statement
import Theorems.hex_bc.hex_55.Thm_IspL2_not_ISP

open scoped InnerProductSpace ENNReal NNReal

open TaoFinitaryISP in
theorem not_ISP0 : ¬ ISP0 := by
  intro h
  apply IspL2.not_ISP
  intro H _ _ _ _ hinf T
  obtain ⟨V, hc, h0, h1, hinv⟩ := h H hinf T
  exact ⟨V, hc, h0, h1, hinv⟩

open TaoFinitaryISP in
theorem solution : ISP0 → FISP1 := fun h => absurd h not_ISP0
