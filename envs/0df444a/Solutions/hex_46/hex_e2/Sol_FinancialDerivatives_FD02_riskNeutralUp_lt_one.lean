-- Prove2me | solution 1 for FinancialDerivatives.FD02.riskNeutralUp_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-27T00:05:01.684008+00:00
-- url     : https://prove2.me/submissions/6a328931-a4ee-4a48-91f6-837502e08563

import Mathlib.Data.Real.Basic
import Definitions.hex_53.hex_94.Def_fd02_TwoStateMarket
import Definitions.hex_00.hex_ab.Def_fd02_riskNeutralUp
import Definitions.hex_51.hex_1d.Def_fd02_NoArbitrage
import Mathlib.Tactic

open FinancialDerivatives.FD02

theorem solution (m : TwoStateMarket) (hNA : NoArbitrage m) :
  riskNeutralUp m < 1 := by
  have hs := m.spot_pos
  have hdu := m.down_lt_up
  have hd : m.down < m.growth := by
    by_contra hc
    push_neg at hc
    obtain ⟨h1, -⟩ := hNA ⟨1, -m.spot⟩ (by simp [initialCost])
      (by simp only [terminalPayoff]; nlinarith) (by simp only [terminalPayoff]; nlinarith)
    simp only [terminalPayoff] at h1
    nlinarith
  have hu : m.growth < m.up := by
    by_contra hc
    push_neg at hc
    obtain ⟨-, h2⟩ := hNA ⟨-1, m.spot⟩ (by simp [initialCost])
      (by simp only [terminalPayoff]; nlinarith) (by simp only [terminalPayoff]; nlinarith)
    simp only [terminalPayoff] at h2
    nlinarith
  unfold riskNeutralUp
  rw [div_lt_one (by linarith)]; linarith
