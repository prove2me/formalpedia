-- Prove2me | solution 1 for Makespan3.history_lower
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T22:43:26.069942+00:00
-- url     : https://prove2.me/submissions/71117a25-0ac0-4688-95ff-b8eaa8533edd

import Theorems.hex_21.hex_29.Thm_Makespan3_four_job_lower
import Theorems.hex_a5.hex_f0.Thm_Makespan3_six_job_lower

open Makespan3

theorem solution : Makespan3.HistoryLower := by
  intro A L h
  exact ⟨Makespan3.four_job_lower .history A L h,
    fun h1 h2 => Makespan3.six_job_lower A L h h1 h2⟩
