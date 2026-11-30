-- Prove2me | solution 1 for BookProof.Starobinsky.confV_ge
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-13T12:43:17.629034+00:00
-- url     : https://prove2.me/submissions/1feeaa9f-ce67-4b7e-bf6d-ccac805aaf40

-- Generated from ChapterStarobinskyPotential.lean — solution of BookProof.Starobinsky.confV_ge
import Mathlib
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Theorems.hex_93.hex_7f.Thm_BookProof_Starobinsky_confV_completed_square
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
open BookProof.Starobinsky












open Filter Topology


open BookProof.FarisLavine BookProof.NavierStokesFlow
open BookProof.QuantumGravityDensitized BookProof.StoneBridge
open BookProof.ChapterStoneResolvent BookProof.EsaClosure

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution {M alpha : ℝ} (halpha : 0 < alpha) (Rc : ℝ) :
    -(M ^ 4 / (16 * alpha)) ≤ confV M alpha Rc := by

  rw [confV_completed_square halpha.ne' Rc]
  have : 0 ≤ alpha * (Rc - M ^ 2 / (4 * alpha)) ^ 2 := mul_nonneg halpha.le (sq_nonneg _)
  linarith
