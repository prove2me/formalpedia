-- Prove2me | solution 1 for BookProof.SirkSingleTime.singleTime_flow_tendsto_of_strongResAt
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-04T02:08:01.051397+00:00
-- url     : https://prove2.me/submissions/cfb88e07-bdf7-4790-8f76-72a5ca47dddb

-- Generated from ChapterSirkSingleTimeShift.lean — solution of BookProof.SirkSingleTime.singleTime_flow_tendsto_of_strongResAt
import Mathlib
import Definitions.hex_37.hex_44.Def_ChapterSirkSingleTimeShift
import Theorems.hex_09.hex_04.Thm_BookProof_SirkSingleTime_strongResolventConvergence_of_strongResAt
import Theorems.hex_ce.hex_36.Thm_BookProof_ChapterSirkTrotterKato_trotterKato_tendsto
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_be.hex_87.Def_ChapterStoneUnitary
open BookProof.SirkSingleTime



open scoped InnerProductSpace


open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.HashimotoShiftInvert

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {T : UnboundedSelfAdjoint E} {S : ℕ → UnboundedSelfAdjoint E}

set_option maxHeartbeats 1000000 in
theorem solution {l : ℝ} (hl : l ≠ 0)
    (h : StrongResAt T S l) (v : E) (t : ℝ) :
    Tendsto (fun n => (S n).stoneU t v) atTop (𝓝 (T.stoneU t v)) := trotterKato_tendsto T S (strongResolventConvergence_of_strongResAt hl h) v t
