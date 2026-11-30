-- Prove2me | solution 1 for BookProof.ChapterStoneSeparable.hasDerivAt_phaseGroup
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-20T05:04:08.144415+00:00
-- url     : https://prove2.me/submissions/654b8e8b-8994-4121-a8e8-d64e6ec40b02

-- Generated from ChapterStoneSeparable.lean — solution of BookProof.ChapterStoneSeparable.hasDerivAt_phaseGroup
import Mathlib
import Definitions.hex_9f.hex_0e.Def_ChapterStoneSeparable
import Theorems.hex_cd.hex_3b.Thm_BookProof_ChapterUnboundedPosition_tendsto_slope_phaseUnitary
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_91.hex_58.Def_ChapterUnboundedPosition
open BookProof.ChapterStoneSeparable



open scoped InnerProductSpace
open Filter Topology


open BookProof.ChapterStoneResolvent BookProof.ChapterStoneMeasurable
open BookProof.ChapterContinuityUnitaryInfinite
open BookProof.ChapterF7
open BookProof.ChapterUnboundedPosition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

set_option maxHeartbeats 1000000 in
theorem solution (f : ℤ → ℝ) (x : (mulSA f).domain) :
    HasDerivAt (fun t : ℝ => (phaseGroup f).U t (x : L2Z))
      ((-Complex.I) • (mulSA f).op x) 0 := by

  have hd : HasDerivAt (fun t : ℝ => (phaseUnitary f t (x : L2Z) : L2Z))
      (Complex.I • mulOp f x) (-0 : ℝ) := by
    rw [neg_zero, hasDerivAt_iff_tendsto_slope]
    refine (tendsto_slope_phaseUnitary f x).congr fun t => ?_
    simp [slope, phaseLin_zero]
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1 : ℝ) 0 := by
    simpa using hasDerivAt_neg (0 : ℝ)
  have h2 := hd.scomp (0 : ℝ) hneg
  simp [neg_smul, neg_one_smul] at h2 ⊢
  exact h2
