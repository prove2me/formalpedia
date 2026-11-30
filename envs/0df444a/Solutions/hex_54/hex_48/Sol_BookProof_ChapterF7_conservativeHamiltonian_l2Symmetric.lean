-- Prove2me | solution 1 for BookProof.ChapterF7.conservativeHamiltonian_l2Symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T07:09:29.406195+00:00
-- url     : https://prove2.me/submissions/566d35e5-f89d-4706-80e3-648cdf7dfcff

-- Generated from ChapterF7.lean — solution of BookProof.ChapterF7.conservativeHamiltonian_l2Symmetric
import Mathlib
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Theorems.hex_1f.hex_06.Thm_BookProof_ChapterF7_mulOp_l2Symmetric
import Theorems.hex_ed.hex_31.Thm_BookProof_ChapterF7_i_comm_l2Symmetric
import Theorems.hex_76.hex_ab.Thm_BookProof_ChapterF7_kinetic_l2Symmetric
open BookProof.ChapterF7



open SchwartzMap MeasureTheory Complex
open scoped BigOperators


noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (V : ℝ → ℝ)
    (hV : Function.HasTemperateGrowth (fun x => (V x : ℂ))) :
    IsL2Symmetric (Complex.I • (kinetic.comp (mulOp V hV) - (mulOp V hV).comp kinetic)) := i_comm_l2Symmetric kinetic_l2Symmetric (mulOp_l2Symmetric V hV)
