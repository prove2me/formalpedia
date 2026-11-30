-- Prove2me | solution 1 for BookProof.ShiftedQuadratic.pgFunT_momTPoly_sq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:41:21.612036+00:00
-- url     : https://prove2.me/submissions/fe7c9add-9655-487f-a106-5e74429344c6

-- Generated from ChapterShiftedQuadraticEsa.lean — solution of BookProof.ShiftedQuadratic.pgFunT_momTPoly_sq
import Mathlib
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Theorems.hex_40.hex_9f.Thm_BookProof_ShiftedQuadratic_momTPoly_eq_smul
import Theorems.hex_89.hex_9a.Thm_BookProof_ShiftedQuadratic_deriv2_pgFunT_sec
import Theorems.hex_f5.hex_39.Thm_BookProof_ShiftedHermiteCore_pgFunT_apply_smul
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
open BookProof.ShiftedQuadratic




open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic
open BookProof.ShiftedHermiteCore
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (a k : Vd d) (i : Fin d) (p : MvPolynomial (Fin d) ℂ) (x : Vd d) :
    pgFunT a k (momTPoly k i (momTPoly k i p)) x
      = -deriv (fun t : ℝ => deriv (fun s : ℝ => pgFunT a k p (sec i x s)) t) (x i) := by

  have h1 : momTPoly k i (momTPoly k i p) = (-1 : ℂ) • dPolyT k i (dPolyT k i p) := by
    conv_lhs => rw [momTPoly_eq_smul k i (momTPoly k i p)]
    rw [momTPoly_eq_smul k i p, map_smul, smul_smul]
    congr 1
    linear_combination Complex.I_mul_I
  rw [h1, pgFunT_apply_smul, deriv2_pgFunT_sec]
  ring
