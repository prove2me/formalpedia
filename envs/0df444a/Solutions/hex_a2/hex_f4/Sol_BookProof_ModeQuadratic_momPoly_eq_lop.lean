-- Prove2me | solution 1 for BookProof.ModeQuadratic.momPoly_eq_lop
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-10T16:12:55.70911+00:00
-- url     : https://prove2.me/submissions/1f47ba70-77ab-41d4-bbcd-bb9b30a48bee

-- Generated from ChapterModeQuadraticEsa.lean — solution of BookProof.ModeQuadratic.momPoly_eq_lop
import Mathlib
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
open BookProof.ModeQuadratic




open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.CarlemanTwoStep
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.HermiteProductBasis

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (i : Fin d) :
    momPoly (d := d) i = (Complex.I / 2) • lop (-1) i := by

  refine LinearMap.ext fun p => ?_
  rw [momPoly_eq_cre_sub_ann]
  simp only [lop, LinearMap.smul_apply, LinearMap.add_apply, neg_smul, one_smul,
    LinearMap.neg_apply]
  rw [sub_eq_add_neg]
