-- Prove2me | solution 1 for BookProof.ModeQuadratic.hermiteMvNorm_add_two
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T14:02:13.524285+00:00
-- url     : https://prove2.me/submissions/b02104e9-87b0-4c32-91db-a21442e296c7

-- Generated from ChapterModeQuadraticEsa.lean — solution of BookProof.ModeQuadratic.hermiteMvNorm_add_two
import Mathlib
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Theorems.hex_49.hex_e2.Thm_BookProof_ModeQuadratic_add_single_one_one
import Theorems.hex_c1.hex_55.Thm_BookProof_ModeQuadratic_add_single_apply_self
import Theorems.hex_7a.hex_41.Thm_BookProof_HermiteProductBasis_hermiteMvNorm_add_single
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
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
theorem solution (i : Fin d) (a : Fin d →₀ ℕ) :
    hermiteMvNorm (a + Finsupp.single i 2)
      = hermiteMvNorm a * Real.sqrt ((a i : ℝ) + 1) * Real.sqrt ((a i : ℝ) + 2) := by

  rw [← add_single_one_one i a, hermiteMvNorm_add_single i (a + Finsupp.single i 1),
    hermiteMvNorm_add_single i a, add_single_apply_self]
  push_cast
  ring_nf
