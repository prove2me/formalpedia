-- Prove2me | solution 1 for BookProof.HermiteRelative.oscOp_eq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-13T11:30:18.23622+00:00
-- url     : https://prove2.me/submissions/23754f82-5718-4b9c-b13e-586af300fe18

-- Generated from ChapterHermiteRelativeBound.lean — solution of BookProof.HermiteRelative.oscOp_eq
import Mathlib
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Theorems.hex_8a.hex_04.Thm_BookProof_HermiteRelative_coreOp_add
import Theorems.hex_a0.hex_2b.Thm_BookProof_HermiteRelative_coreOp_smul
import Theorems.hex_f7.hex_fd.Thm_BookProof_HermiteRelative_coreOp_comp
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
open BookProof.HermiteRelative










open MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HyperbolicQuadratic

noncomputable section



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}





variable {d : ℕ}

set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
-- the `L²` coercions of the Gauss–polynomial core make this defeq check expensive
theorem solution (i : Fin d) :
    coreOp (oscPoly i) = (coreOp (momPoly i)).comp (coreOp (momPoly i))
      + (1/4 : ℂ) • ((coreOp (mulXPoly i)).comp (coreOp (mulXPoly i))) := by

  rw [oscPoly, coreOp_add, coreOp_comp, coreOp_smul, coreOp_comp]
