-- Prove2me | solution 1 for BookProof.HermiteRelative.posL_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-13T12:43:54.617436+00:00
-- url     : https://prove2.me/submissions/ac619458-2bf6-4f61-960d-4cfd0050ad21

-- Generated from ChapterHermiteRelativeBound.lean — solution of BookProof.HermiteRelative.posL_symmetric
import Mathlib
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Theorems.hex_4c.hex_81.Thm_BookProof_HermiteRelative_polySym_mulXPoly
import Theorems.hex_d4.hex_92.Thm_BookProof_HermiteRelative_symmetricOn_of_polySym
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
theorem solution (i : Fin d) : SymmetricOn (polyGaussCore (d := d)) (posL i) := symmetricOn_of_polySym (polySym_mulXPoly i)
