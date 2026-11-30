-- Prove2me | solution 1 for BookProof.QuadratureEsa.pgLp_sub_prime
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-27T05:47:08.287422+00:00
-- url     : https://prove2.me/submissions/7f404d86-b633-4554-932c-4728b03512ec

-- Generated from ChapterQuadratureEsa.lean — theorem BookProof.QuadratureEsa.pgLp_sub'
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.HermiteProductCore
open BookProof.QuadratureEsa



open MeasureTheory MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.YangMillsHermite
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

variable {d : ℕ}
theorem solution (p q : MvPolynomial (Fin d) ℂ) : pgLp (p - q) = pgLp p - pgLp q := by
  exact BookProof.QuadratureEsa.pgLp_sub' p q
