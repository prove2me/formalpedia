-- Prove2me | solution 1 for BookProof.ModeQuadratic.polySym_mqQuadPoly
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T16:10:30.394358+00:00
-- url     : https://prove2.me/submissions/c2d02b0b-1779-41a8-9bd6-44f1f1ff108c

-- Generated from ChapterModeQuadraticEsa.lean — solution of BookProof.ModeQuadratic.polySym_mqQuadPoly
import Mathlib
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Theorems.hex_a8.hex_90.Thm_BookProof_HermiteRelative_polySym_sum
import Theorems.hex_ff.hex_7c.Thm_BookProof_HermiteRelative_polySym_momPoly
import Theorems.hex_4c.hex_81.Thm_BookProof_HermiteRelative_polySym_mulXPoly
import Theorems.hex_6d.hex_7a.Thm_BookProof_YangMillsHermite_PolySym_add
import Theorems.hex_12.hex_8b.Thm_BookProof_YangMillsHermite_PolySym_real_smul
import Theorems.hex_10.hex_e2.Thm_BookProof_YangMillsHermite_weylProd_polySym
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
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
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.YangMillsHermite

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in

theorem solution (p q s : Fin d → ℝ) :
    BookProof.YangMillsHermite.PolySym (mqQuadPoly p q s) := by
  refine polySym_sum _ _ fun i _ => ?_
  refine ((BookProof.YangMillsHermite.weylProd_polySym (BookProof.HermiteRelative.polySym_momPoly i)
      (BookProof.HermiteRelative.polySym_momPoly i)).real_smul.add
    (BookProof.YangMillsHermite.weylProd_polySym (BookProof.HermiteRelative.polySym_mulXPoly i)
      (BookProof.HermiteRelative.polySym_mulXPoly i)).real_smul).add ?_
  exact (BookProof.YangMillsHermite.weylProd_polySym (BookProof.HermiteRelative.polySym_mulXPoly i)
    (BookProof.HermiteRelative.polySym_momPoly i)).real_smul
