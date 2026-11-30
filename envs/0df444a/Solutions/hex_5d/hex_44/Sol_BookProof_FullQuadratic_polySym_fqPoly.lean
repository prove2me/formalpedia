-- Prove2me | solution 1 for BookProof.FullQuadratic.polySym_fqPoly
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-24T11:36:59.319934+00:00
-- url     : https://prove2.me/submissions/4b222704-4050-4cf6-8b35-a7e6e253bc8b

import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_70.hex_46.Def_ChapterCarlemanTwoStep
import Definitions.hex_04.hex_73.Def_ChapterCarlemanSimplex
import Definitions.hex_cf.hex_2b.Def_ChapterModeQuadraticEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Theorems.hex_10.hex_e2.Thm_BookProof_YangMillsHermite_weylProd_polySym
import Theorems.hex_12.hex_8b.Thm_BookProof_YangMillsHermite_PolySym_real_smul
import Theorems.hex_6d.hex_7a.Thm_BookProof_YangMillsHermite_PolySym_add
import Theorems.hex_a8.hex_90.Thm_BookProof_HermiteRelative_polySym_sum
import Theorems.hex_ea.hex_23.Thm_BookProof_HermiteRelative_polySym_foPoly
import Theorems.hex_ff.hex_7c.Thm_BookProof_HermiteRelative_polySym_momPoly
import Theorems.hex_4c.hex_81.Thm_BookProof_HermiteRelative_polySym_mulXPoly
-- Generated from ChapterFullQuadraticEsa.lean — theorem BookProof.FullQuadratic.polySym_fqPoly
open BookProof.HermiteRelative
open BookProof.SirkFinitePrecision
open BookProof.SirkFinitePrecision.CertInterval
open BookProof.YangMillsHermite
open BookProof.FullQuadratic



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

open BookProof.YangMillsHermite in
theorem solution (P Q S : Fin d → Fin d → ℝ) (b b' : Fin d → ℝ) :
    BookProof.YangMillsHermite.PolySym (fqPoly P Q S b b') := by
  have hterm : ∀ i j : Fin d, PolySym
      ((((P i j : ℝ) : ℂ) • weylProd (momPoly i) (momPoly j)
      + ((Q i j : ℝ) : ℂ) • weylProd (mulXPoly i) (mulXPoly j)
      + ((S i j : ℝ) : ℂ) • weylProd (mulXPoly i) (momPoly j)) :
        Module.End ℂ (MvPolynomial (Fin d) ℂ)) := fun i j =>
    PolySym.add (PolySym.add
      (PolySym.real_smul (weylProd_polySym (BookProof.HermiteRelative.polySym_momPoly i)
        (BookProof.HermiteRelative.polySym_momPoly j)))
      (PolySym.real_smul (weylProd_polySym (BookProof.HermiteRelative.polySym_mulXPoly i)
        (BookProof.HermiteRelative.polySym_mulXPoly j))))
      (PolySym.real_smul (weylProd_polySym (BookProof.HermiteRelative.polySym_mulXPoly i)
        (BookProof.HermiteRelative.polySym_momPoly j)))
  have hq : PolySym (fqQuadPoly P Q S : Module.End ℂ (MvPolynomial (Fin d) ℂ)) :=
    BookProof.HermiteRelative.polySym_sum Finset.univ _ (fun i _ =>
      BookProof.HermiteRelative.polySym_sum Finset.univ _ (fun j _ => hterm i j))
  exact PolySym.add hq (BookProof.HermiteRelative.polySym_foPoly b b')
