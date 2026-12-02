-- Prove2me | solution 1 for BookProof.FullQuadratic.fqQuadPoly_rotMat
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:19:46.004646+00:00
-- url     : https://prove2.me/submissions/57d72ac7-4e0a-4a6e-9fac-0e6aa6a7bd8b

-- Generated from ChapterFullQuadraticEsa.lean — theorem BookProof.FullQuadratic.fqQuadPoly_rotMat
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.YangMillsHermite
open BookProof.FullQuadratic



open Finset MeasureTheory MvPolynomial
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.HyperbolicQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.QuadratureEsa
open BookProof.CarlemanTwoStep
open BookProof.CarlemanSimplex
open BookProof.ModeQuadratic
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}
private theorem more_rot_sum {E : Type*} [AddCommGroup E] [Module ℂ E]
    (W : Fin d → Fin d → E) (k l : Fin d) :
    (∑ i, ∑ j, ((rotMat k l i j : ℝ) : ℂ) • W i j) = W k l - W l k := by
  classical
  have hcast (i j : Fin d) :
      ((rotMat k l i j : ℝ) : ℂ) =
        (if i = k then (if j = l then (1 : ℂ) else 0) else 0) -
        (if i = l then (if j = k then (1 : ℂ) else 0) else 0) := by
    unfold rotMat
    split_ifs <;> simp
  simp only [hcast, sub_smul, ite_smul, one_smul, zero_smul]
  simp [Finset.sum_sub_distrib]


theorem solution (k l : Fin d) :
    fqQuadPoly (d := d) 0 0 (rotMat k l)
      = BookProof.YangMillsHermite.weylProd (mulXPoly k) (momPoly l)
        - BookProof.YangMillsHermite.weylProd (mulXPoly l) (momPoly k) := by
  simpa only [fqQuadPoly, Pi.zero_apply, Complex.ofReal_zero, zero_smul, zero_add] using
    (more_rot_sum (fun i j => BookProof.YangMillsHermite.weylProd (mulXPoly i) (momPoly j)) k l)
