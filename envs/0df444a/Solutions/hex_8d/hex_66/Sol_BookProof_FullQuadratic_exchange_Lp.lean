-- Prove2me | solution 1 for BookProof.FullQuadratic.exchange_Lp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T13:59:08.1462+00:00
-- url     : https://prove2.me/submissions/6dfe8c83-46bb-41a2-86e0-ad77cd770122

-- Generated from ChapterFullQuadraticEsa.lean — solution of BookProof.FullQuadratic.exchange_Lp
import Mathlib
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Theorems.hex_cb.hex_7e.Thm_BookProof_CarlemanSimplex_rcm_of_zero
import Theorems.hex_7a.hex_41.Thm_BookProof_HermiteProductBasis_hermiteMvNorm_add_single
import Theorems.hex_98.hex_f3.Thm_BookProof_HermiteProductBasis_hermiteMvNorm_sub_single
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_d9.hex_61.Def_ChapterCarlemanTwoStepPromoted
import Definitions.hex_4e.hex_94.Def_ChapterCarlemanSimplexPromoted
import Definitions.hex_dd.hex_b4.Def_ChapterModeQuadraticEsaPromoted
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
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
open BookProof.HermiteProductBasis
open BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (i j : Fin d) (a : Fin d →₀ ℕ) (c : ℂ) :
    ((hermiteMvNorm a : ℝ) : ℂ)⁻¹ • ((c * (a j : ℂ)) • pgLp (hermiteMv (shiftm a i j)))
      = (c * ((rcm a i j : ℝ) : ℂ)) • hermiteMvLp (shiftm a i j) := by

  rcases Nat.eq_zero_or_pos (a j) with h0 | hpos
  · have hrcm : rcm a i j = 0 := rcm_of_zero h0
    rw [hrcm, h0]
    simp
  · have hle : 1 ≤ a j := hpos
    have hnorm : hermiteMvNorm a
        = hermiteMvNorm (a - Finsupp.single j 1) * Real.sqrt ((a j : ℝ)) :=
      hermiteMvNorm_sub_single hle
    have hshift : hermiteMvNorm (shiftm a i j)
        = hermiteMvNorm (a - Finsupp.single j 1)
            * Real.sqrt ((((a - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℕ) : ℝ) + 1) := by
      rw [shiftm, hermiteMvNorm_add_single]
    have hsj : Real.sqrt ((a j : ℝ)) * Real.sqrt ((a j : ℝ)) = (a j : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hsjne : ((Real.sqrt ((a j : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      simp only [ne_eq, Complex.ofReal_eq_zero]
      have : (0 : ℝ) < Real.sqrt ((a j : ℝ)) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
      linarith
    have hbne : ((hermiteMvNorm (a - Finsupp.single j 1) : ℝ) : ℂ) ≠ 0 :=
      hermiteMvNorm_ne_zero _
    rw [pgLp_hermiteMv_eq, smul_smul, smul_smul, hshift, rcm, hnorm]
    congr 1
    push_cast
    field_simp
    rw [show ((a j : ℂ)) = ((Real.sqrt ((a j : ℝ)) : ℝ) : ℂ) * ((Real.sqrt ((a j : ℝ)) : ℝ) : ℂ)
      by rw [← Complex.ofReal_mul, hsj]; simp]
    ring
