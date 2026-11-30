-- Prove2me | solution 1 for BookProof.FullQuadratic.lop_lop_hermiteMv_gen
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T13:57:20.142304+00:00
-- url     : https://prove2.me/submissions/d5fe615c-fe3f-4550-a22f-6a0a8dbf13e8

-- Generated from ChapterFullQuadraticEsa.lean — solution of BookProof.FullQuadratic.lop_lop_hermiteMv_gen
import Mathlib
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Theorems.hex_50.hex_36.Thm_BookProof_FullQuadratic_add_pvec_eq
import Theorems.hex_9b.hex_c2.Thm_BookProof_FullQuadratic_sub_pvec_eq
import Theorems.hex_46.hex_f1.Thm_BookProof_FullQuadratic_add_sub_single_eq_shiftm
import Theorems.hex_32.hex_fa.Thm_BookProof_FullQuadratic_add_single_apply_ne
import Theorems.hex_3c.hex_fe.Thm_BookProof_FullQuadratic_smul_shiftm_diag
import Theorems.hex_4c.hex_83.Thm_BookProof_ModeQuadratic_lop_hermiteMv
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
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
open BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (t t' : ℂ) (i j : Fin d) (a : Fin d →₀ ℕ) :
    lop t i (lop t' j (hermiteMv a))
      = hermiteMv (a + pvec i j)
        + (t * (a i : ℂ)) • hermiteMv (shiftm a j i)
        + (t' * (a j : ℂ)) • hermiteMv (shiftm a i j)
        + (t * t' * (a j : ℂ) * (((a - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℕ) : ℂ))
            • hermiteMv (a - pvec i j)
        + (if i = j then t • hermiteMv a else 0) := by

  rw [lop_hermiteMv t' j a, map_add, map_smul, lop_hermiteMv t i (a + Finsupp.single j 1),
    lop_hermiteMv t i (a - Finsupp.single j 1), add_pvec_eq, sub_pvec_eq]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, add_tsub_cancel_right]
    have hs : a - Finsupp.single i 1 + Finsupp.single i 1 = shiftm a i i := rfl
    rw [hs]
    have hd : ((a + Finsupp.single i 1 : Fin d →₀ ℕ) i : ℕ) = a i + 1 := by simp
    rw [hd]
    rw [smul_shiftm_diag t a i]
    push_cast
    module
  · rw [if_neg hij, add_sub_single_eq_shiftm hij, add_single_apply_ne hij]
    have hs : a - Finsupp.single j 1 + Finsupp.single i 1 = shiftm a i j := rfl
    rw [hs]
    push_cast
    module
