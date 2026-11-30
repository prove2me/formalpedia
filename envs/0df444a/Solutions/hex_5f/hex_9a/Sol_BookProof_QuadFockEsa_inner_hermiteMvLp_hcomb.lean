-- Prove2me | solution 1 for BookProof.QuadFockEsa.inner_hermiteMvLp_hcomb
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T21:42:39.359433+00:00
-- url     : https://prove2.me/submissions/80ff554b-d1b0-41bc-9444-bb7b96d681d0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Generated from ChapterQuadraticFockEsa.lean — solution of BookProof.QuadFockEsa.inner_hermiteMvLp_hcomb
import Mathlib
import Definitions.hex_86.hex_71.Def_ChapterQuadraticFockEsa
import Theorems.hex_f7.hex_92.Thm_BookProof_QuadFockEsa_pgLp_hcomb
import Definitions.hex_a5.hex_9c.Def_ChapterGradedBandSchurEsa
import Definitions.hex_cd.hex_93.Def_ChapterGradedBandSchurEsaPromoted
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_7f.hex_85.Def_ChapterFullQuadraticEsa
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_bf.hex_6c.Def_ChapterHermiteBandCalculus
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.QuadFockEsa




open MvPolynomial BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HermiteBand BookProof.GradedBandSchur
open BookProof.FockSecondQuantization BookProof.NavierStokesFlow
open BookProof.HermiteGalerkin BookProof.FarisLavine
open BookProof.YangMillsHermite BookProof.FullQuadratic
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteBand
open BookProof.HermiteProductBasis
open BookProof.HermiteProductCore

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution (f : (Fin d →₀ ℕ) →₀ ℂ) (β : Fin d →₀ ℕ) :
    (inner ℂ (hermiteMvLp β) (pgLp (hcomb f)) : ℂ) = f β := by

  classical
  rw [pgLp_hcomb, inner_sum]
  have hterm : ∀ γ ∈ f.support,
      (inner ℂ (hermiteMvLp β) (f γ • hermiteMvLp γ) : ℂ) = if β = γ then f γ else 0 := by
    intro γ _
    rw [inner_smul_right, inner_hermiteMvLp]
    split <;> simp_all
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq f.support β f]
  split
  · rfl
  · exact (Finsupp.notMem_support_iff.mp (by assumption)).symm
