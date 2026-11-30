-- Prove2me | solution 1 for BookProof.NavierStokesFlow.FockOfFock.dGamma_eq_sum_numberOp
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:25:33.072151+00:00
-- url     : https://prove2.me/submissions/02a7656b-0368-43ae-8d49-87af554dbbfd

-- Generated from ChapterNavierStokesFockEsa.lean — solution of BookProof.NavierStokesFlow.FockOfFock.dGamma_eq_sum_numberOp
import Mathlib
import Definitions.hex_b9.hex_03.Def_ChapterNavierStokesFockEsa
import Theorems.hex_ec.hex_b7.Thm_BookProof_NavierStokesFlow_FockOfFock_confEnergy_eq_sum
import Theorems.hex_27.hex_fe.Thm_BookProof_NavierStokesFlow_FockOfFock_dGamma_basis
import Theorems.hex_42.hex_e6.Thm_BookProof_NavierStokesFlow_FockOfFock_numberOp_basis
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockOfFock



open MeasureTheory



open FullEsa LagrangianEsa

variable {M : Type*} [DecidableEq M]

set_option maxHeartbeats 1000000 in
theorem solution (ω : M → ℝ) {n : Conf M} {S : Finset M} (hS : n.support ⊆ S) :
    dGamma ω (fockBasis n) = ∑ m ∈ S, ((ω m : ℝ) : ℂ) • numberOp m (fockBasis n) := by

  rw [dGamma_basis, confEnergy_eq_sum hS]
  simp only [numberOp_basis, smul_smul, ← Complex.ofReal_mul, ← Finset.sum_smul,
    ← Complex.ofReal_sum]
  congr 2
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _
