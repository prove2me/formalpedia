-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.matrixEquiv_finiteContraction_vecRankOne
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:22.825344+00:00
-- url     : https://prove2.me/submissions/734908a3-dcda-410c-9521-68d55d333957

import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_b9.hex_2d.Def_CVQKD_Purification_PhysicalOperators
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_2d.hex_c3.Def_CVQKD_VirtualSymmetry_MeasuredFiniteBra

noncomputable section

section
/-! Exact finite-coordinate contraction of the actual retained optical bra.
All coefficients are literal complex conjugates of the measured vector, and
the output Hilbert space may have arbitrary dimension and operator rank. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne ContinuousLinearMap
variable {I L E : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Contraction of a vectorized rank one is the rank one of the contracted
copy vector, with no transpose inserted into the output channel. -/
private theorem finiteContraction_vecRankOne (x : I → ℂ) (C : Matrix I I ℂ) :
    finiteContraction x (vecRankOne C) =
      Matrix.vecMulVec (contractedVector x C) (star (contractedVector x C)) := by
  ext i j
  simp only [finiteContraction, Matrix.sum_apply, Pi.smul_apply, smul_eq_mul,
    vecRankOne, Matrix.vecMulVec_apply, Pi.star_apply, contractedVector_apply, RCLike.star_def,
    map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring
end CVQKD.VirtualSymmetry
end

/-! Exact finite-coordinate contraction of the actual retained optical bra.
All coefficients are literal complex conjugates of the measured vector, and
the output Hilbert space may have arbitrary dimension and operator rank. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne ContinuousLinearMap
variable {I L E : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution [DecidableEq I]
    (x : I → ℂ) (C : Matrix I I ℂ) :
    matrixEquiv (finiteContraction x (vecRankOne C)) =
      rankOneTC (contractedVector x C) (contractedVector x C) := by
  apply matrixEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply, finiteContraction_vecRankOne]
  change _ = Matrix.toEuclideanLin.symm
    (InnerProductSpace.rankOne ℂ (contractedVector x C) (contractedVector x C)).toLinearMap
  rw [InnerProductSpace.symm_toEuclideanLin_rankOne]
