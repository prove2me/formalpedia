-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P31.lemma5
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:21:14.791573+00:00
-- url     : https://prove2.me/submissions/229b88fc-2dca-4477-bd8b-4fe20733de61

import Definitions.hex_ea.hex_a8.Def_QAlgorithms_Papers_Independent_Bridge50_P31

open Matrix
open scoped Matrix MatrixOrder ComplexOrder
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower)
open QAlgorithms.Papers.Independent.Next46.P23 (Supports)
open QAlgorithms.Papers.Independent.Support50.P12
  (Alg AlgebraDensity AlgebraExtension PositiveOnConcreteAlgebra AlgebraTracePreserving)
open QAlgorithms.Papers.Independent.Bridge50.P31 (derivative stateDual)

noncomputable section

attribute [local instance] Classical.propDecidable Classical.decEq

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private lemma supportPower_mul (M : Mat I) (hM : M.PosSemidef) (s t : ℝ) :
    supportPower M s * supportPower M t = supportPower M (s + t) := by
  unfold supportPower
  rw [← cfc_mul _ _ M (M.finite_real_spectrum.continuousOn _)
    (M.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  by_cases h : x = 0
  · simp [h]
  · have hx_nonneg := spectrum_nonneg_of_nonneg hM.nonneg hx
    simp [h, Real.rpow_add (lt_of_le_of_ne hx_nonneg (Ne.symm h))]

private lemma supportPower_one (M : Mat I) (hM : M.IsHermitian) :
    supportPower M 1 = M := by
  refine (cfc_congr (g := fun x : ℝ => x) ?_).trans (cfc_id' ℝ M hM.isSelfAdjoint)
  intro x _
  by_cases hx : x = 0 <;> simp [hx]

set_option linter.unusedVariables false in
/-- Reconstruct the original state by conjugating its derivative with the square root of `rho`. -/
theorem solution [Nonempty I] [Nonempty J] (A : Alg I) (B : Alg J) (T : MatrixMap I J)
    (hmap : AlgebraExtension A B T) (hpos : PositiveOnConcreteAlgebra A T)
    (htp : AlgebraTracePreserving A T) (rho sigma : Mat I)
    (hrho : AlgebraDensity A rho) (hsigma : AlgebraDensity A sigma)
    (hsupp : Supports sigma rho) :
    derivative (T sigma) (T rho) = stateDual T rho (derivative sigma rho) := by
  let P := supportPower rho 0
  have hRhoP : rho * P = rho := by
    simpa only [add_zero, supportPower_one rho hrho.2.1.isHermitian] using
      supportPower_mul rho hrho.2.1 1 0
  -- The columns of the complementary projection lie in the kernel of `rho`.
  have hRhoComplement : rho * (1 - P) = 0 := by
    rw [mul_sub, mul_one, hRhoP, sub_self]
  have hSigmaComplement : sigma * (1 - P) = 0 := by
    apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, zero_mulVec]
    apply hsupp
    rw [mulVec_mulVec, hRhoComplement, zero_mulVec]
  have hSigmaP : sigma * P = sigma := by
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hSigmaComplement
  have hPstar : Pᴴ = P := IsSelfAdjoint.cfc
  have hPSigma : P * sigma = sigma := by
    simpa only [conjTranspose_mul, hPstar, hsigma.2.1.isHermitian.eq] using
      congrArg conjTranspose hSigmaP
  let R := supportPower rho (1 / 2)
  let N := supportPower rho (-(1 / 2))
  have hRN : R * N = P := by
    simpa only [add_neg_cancel] using supportPower_mul rho hrho.2.1 (1 / 2) (-(1 / 2))
  have hNR : N * R = P := by
    simpa only [neg_add_cancel] using supportPower_mul rho hrho.2.1 (-(1 / 2)) (1 / 2)
  have hReconstruct : R * (N * sigma * N) * R = sigma := by
    calc
      _ = (R * N) * sigma * (N * R) := by simp only [mul_assoc]
      _ = sigma := by rw [hRN, hNR, hPSigma, hSigmaP]
  unfold derivative stateDual
  rw [hReconstruct]

end
