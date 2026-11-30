-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.Kfp.hs_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:53:29.716459+00:00
-- url     : https://prove2.me/submissions/d7977391-67b2-43f8-89f1-e02bf9b779cd

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Kfp
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5.Kfp
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (Φ A : Wq →L[ℂ] Wp)
    (C : Module.End ℂ Wq) (hC : C.IsSymmetric) (p : Polynomial ℂ)
    (hp : ∀ μ, C.HasEigenvalue μ → 0 < p.eval μ) (hA : ∀ v, A v = Φ (Polynomial.aeval C p v)) :
    0 ≤ B.hsInner A Φ := by
  set T : Module.End ℂ Wq := (Φ.toLinearMap.adjoint ∘ₗ Φ.toLinearMap) * Polynomial.aeval C p with hT
  have hsum : ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ Wq),
      ∑ i, ⟪Φ (b i), A (b i)⟫_ℂ = LinearMap.trace ℂ Wq T := by
    intro ι _ b
    rw [LinearMap.trace_eq_sum_inner T b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA, hT, Module.End.mul_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rfl
  have h1 : B.hsInner A Φ =
      ∑ i, ⟪Φ (stdOrthonormalBasis ℂ Wq i), A (stdOrthonormalBasis ℂ Wq i)⟫_ℂ := by
    simp only [B.hsInner, B.hsVec, PiLp.inner_apply]
  rw [h1, hsum, ← hsum (hC.eigenvectorBasis rfl)]
  refine Finset.sum_nonneg fun i _ => ?_
  have hev := hC.hasEigenvector_eigenvectorBasis rfl i
  rw [hA, Module.End.aeval_apply_of_hasEigenvector hev, map_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  refine mul_nonneg (hp _ (Module.End.hasEigenvalue_of_hasEigenvector hev)).le ?_
  rw [← RCLike.ofReal_pow]
  exact RCLike.ofReal_nonneg.mpr (by positivity)
end Formalism.FourierDecayAlt.P5.Kfp
