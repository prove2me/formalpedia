-- Prove2me | solution 1 for GlobalTheory.Harm.pderiv_algHom_of_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:27:43.402691+00:00
-- url     : https://prove2.me/submissions/8649ca90-238d-44d4-b224-98dcb6efa136

import Mathlib
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Topology Filter
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {σ τ : Type*} [Fintype σ] [Fintype τ]
namespace GlobalTheory.Harm
theorem _root_.solution {R : Type*} [CommRing R]
    (G : MvPolynomial τ R →ₐ[R] MvPolynomial σ R) (M : σ → τ → R)
    (hG : ∀ j, G (X j) = ∑ i, M i j • X i) (i : σ) (Q : MvPolynomial τ R) :
    pderiv i (G Q) = ∑ j, M i j • G (pderiv j Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C r => simp [algHom_C]
  | add P Q hP hQ => simp [hP, hQ, Finset.sum_add_distrib]
  | mul_X P k hP =>
    have h1 : pderiv i (G (X k)) = C (M i k) := by
      simp [hG, pderiv_X, Pi.single_apply, smul_eq_C_mul]
    have h2 : ∑ j, M i j • G (P * pderiv j (X k)) = G P * C (M i k) := by
      rw [Finset.sum_eq_single k]
      · simp [smul_eq_C_mul, mul_comm]
      · intro j _ hj
        simp [pderiv_X, Pi.single_apply, hj.symm]
      · simp
    rw [map_mul, Derivation.leibniz, hP, h1, smul_eq_mul, smul_eq_mul, ← h2, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, map_add, smul_add, smul_eq_mul, smul_eq_mul, map_mul G (X k),
      mul_smul_comm]
end GlobalTheory.Harm
