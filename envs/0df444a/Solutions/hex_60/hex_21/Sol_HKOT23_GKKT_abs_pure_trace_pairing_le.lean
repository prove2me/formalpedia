-- Prove2me | solution 1 for HKOT23.GKKT.abs_pure_trace_pairing_le
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:52.586222+00:00
-- url     : https://prove2.me/submissions/b6652178-6c8e-4281-8642-65d6a1b3e6f2

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
section
set_option autoImplicit false
open InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace HKOT23





set_option backward.isDefEq.respectTransparency false in
theorem trace_vecMulVec_mul {d : ℕ} (u v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (Matrix.vecMulVec u.ofLp (star v.ofLp)*A) =
      inner ℂ v ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) A u) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.vecMulVec,
    Matrix.of_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec,dotProduct,Pi.star_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end HKOT23

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem pure_trace_pairing_nonneg {d : ℕ} (v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.PosSemidef) :
    0 ≤ (Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*A)).re := by
  rw [HKOT23.trace_vecMulVec_mul,EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,
    dotProduct_comm]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v.ofLp)).1





end HKOT23.GKKT

end
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ} (v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    |(Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*A)).re| ≤
      (Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)*CFC.abs A)).re := by
  have hu : 0 ≤ CFC.abs A-A := by
    rw [CFC.abs_sub_self A hA.isSelfAdjoint,two_smul]
    exact add_nonneg (CFC.negPart_nonneg A) (CFC.negPart_nonneg A)
  have hl : 0 ≤ CFC.abs A+A := by
    rw [CFC.abs_add_self A hA.isSelfAdjoint,two_smul]
    exact add_nonneg (CFC.posPart_nonneg A) (CFC.posPart_nonneg A)
  have hqu := HKOT23.GKKT.pure_trace_pairing_nonneg v _ (Matrix.nonneg_iff_posSemidef.mp hu)
  have hql := HKOT23.GKKT.pure_trace_pairing_nonneg v _ (Matrix.nonneg_iff_posSemidef.mp hl)
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.trace_sub,Matrix.trace_add,
    Complex.sub_re,Complex.add_re] at hqu hql
  exact abs_le.mpr ⟨by linarith,by linarith⟩
