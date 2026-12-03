-- Prove2me | solution 1 for HKOT23.GKKT.scalarCenter_traceNorm_le_three
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:44.358721+00:00
-- url     : https://prove2.me/submissions/4b9ac9ae-e317-4373-8aa4-3e65ac61aedd

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_31.hex_3b.Thm_HKOT23_LocalTraceNorm_hermitian_traceNorm_triangle
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem traceNorm_of_posSemidef {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (hA : A.PosSemidef) : WildeQIT.traceNorm A = A.trace.re := by
  unfold WildeQIT.traceNorm
  rw [hA.isHermitian.eq,CFC.sqrt_mul_self A hA.nonneg]















end HKOT23.GKKT

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT

theorem pureDensity_trace {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (hz : ‖z‖=1) :
    Matrix.trace (Matrix.vecMulVec z.ofLp (star z.ofLp))=1 := by
  rw [Matrix.trace_vecMulVec]
  change inner ℂ z z=1
  rw [inner_self_eq_norm_sq_to_K,hz]
  norm_num

theorem pureDensity_traceNorm {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) (hz : ‖z‖=1) :
    WildeQIT.traceNorm (Matrix.vecMulVec z.ofLp (star z.ofLp))=1 := by
  rw [traceNorm_of_posSemidef _ (Matrix.posSemidef_vecMulVec_self_star _),pureDensity_trace z hz]
  norm_num









end HKOT23.GKKT

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.LocalTraceNorm







theorem traceNorm_neg {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) :
    WildeQIT.traceNorm (-A)=WildeQIT.traceNorm A := by
  unfold WildeQIT.traceNorm
  rw [Matrix.conjTranspose_neg,neg_mul_neg]

theorem hermitian_traceNorm_sub_le {I : Type} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    WildeQIT.traceNorm (A-B) ≤ WildeQIT.traceNorm A+WildeQIT.traceNorm B := by
  simpa only [sub_eq_add_neg,traceNorm_neg] using
    hermitian_traceNorm_triangle A (-B) hA hB.neg

end HKOT23.LocalTraceNorm

end
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ} (u z : EuclideanSpace ℂ (Fin d))
    (hu : ‖u‖=1) (hz : ‖z‖=1) : WildeQIT.traceNorm (HKOT23.GKKT.scalarCenter u z) ≤ 3 := by
  let c : ℝ := (1+Complex.normSq (inner ℂ u z))/((d:ℝ)+1)
  have hc0 : 0 ≤ c := by
    exact div_nonneg (by linarith [Complex.normSq_nonneg (inner ℂ u z)]) (by positivity)
  have hq : Complex.normSq (inner ℂ u z) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have hn := norm_inner_le_norm (𝕜 := ℂ) u z
    rw [hu,hz,mul_one] at hn
    nlinarith [norm_nonneg (inner ℂ u z)]
  have heq : c*((d:ℝ)+1)=1+Complex.normSq (inner ℂ u z) := by
    exact div_mul_cancel₀ _ (by positivity)
  have hp : (c • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hc0
  have ht : WildeQIT.traceNorm (c • (1 : Matrix (Fin d) (Fin d) ℂ))=c*(d:ℝ) := by
    rw [HKOT23.GKKT.traceNorm_of_posSemidef _ hp,Matrix.trace_smul,Matrix.trace_one]
    simp [Complex.real_smul]
  calc
    _ ≤ WildeQIT.traceNorm (Matrix.vecMulVec z.ofLp (star z.ofLp))+
        WildeQIT.traceNorm (c • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
      HKOT23.LocalTraceNorm.hermitian_traceNorm_sub_le _ _
        (Matrix.posSemidef_vecMulVec_self_star _).isHermitian hp.isHermitian
    _ = 1+c*(d:ℝ) := by rw [HKOT23.GKKT.pureDensity_traceNorm z hz,ht]
    _ ≤ 3 := by nlinarith
