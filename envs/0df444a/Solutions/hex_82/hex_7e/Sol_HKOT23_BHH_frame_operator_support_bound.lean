-- Prove2me | solution 1 for HKOT23.BHH.frame_operator_support_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:51.44963+00:00
-- url     : https://prove2.me/submissions/86fd76be-9793-4f25-8f94-4bbb9c805339

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Mathlib
import Theorems.hex_a7.hex_52.Thm_HKOT23_BHH_nonzero_frame_eigenvalue_bound
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (B : Matrix I J ℂ) (eps : ℝ) (heps : 0 ≤ eps)
    (hGram : ‖B.conjTranspose*B-1‖ ≤ eps) :
    let hA := (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
    ‖B*B.conjTranspose-HKOT23.BHH.spectralSupport (B*B.conjTranspose) hA‖ ≤ eps := by
  classical
  let A := B*B.conjTranspose
  let hA : A.IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
  let F := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  have he : A-HKOT23.BHH.spectralSupport A hA=
      F (Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ)-
        if hA.eigenvalues i=0 then 0 else 1)) := by
    change A-F (Matrix.diagonal (fun i => if hA.eigenvalues i=0 then (0:ℂ) else 1))=_
    conv_lhs => lhs; rw [hA.spectral_theorem]
    rw [← map_sub,Matrix.diagonal_sub]
    simp only [F,Function.comp_def,RCLike.ofReal_eq_complex_ofReal]
  have hdiag : ‖Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ)-
        if hA.eigenvalues i=0 then 0 else 1)‖ ≤ eps := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg heps).mpr
    intro i
    by_cases hi : hA.eigenvalues i=0
    · simpa [hi] using heps
    · have hb := HKOT23.BHH.nonzero_frame_eigenvalue_bound B (hA.eigenvectorBasis i)
        (hA.eigenvectorBasis.norm_eq_one i) (hA.eigenvalues i) eps hi
          (hA.mulVec_eigenvectorBasis i) hGram
      simpa only [if_neg hi,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hb
  change ‖A-HKOT23.BHH.spectralSupport A hA‖ ≤ eps
  rw [he]
  dsimp only [F]
  rw [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  exact hdiag
