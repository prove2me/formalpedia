-- Prove2me | solution 1 for HKOT23.BHH.overlapResidual_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:59.525711+00:00
-- url     : https://prove2.me/submissions/f57dcbce-05e0-4a3d-a54e-c75b2f3dcdde

import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)



theorem tensorVector_inner {I : Type*} [Fintype I]
    (v w : EuclideanSpace ℂ I) (n : ℕ) :
    inner ℂ (tensorVector v n) (tensorVector w n)=(inner ℂ v w)^n := by
  classical
  change (∑ x : Fin n → I,(∏ j,w.ofLp (x j))*star (∏ j,v.ofLp (x j)))=
    (∑ x : I,w.ofLp x*star (v.ofLp x))^n
  simp_rw [star_prod,← Finset.prod_mul_distrib]
  exact (Fintype.sum_pow (fun a => w.ofLp a*star (v.ofLp a)) n).symm









end HKOT23.BHH

end
section
set_option autoImplicit false
open scoped TensorProduct

namespace HKOT23.BHH
open InnerProductSpace

theorem tensorVector_norm_one {I : Type*} [Fintype I]
    (v : EuclideanSpace ℂ I) (hv : ‖v‖=1) (n : ℕ) : ‖tensorVector v n‖=1 := by
  have hs : inner ℂ v v=1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) (tensorVector v n)
  simp only [tensorVector_inner,hs,one_pow,RCLike.one_re] at hn
  nlinarith [norm_nonneg (tensorVector v n)]

/-- The last factor in BHH16 (74) is a product of orthogonal
projections, hence a contraction. -/
theorem rankOne_residual_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖rankOne ℂ u u*(1-rankOne ℂ v v)‖ ≤ 1 := by
  have hp := isStarProjection_rankOne_self (𝕜 := ℂ) hv
  calc
    _ ≤ ‖rankOne ℂ u u‖*‖1-rankOne ℂ v v‖ := norm_mul_le _ _
    _ ≤ 1*1 := mul_le_mul
      (by simp only [norm_rankOne,hu,mul_one,le_refl])
      (hp.one_sub.norm_le _) (norm_nonneg _) (by norm_num)
    _ = 1 := one_mul _









end HKOT23.BHH

end
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace

theorem solution {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (v : J → EuclideanSpace ℂ I) (hv : ∀ j,‖v j‖=1) (ell : ℕ) (i : J) :
    ‖HKOT23.BHH.overlapResidual v ell i‖ ≤
      ∑ j ∈ Finset.univ.erase i,‖inner ℂ (v j) (v i)‖^ell := by
  classical
  letI : CompleteSpace (EuclideanSpace ℂ I) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : I => ℂ)))
  letI : CompleteSpace (EuclideanSpace ℂ (Fin ell → I)) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : Fin ell → I => ℂ)))
  let T := EuclideanSpace ℂ (Fin ell → I) ⊗[ℂ] EuclideanSpace ℂ I
  letI : NormedAddCommGroup (T →L[ℂ] T) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℂ)
  letI : NormedSpace ℂ (T →L[ℂ] T) := ContinuousLinearMap.toNormedSpace
  let f := fun j : J => (inner ℂ (v j) (v i))^ell •
    TensorProduct.mapL (rankOne ℂ (HKOT23.BHH.tensorVector (v j) ell) (HKOT23.BHH.tensorVector (v i) ell))
      (rankOne ℂ (v j) (v j)*(1-rankOne ℂ (v i) (v i)))
  change ‖∑ j ∈ Finset.univ.erase i,f j‖ ≤ _
  refine (norm_sum_le (Finset.univ.erase i) f).trans ?_
  apply Finset.sum_le_sum
  intro j _
  dsimp only [f]
  rw [norm_smul,norm_pow]
  apply mul_le_of_le_one_right (by positivity)
  calc
    _ ≤ ‖rankOne ℂ (HKOT23.BHH.tensorVector (v j) ell) (HKOT23.BHH.tensorVector (v i) ell)‖*
        ‖rankOne ℂ (v j) (v j)*(1-rankOne ℂ (v i) (v i))‖ := TensorProduct.norm_mapL_le _ _
    _ ≤ 1*1 := mul_le_mul
      (by simp only [norm_rankOne,HKOT23.BHH.tensorVector_norm_one _ (hv j),
        HKOT23.BHH.tensorVector_norm_one _ (hv i),mul_one,le_refl])
      (HKOT23.BHH.rankOne_residual_norm_le_one _ _ (hv j) (hv i)) (norm_nonneg _) (by norm_num)
    _ = 1 := one_mul _
