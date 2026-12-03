-- Prove2me | solution 1 for HKOT23.BHH.permutation_moment_frame_projection_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:10.765878+00:00
-- url     : https://prove2.me/submissions/4a61f92d-2e21-4a9b-ac35-8cc0dd6399bd

import Definitions.hex_7f.hex_dd.Def_HKOT23Verified_HKOT23BHHGramOperator
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_87.hex_52.Def_HKOT23Verified_HKOT23CanonicalHaarBasis
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_82.hex_7e.Thm_HKOT23_BHH_frame_operator_support_bound
import Theorems.hex_14.hex_61.Thm_HKOT23_BHH_permutation_gram_operator_bound
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)





theorem permutationMomentVector_inner (d k : ℕ) (σ π : Equiv.Perm (Fin (k+1))) :
    inner ℂ (permutationMomentVector d k σ) (permutationMomentVector d k π)=
      inner ℂ (permutationVector d (k+1) σ) (permutationVector d (k+1) π) := by
  classical
  change (∑ x : HKOT23.MomentIndex d k,
    (permutationVector d (k+1) π).ofLp (momentPairEquiv d k x)*
      star ((permutationVector d (k+1) σ).ofLp (momentPairEquiv d k x)))=
        ∑ z : (Fin (k+1) → Fin d) × (Fin (k+1) → Fin d),
          (permutationVector d (k+1) π).ofLp z*star ((permutationVector d (k+1) σ).ofLp z)
  exact Equiv.sum_comp (momentPairEquiv d k)
    (fun z => (permutationVector d (k+1) π).ofLp z*star ((permutationVector d (k+1) σ).ofLp z))







theorem permutationMomentFrame_gram (d k : ℕ) :
    (permutationMomentFrameMatrix d k).conjTranspose*permutationMomentFrameMatrix d k=
      permutationGramMatrix d (k+1) := by
  classical
  ext σ π
  have hi := permutationMomentVector_inner d k σ π
  change (∑ x,star ((permutationMomentVector d k σ).ofLp x)*
    (permutationMomentVector d k π).ofLp x)=_
  rw [show permutationGramMatrix d (k+1) σ π=inner ℂ
    (permutationVector d (k+1) σ) (permutationVector d (k+1) π) from rfl,← hi]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro x _
  ring





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

theorem solution {d : ℕ} (hd : 0 < d)
    (k : ℕ) (hk : ((k+1:ℕ):ℝ)^2 ≤ d) :
    ‖HKOT23.BHH.permutationMomentFrame d k-HKOT23.BHH.permutationMomentProjection d k‖ ≤ ((k+1:ℕ):ℝ)^2/d := by
  have hGram : ‖(HKOT23.BHH.permutationMomentFrameMatrix d k).conjTranspose*
      HKOT23.BHH.permutationMomentFrameMatrix d k-1‖ ≤ ((k+1:ℕ):ℝ)^2/d := by
    rw [HKOT23.BHH.permutationMomentFrame_gram]
    exact HKOT23.BHH.permutation_gram_operator_bound hd (HKOT23.BHH.canonicalHaarBasis d) (k+1) hk
  exact HKOT23.BHH.frame_operator_support_bound (HKOT23.BHH.permutationMomentFrameMatrix d k)
    (((k+1:ℕ):ℝ)^2/d) (by positivity) hGram
