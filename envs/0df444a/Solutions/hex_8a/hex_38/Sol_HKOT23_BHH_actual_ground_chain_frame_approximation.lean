-- Prove2me | solution 1 for HKOT23.BHH.actual_ground_chain_frame_approximation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:25:48.070155+00:00
-- url     : https://prove2.me/submissions/07896aba-5932-4e47-828a-d5b123e2c9d1

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_92.hex_93.Def_HKOT23Verified_HKOT23BHHMomentQuasiOrthogonality
import Definitions.hex_fa.hex_3c.Def_HKOT23Verified_HKOT23BHHMomentVectorization
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_e1.hex_6d.Def_HKOT23Verified_HKOT23GroundChainCoordinates
import Definitions.hex_b1.hex_7f.Def_HKOT23Verified_HKOT23HamiltonianGroundProjection
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_00.hex_db.Thm_HKOT23_BHH_localGroundProjection_frame_approximation
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)







theorem permutationOp_chain_entry (d r n : ℕ)
    (e : Fin (d^n) ≃ (Fin n → Fin d)) (π : Equiv.Perm (Fin r))
    (x : Fin n → ((Fin r → Fin d) × (Fin r → Fin d))) :
    permutationOp (d^n) r π (chainWordPairEquiv d r n e x).1
      (chainWordPairEquiv d r n e x).2=
        ∏ j,permutationOp d r π (x j).1 (x j).2 := by
  classical
  have he : (chainWordPairEquiv d r n e x).1=
      (chainWordPairEquiv d r n e x).2 ∘ π.symm ↔
      ∀ j,(x j).1=(x j).2 ∘ π.symm := by
    constructor
    · intro h j
      funext a
      have ha := congrArg (fun f => e (f a) j) h
      simpa [chainWordPairEquiv,Function.comp_def] using ha
    · intro h
      funext a
      change e.symm (fun j => (x j).1 a)=e.symm (fun j => (x j).2 (π.symm a))
      exact congrArg e.symm (funext (fun j => congrFun (h j) a))
  simp only [permutationOp,Fintype.prod_boole,he]
  split_ifs <;> rfl

theorem permutationVector_chain_entry {d : ℕ} (hd : 0 < d) (r n : ℕ)
    (e : Fin (d^n) ≃ (Fin n → Fin d)) (π : Equiv.Perm (Fin r))
    (x : Fin n → ((Fin r → Fin d) × (Fin r → Fin d))) :
    (permutationVector (d^n) r π).ofLp (chainWordPairEquiv d r n e x)=
      (tensorVector (permutationVector d r π) n).ofLp x := by
  have hs : Real.sqrt (((d^n:ℕ):ℝ)^r)=(Real.sqrt ((d:ℝ)^r))^n := by
    rw [Nat.cast_pow,← pow_mul, Nat.mul_comm n r,pow_mul]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [pow_right_comm (Real.sqrt ((d:ℝ)^r)) n 2,Real.sq_sqrt (by positivity)]
  simp only [permutationVector,tensorVector,WithLp.ofLp_smul,WithLp.ofLp_toLp,
    Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const]
  simp only [Finset.card_univ,Fintype.card_fin,hs,← inv_pow,Complex.ofReal_pow]
  rw [permutationOp_chain_entry]



end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem permutationMomentVector_chain {d : ℕ} (hd : 0 < d) (k n : ℕ)
    (π : Equiv.Perm (Fin (k+1))) (x : HKOT23.MomentIndex (d^n) k) :
    (permutationMomentVector (d^n) k π).ofLp x=
      (tensorVector (permutationVector d (k+1) π) n).ofLp (momentChainEquiv d k n x) := by
  have h := permutationVector_chain_entry hd (k+1) n (chainDimensionEquiv d n) π
    (momentChainEquiv d k n x)
  simpa only [permutationMomentVector,WithLp.ofLp_toLp,momentChainEquiv,
    Equiv.trans_apply,Equiv.apply_symm_apply] using h

theorem permutationMomentFrame_chain {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    section5_reindex_hom (momentChainEquiv d k n) (permutationMomentFrame (d^n) k)=
      permutationChainFrame d (k+1) n := by
  classical
  ext x y
  change (∑ π,(permutationMomentVector (d^n) k π).ofLp ((momentChainEquiv d k n).symm x)*
    star ((permutationMomentVector (d^n) k π).ofLp ((momentChainEquiv d k n).symm y)))=
      ∑ π,(tensorVector (permutationVector d (k+1) π) n).ofLp x*
        star ((tensorVector (permutationVector d (k+1) π) n).ofLp y)
  simp only [permutationMomentVector_chain hd,Equiv.apply_symm_apply]

theorem reindex_operator_norm {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A : Matrix I I ℂ) :
    ‖section5_reindex_hom e A‖=‖A‖ :=
  NonUnitalStarAlgHom.norm_map (section5_reindex_hom e)
    (section5_reindex_hom e).injective A



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (hk : ((k+1:ℕ):ℝ)^2 ≤ (2:ℝ)^b) :
    ‖HKOT23.BHH.permutationChainFrame 2 (k+1) b-
      section5_reindex_hom (HKOT23.BHH.momentChainEquiv 2 k b) (HKOT23.BHH.localGroundProjection hb k)‖ ≤
        ((k+1:ℕ):ℝ)^2/(2:ℝ)^b := by
  have h := HKOT23.BHH.localGroundProjection_frame_approximation hb k hk
  rw [← HKOT23.BHH.reindex_operator_norm (HKOT23.BHH.momentChainEquiv 2 k b),map_sub,
    HKOT23.BHH.permutationMomentFrame_chain (by decide : 0 < 2)] at h
  exact h
