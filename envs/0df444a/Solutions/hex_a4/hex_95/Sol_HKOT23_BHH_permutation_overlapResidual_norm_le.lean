-- Prove2me | solution 1 for HKOT23.BHH.permutation_overlapResidual_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:21.25002+00:00
-- url     : https://prove2.me/submissions/0b3c39bf-807a-4599-b6ea-40d8a4fa6b19

import Definitions.hex_08.hex_e0.Def_HKOT23Verified_HKOT23BHHChainQuasiOrthogonality
import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_01.hex_4f.Def_HKOT23Verified_HKOT23BHHPermutationAlgebra
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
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
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8a.hex_fe.Thm_HKOT23_BHH_overlapResidual_norm_le
import Theorems.hex_05.hex_8e.Thm_HKOT23_BHH_permutationVector_inner
import Theorems.hex_af.hex_19.Thm_HKOT23_BHH_permutationVector_norm_one
import Theorems.hex_27.hex_90.Thm_HKOT23_BHH_rising_factorial_ratio_bound
import Theorems.hex_e5.hex_f0.Thm_HKOT23_PermutationTrace_trace_permutation_sum_local
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)





/-- BHH16 (59)--(61): the trace of the permutation sum is the rising
factorial. The local proof counts invariant words under permutation
insertion and does not depend on the imported Haar frame certificate.
The Haar-basis argument is retained for compatibility with existing callers. -/
theorem trace_permutation_sum {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (r : ℕ) :
    (∑ π : Equiv.Perm (Fin r), Matrix.trace (permutationOp d r π))=
      ((∏ j : Fin r, ((d:ℝ)+(j:ℕ)) : ℝ) : ℂ) := by
  exact HKOT23.PermutationTrace.trace_permutation_sum_local d r

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)





theorem permutationOp_transpose (d r : ℕ) (σ : Equiv.Perm (Fin r)) :
    (permutationOp d r σ).transpose=permutationOp d r σ⁻¹ := by
  classical
  ext i j
  have he : j=i ∘ σ.symm ↔ i=j ∘ σ := by
    constructor
    · intro h
      funext q
      simpa only [Function.comp_apply,σ.symm_apply_apply] using (congrFun h (σ q)).symm
    · intro h
      funext q
      simpa only [Function.comp_apply,σ.apply_symm_apply] using (congrFun h (σ.symm q)).symm
  simp only [permutationOp,Matrix.transpose_apply,Equiv.Perm.inv_def,Equiv.symm_symm,he]

/-- The permutation-trace row sum is independent of its fixed row, exactly
as in the group-translation step of BHH16 (59). -/
theorem translated_trace_permutation_sum {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    (∑ π : Equiv.Perm (Fin r), Matrix.trace
      (permutationOp d r π*(permutationOp d r σ).transpose))=
        ((∏ j : Fin r,((d:ℝ)+((j:ℕ):ℝ)) : ℝ) : ℂ) := by
  simp_rw [permutationOp_transpose,← permutationOp_mul]
  calc
    _ = ∑ π : Equiv.Perm (Fin r),Matrix.trace (permutationOp d r π) :=
      Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun π => Matrix.trace (permutationOp d r π))
    _ = _ := trace_permutation_sum hd H r

/-- The normalized trace bound in BHH16 (61), before identifying it with
the Gram row of the permutation vectors. It includes the printed constant. -/
theorem normalized_permutation_trace_bound {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (σ : Equiv.Perm (Fin r)) (hr : (r:ℝ)^2 ≤ d) :
    (∑ π : Equiv.Perm (Fin r), (Matrix.trace
      (permutationOp d r π*(permutationOp d r σ).transpose)).re)/(d:ℝ)^r ≤ 1+(r:ℝ)^2/d := by
  have ht : (∑ π : Equiv.Perm (Fin r), (Matrix.trace
      (permutationOp d r π*(permutationOp d r σ).transpose)).re)=
      ∏ j : Fin r,((d:ℝ)+((j:ℕ):ℝ)) := by
    simpa only [Complex.re_sum,Complex.ofReal_re] using
      congrArg Complex.re (translated_trace_permutation_sum hd H r σ)
  rw [ht]
  exact rising_factorial_ratio_bound d (by exact_mod_cast hd) r hr

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp HaarBasis)









theorem permutation_trace_pair_nonneg (d r : ℕ) (π σ : Equiv.Perm (Fin r)) :
    0 ≤ Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose) := by
  classical
  have hp (τ : Equiv.Perm (Fin r)) (i j : Fin r → Fin d) : 0 ≤ permutationOp d r τ i j := by
    simp only [permutationOp]
    split_ifs <;> norm_num
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hp π i j) (hp σ i j)))

theorem permutationVector_inner_norm {d : ℕ} (hd : 0 < d) (r : ℕ) (σ π : Equiv.Perm (Fin r)) :
    ‖inner ℂ (permutationVector d r σ) (permutationVector d r π)‖=
      (Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose)).re/(d:ℝ)^r := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hnorm : ‖Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose)‖=
      (Matrix.trace (permutationOp d r π*(permutationOp d r σ).transpose)).re := by
    have he := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (permutation_trace_pair_nonneg d r π σ))
    simpa only [Complex.ofReal_re] using he.symm
  rw [permutationVector_inner hd,norm_smul,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (pow_pos hdR r)),hnorm]
  ring



/-- The normalized permutation-vector Gram row bound from BHH16 (54),
in global dimension d. Setting d to the chain dimension gives (61).
The explicit Haar basis only supplies the already proved frame identity. -/
theorem permutation_gram_row_bound {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (σ : Equiv.Perm (Fin r)) (hr : (r:ℝ)^2 ≤ d) :
    (∑ π : Equiv.Perm (Fin r), ‖inner ℂ (permutationVector d r σ) (permutationVector d r π)‖) ≤
      1+(r:ℝ)^2/d := by
  simp_rw [permutationVector_inner_norm hd]
  rw [← Finset.sum_div]
  exact normalized_permutation_trace_bound hd H r σ hr



end HKOT23.BHH

end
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

/-- The chain Gram matrix is exactly the full-dimension Gram matrix;
the norm of its entries is the nth power of the one-site overlap. -/
theorem permutationVector_chain_inner {d : ℕ} (hd : 0 < d) (r n : ℕ)
    (e : Fin (d^n) ≃ (Fin n → Fin d)) (σ π : Equiv.Perm (Fin r)) :
    inner ℂ (permutationVector (d^n) r σ) (permutationVector (d^n) r π)=
      (inner ℂ (permutationVector d r σ) (permutationVector d r π))^n := by
  classical
  rw [← tensorVector_inner]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply]
  rw [← Equiv.sum_comp (chainWordPairEquiv d r n e)]
  simp only [permutationVector_chain_entry hd]

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis)











/-- BHH16 (54), with the actual nth powers of the one-site overlaps. -/
theorem permutation_chain_gram_row_bound {d : ℕ} (hd : 0 < d) (r n : ℕ)
    (H : HaarBasis (d^n)) (σ : Equiv.Perm (Fin r)) (hr : (r:ℝ)^2 ≤ (d:ℝ)^n) :
    (∑ π : Equiv.Perm (Fin r),
      ‖inner ℂ (permutationVector d r σ) (permutationVector d r π)‖^n) ≤
        1+(r:ℝ)^2/(d:ℝ)^n := by
  have hh : (r:ℝ)^2 ≤ ((d^n:ℕ):ℝ) := by simpa only [Nat.cast_pow] using hr
  have h := permutation_gram_row_bound (pow_pos hd n) H r σ hh
  simp_rw [permutationVector_chain_inner hd r n (chainDimensionEquiv d n),norm_pow] at h
  simpa only [Nat.cast_pow] using h





end HKOT23.BHH

end
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace

theorem solution {d : ℕ} (hd : 0 < d)
    (r ell : ℕ) (hr : (r:ℝ)^2 ≤ (d:ℝ)^ell) (i : Equiv.Perm (Fin r)) :
    ‖HKOT23.BHH.overlapResidual (HKOT23.BHH.permutationVector d r) ell i‖ ≤ (r:ℝ)^2/(d:ℝ)^ell := by
  classical
  have hrow := HKOT23.BHH.permutation_chain_gram_row_bound hd r ell (HKOT23.BHH.canonicalHaarBasis (d^ell)) i hr
  have hdiag : ‖inner ℂ (HKOT23.BHH.permutationVector d r i) (HKOT23.BHH.permutationVector d r i)‖^ell=1 := by
    rw [inner_self_eq_norm_sq_to_K,HKOT23.BHH.permutationVector_norm_one hd]
    norm_num
  have hs := Finset.sum_erase_add Finset.univ
    (fun j => ‖inner ℂ (HKOT23.BHH.permutationVector d r i) (HKOT23.BHH.permutationVector d r j)‖^ell) (Finset.mem_univ i)
  rw [hdiag] at hs
  have htail : (∑ j ∈ Finset.univ.erase i,
      ‖inner ℂ (HKOT23.BHH.permutationVector d r i) (HKOT23.BHH.permutationVector d r j)‖^ell) ≤ (r:ℝ)^2/(d:ℝ)^ell := by
    linarith
  apply (HKOT23.BHH.overlapResidual_norm_le _ (fun j => HKOT23.BHH.permutationVector_norm_one hd r j) ell i).trans
  simpa only [norm_inner_symm (HKOT23.BHH.permutationVector d r i)] using htail
