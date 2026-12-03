-- Prove2me | solution 1 for HKOT23.BHH.two_permutation_squared_residual_bound_fails
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:23.240151+00:00
-- url     : https://prove2.me/submissions/184b6987-aa14-4640-9e87-40d594f35525

import Definitions.hex_30.hex_2d.Def_HKOT23Verified_HKOT23BHHGramRows
import Definitions.hex_00.hex_a2.Def_HKOT23Verified_HKOT23BHHOverlapResidual
import Definitions.hex_01.hex_4f.Def_HKOT23Verified_HKOT23BHHPermutationAlgebra
import Definitions.hex_21.hex_46.Def_HKOT23Verified_HKOT23BHHTensorCoordinates
import Definitions.hex_5a.hex_c3.Def_HKOT23Verified_HKOT23BHHTwoPermutationOverlap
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
import Theorems.hex_05.hex_8e.Thm_HKOT23_BHH_permutationVector_inner
import Theorems.hex_af.hex_19.Thm_HKOT23_BHH_permutationVector_norm_one
import Theorems.hex_ea.hex_dd.Thm_HKOT23_BHH_single_overlap_term_not_squared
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











end HKOT23.BHH

end
section
set_option autoImplicit false
open scoped TensorProduct

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)



theorem trace_two_swap (d : ℕ) :
    Matrix.trace (permutationOp d 2 (Equiv.swap 0 1))=(d:ℂ) := by
  classical
  have hentry (i : Fin 2 → Fin d) :
      permutationOp d 2 (Equiv.swap 0 1) i i=if i 0=i 1 then 1 else 0 := by
    have he : i=i ∘ (Equiv.swap (0:Fin 2) 1).symm ↔ i 0=i 1 := by
      constructor
      · intro h
        have h0 := congrFun h 0
        simpa using h0
      · intro h
        funext q
        fin_cases q
        · change i 0=i ((Equiv.swap (0:Fin 2) 1) 0)
          rw [Equiv.swap_apply_left]
          exact h
        · change i 1=i ((Equiv.swap (0:Fin 2) 1) 1)
          rw [Equiv.swap_apply_right]
          exact h.symm
    simp only [permutationOp,he]
  change (∑ i : Fin 2 → Fin d,permutationOp d 2 (Equiv.swap 0 1) i i)=_
  simp_rw [hentry]
  calc
    _ = ∑ p : Fin d × Fin d,if p.1=p.2 then (1:ℂ) else 0 :=
      Equiv.sum_comp (twoWordEquiv d) _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem two_permutation_overlap :
    inner ℂ (permutationVector 2 2 (1:Equiv.Perm (Fin 2)))
      (permutationVector 2 2 (Equiv.swap 0 1))=(1/2:ℂ) := by
  have he := permutationVector_inner (d := 2) (by decide) 2 1 (Equiv.swap 0 1)
  rw [permutationOp_one,Matrix.transpose_one,mul_one,trace_two_swap] at he
  norm_num at he ⊢
  exact he



end HKOT23.BHH

end
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (permutationOp)

theorem solution (ell : ℕ) (hell : 0 < ell) :
    ¬ ‖HKOT23.BHH.overlapResidual (HKOT23.BHH.permutationVector 2 2) ell (Equiv.swap 0 1)‖ ≤
      ∑ π ∈ Finset.univ.erase (Equiv.swap (0:Fin 2) 1),
        ‖inner ℂ (HKOT23.BHH.permutationVector 2 2 π)
          (HKOT23.BHH.permutationVector 2 2 (Equiv.swap 0 1))‖^(2*ell) := by
  classical
  have hne : Equiv.swap (0:Fin 2) 1 ≠ (1:Equiv.Perm (Fin 2)) := by
    intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h
    norm_num at h0
  have hs : Finset.univ.erase (Equiv.swap (0:Fin 2) 1)={(1:Equiv.Perm (Fin 2))} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [hne.symm]
    · simp [Finset.card_erase_of_mem,Finset.mem_univ,Fintype.card_perm]
  let u := HKOT23.BHH.permutationVector 2 2 (1:Equiv.Perm (Fin 2))
  let v := HKOT23.BHH.permutationVector 2 2 (Equiv.swap 0 1)
  have hu : ‖u‖=1 := HKOT23.BHH.permutationVector_norm_one (by decide) 2 _
  have hv : ‖v‖=1 := HKOT23.BHH.permutationVector_norm_one (by decide) 2 _
  have ha : 0 < (1/2:ℝ)^ell := pow_pos (by norm_num) _
  have ha1 : (1/2:ℝ)^ell ≤ 1/2 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hell)
    rw [pow_succ]
    have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hcounter := HKOT23.BHH.single_overlap_term_not_squared u v hu hv HKOT23.BHH.two_permutation_overlap
    (HKOT23.BHH.tensorVector u ell) (HKOT23.BHH.tensorVector v ell) (HKOT23.BHH.tensorVector_norm_one u hu ell)
      (HKOT23.BHH.tensorVector_norm_one v hv ell) ((1/2:ℝ)^ell) ha ha1
  have hn : ‖((1/2:ℝ):ℂ)‖=(1/2:ℝ) := by norm_num
  simpa only [HKOT23.BHH.overlapResidual,hs,Finset.sum_singleton,HKOT23.BHH.two_permutation_overlap,
    norm_div,norm_one,Complex.norm_ofNat,← Complex.ofReal_one,← Complex.ofReal_ofNat,
    ← Complex.ofReal_div,← Complex.ofReal_pow,pow_mul',u,v,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)),
    abs_of_pos (by norm_num : 0 < (2:ℝ)),hn] using hcounter
