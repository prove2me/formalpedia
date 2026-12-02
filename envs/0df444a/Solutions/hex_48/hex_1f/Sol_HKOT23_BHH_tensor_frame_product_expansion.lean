-- Prove2me | solution 1 for HKOT23.BHH.tensor_frame_product_expansion
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:12.393746+00:00
-- url     : https://prove2.me/submissions/c00f335c-73c9-4874-ad6c-a0c6b8abda70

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
open scoped TensorProduct

namespace HKOT23.BHH

section TensorSums
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]



theorem mapL_sum_right {J : Type*} (s : Finset J)
    (A : E →L[ℂ] E) (B : J → F →L[ℂ] F) :
    TensorProduct.mapL A (∑ j ∈ s,B j)=∑ j ∈ s,TensorProduct.mapL A (B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.sum_insert hj,TensorProduct.mapL_add_right,ih]

theorem mapL_sub_right (A : E →L[ℂ] E) (B C : F →L[ℂ] F) :
    TensorProduct.mapL A (B-C)=TensorProduct.mapL A B-TensorProduct.mapL A C := by
  have hh := TensorProduct.mapL_add_right A (B-C) C
  rw [sub_add_cancel] at hh
  exact eq_sub_of_add_eq hh.symm

end TensorSums





end HKOT23.BHH

end
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {E F G J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [Fintype J] [DecidableEq J]
    (A : J → E →L[ℂ] E) (B : J → F →L[ℂ] F) (C : J → G →L[ℂ] G)
    (hC : ∀ i,C i*C i=C i) :
    (∑ j,TensorProduct.mapL (1:E →L[ℂ] E) (TensorProduct.mapL (B j) (C j)))*
      ((∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (1:G →L[ℂ] G)))-
        (∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (C i))))=
      ∑ i,TensorProduct.mapL (A i)
        (∑ j ∈ Finset.univ.erase i,TensorProduct.mapL (B j*B i) (C j*(1-C i))) := by
  classical
  have hsub :
      ((∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (1:G →L[ℂ] G)))-
        (∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (C i))))=
        ∑ i,TensorProduct.mapL (A i) (TensorProduct.mapL (B i) (1-C i)) := by
    simp only [HKOT23.BHH.mapL_sub_right,Finset.sum_sub_distrib]
  rw [hsub,Finset.sum_mul]
  simp_rw [Finset.mul_sum,← TensorProduct.mapL_mul,one_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [HKOT23.BHH.mapL_sum_right]
  have hdiag : TensorProduct.mapL (A i)
      (TensorProduct.mapL (B i*B i) (C i*(1-C i)))=0 := by
    rw [mul_sub,mul_one,hC,sub_self]
    simp
  have he := Finset.sum_erase_add Finset.univ
    (fun j => TensorProduct.mapL (A i)
      (TensorProduct.mapL (B j*B i) (C j*(1-C i)))) (Finset.mem_univ i)
  rw [hdiag,add_zero] at he
  exact he.symm
