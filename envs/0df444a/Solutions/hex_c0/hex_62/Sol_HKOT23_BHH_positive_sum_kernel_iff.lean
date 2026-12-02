-- Prove2me | solution 1 for HKOT23.BHH.positive_sum_kernel_iff
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:31.907348+00:00
-- url     : https://prove2.me/submissions/b7c83e46-fa8f-4bd6-a602-7f0d25546cdb

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open Matrix

theorem solution {I J : Type*} [Fintype I] [Fintype J]
    (A : I → Matrix J J ℂ) (hA : ∀ i,(A i).PosSemidef) (x : J → ℂ) :
    (∑ i,A i)*ᵥx=0 ↔ ∀ i,(A i)*ᵥx=0 := by
  classical
  constructor
  · intro hx i
    have hs : (∑ j,star x ⬝ᵥ ((A j)*ᵥx))=0 := by
      rw [← dotProduct_sum,← Matrix.sum_mulVec,hx,dotProduct_zero]
    have hi : star x ⬝ᵥ ((A i)*ᵥx) ≤ 0 := by
      calc
        _ ≤ ∑ j,star x ⬝ᵥ ((A j)*ᵥx) :=
          Finset.single_le_sum (fun j _ => (hA j).dotProduct_mulVec_nonneg x) (Finset.mem_univ i)
        _ = 0 := hs
    exact ((hA i).dotProduct_mulVec_zero_iff x).mp
      (le_antisymm hi ((hA i).dotProduct_mulVec_nonneg x))
  · intro hx
    rw [Matrix.sum_mulVec]
    simp only [hx,Finset.sum_const_zero]
