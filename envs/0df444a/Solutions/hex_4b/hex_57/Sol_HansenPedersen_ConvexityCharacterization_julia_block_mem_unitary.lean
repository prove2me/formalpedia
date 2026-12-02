-- Prove2me | solution 1 for HansenPedersen.ConvexityCharacterization.julia_block_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:52.360549+00:00
-- url     : https://prove2.me/submissions/35d2b144-6ea2-4eb0-911e-1566eff489b0

import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_be.hex_fd.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_mul
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_dd.hex_a6.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_star
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_64.hex_57.Thm_HansenPedersen_ConvexityCharacterization_defectLeft_selfAdjoint
import Theorems.hex_ee.hex_43.Thm_HansenPedersen_ConvexityCharacterization_defectLeft_sq
import Theorems.hex_4c.hex_0f.Thm_HansenPedersen_ConvexityCharacterization_defectRight_selfAdjoint
import Theorems.hex_4e.hex_a4.Thm_HansenPedersen_ConvexityCharacterization_defectRight_sq
import Theorems.hex_c8.hex_f3.Thm_HansenPedersen_ConvexityCharacterization_defect_intertwine
import Theorems.hex_ee.hex_e9.Thm_HansenPedersen_ConvexityCharacterization_star_defect_intertwine
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero



set_option autoImplicit true
open HansenPedersen
universe u v
open CFC MeasureTheory
open scoped Topology
open Filter
open HansenPedersen.ConvexityCharacterization
open scoped ComplexOrder
namespace HansenPedersen.ConvexityCharacterization
theorem _root_.solution {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint] [Nontrivial (L K)]
    {C : L K} (hC : ‖C‖ ≤ 1) :
    blockCLM C (-(defectLeft C)) (defectRight C) (star C) ∈
      unitary (L (WithLp 2 (K × K))) := by
  let U : L (WithLp 2 (K × K)) :=
    blockCLM C (-(defectLeft C)) (defectRight C) (star C)
  have hDstar : star (defectRight C) = defectRight C :=
    (defectRight_selfAdjoint (K := K) C).star_eq
  have hEstar : star (defectLeft C) = defectLeft C :=
    (defectLeft_selfAdjoint (K := K) C).star_eq
  rw [Unitary.mem_iff]
  constructor
  · change star U * U = (1 : L (WithLp 2 (K × K)))
    dsimp [U]
    rw [blockCLM_star, blockCLM_mul]
    have h11 : star C * C + star (defectRight C) * defectRight C = (1 : L K) := by
      calc
        star C * C + star (defectRight C) * defectRight C
            = star C * C + defectRight C * defectRight C := by
                simp [hDstar]
        _ = star C * C + ((1 : L K) - star C * C) := by
              rw [defectRight_sq (K := K) hC]
        _ = (1 : L K) := by
              simp [sub_eq_add_neg, add_left_comm, add_comm]
    have h12 : star C * (-(defectLeft C)) + star (defectRight C) * star C = (0 : L K) := by
      calc
        star C * (-(defectLeft C)) + star (defectRight C) * star C
            = -(star C * defectLeft C) + defectRight C * star C := by
                simp [hDstar]
        _ = 0 := by rw [star_defect_intertwine (K := K) hC]; simp
    have h21 : star (-(defectLeft C)) * C + star (star C) * defectRight C = (0 : L K) := by
      calc
        star (-(defectLeft C)) * C + star (star C) * defectRight C
            = -(defectLeft C * C) + C * defectRight C := by
                simp [hEstar]
        _ = 0 := by rw [defect_intertwine (K := K) hC]; simp
    have h22 :
        star (-(defectLeft C)) * (-(defectLeft C)) + star (star C) * star C = (1 : L K) := by
      calc
        star (-(defectLeft C)) * (-(defectLeft C)) + star (star C) * star C
            = defectLeft C * defectLeft C + C * star C := by
                simp [hEstar]
        _ = ((1 : L K) - C * star C) + C * star C := by
              rw [defectLeft_sq (K := K) hC]
        _ = (1 : L K) := by
              simp [sub_eq_add_neg, add_left_comm, add_comm]
    rw [h11, h12, h21, h22, blockCLM_one]
  · change U * star U = (1 : L (WithLp 2 (K × K)))
    dsimp [U]
    rw [blockCLM_star, blockCLM_mul]
    have h11 : C * star C + -(defectLeft C) * star (-(defectLeft C)) = (1 : L K) := by
      calc
        C * star C + -(defectLeft C) * star (-(defectLeft C))
            = C * star C + defectLeft C * defectLeft C := by
                simp [hEstar]
        _ = C * star C + ((1 : L K) - C * star C) := by
              rw [defectLeft_sq (K := K) hC]
        _ = (1 : L K) := by
              simp [sub_eq_add_neg, add_left_comm, add_comm]
    have h12 : C * star (defectRight C) + -(defectLeft C) * star (star C) = (0 : L K) := by
      calc
        C * star (defectRight C) + -(defectLeft C) * star (star C)
            = C * defectRight C - defectLeft C * C := by
                simp [hDstar, sub_eq_add_neg]
        _ = 0 := by rw [defect_intertwine (K := K) hC]; simp
    have h21 : defectRight C * star C + star C * star (-(defectLeft C)) = (0 : L K) := by
      calc
        defectRight C * star C + star C * star (-(defectLeft C))
            = defectRight C * star C - star C * defectLeft C := by
                simp [hEstar, sub_eq_add_neg]
        _ = 0 := by rw [star_defect_intertwine (K := K) hC]; simp
    have h22 :
        defectRight C * star (defectRight C) + star C * star (star C) = (1 : L K) := by
      calc
        defectRight C * star (defectRight C) + star C * star (star C)
            = defectRight C * defectRight C + star C * C := by
                simp [hDstar]
        _ = ((1 : L K) - star C * C) + star C * C := by
              rw [defectRight_sq (K := K) hC]
        _ = (1 : L K) := by
              simp [sub_eq_add_neg, add_left_comm, add_comm]
    rw [h11, h12, h21, h22, blockCLM_one]
end HansenPedersen.ConvexityCharacterization
