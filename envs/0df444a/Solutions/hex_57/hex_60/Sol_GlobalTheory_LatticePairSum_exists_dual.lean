-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:12:36.229338+00:00
-- url     : https://prove2.me/submissions/3d795ca2-2e27-47c4-ac50-ee1011d734e6

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
import Theorems.hex_6e.hex_71.Thm_GlobalTheory_LatticePairSum_incl_injective
import Theorems.hex_19.hex_78.Thm_GlobalTheory_LatticePairSum_stdLat_eq_range
import Theorems.hex_35.hex_56.Thm_GlobalTheory_LatticePairSum_mem_lat
import Theorems.hex_cc.hex_a8.Thm_GlobalTheory_LatticePairSum_map_mulVec_incl
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_LatticePairSum_exists_int_matrix
import Theorems.hex_34.hex_87.Thm_GlobalTheory_LatticePairSum_relIndex_stdLat
import Theorems.hex_b5.hex_e9.Thm_GlobalTheory_LatticePairSum_det_map_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.LatticePairSum
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
omit [IsDiscreteValuationRing O]
namespace GlobalTheory.LatticePairSum
theorem _root_.solution (B : Matrix (Fin r) (Fin r) O) (hB : B.det ≠ 0) (g : GL (Fin r) K)
    (h : (lat O K (g : Matrix (Fin r) (Fin r) K)).comap (incl O K r) =
      LinearMap.range B.mulVecLin) :
    ∃ A : Matrix (Fin r) (Fin r) O,
      A.map (algebraMap O K) =
        ((g⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) * B.map (algebraMap O K) ∧
      A.det ≠ 0 ∧
      (stdLat O K r).toAddSubgroup.relIndex
          (lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup =
        (LinearMap.range A.mulVecLin).toAddSubgroup.index := by
  have hGi : ((g⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) * (g : Matrix (Fin r) (Fin r) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hGG : (g : Matrix (Fin r) (Fin r) K) * ((g⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  generalize hG : (g : Matrix (Fin r) (Fin r) K) = G at *
  generalize hGinv : ((g⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) = Gi at *
  have hle : lat O K (Gi * B.map (algebraMap O K)) ≤ stdLat O K r := by
    intro v hv
    obtain ⟨x, rfl⟩ := mem_lat.1 hv
    have h1 : B.mulVec x ∈ (lat O K G).comap (incl O K r) := by
      rw [h]; exact ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := mem_lat.1 (Submodule.mem_comap.1 h1)
    rw [stdLat_eq_range]
    refine ⟨y, ?_⟩
    rw [← Matrix.mulVec_mulVec, map_mulVec_incl, ← hy, Matrix.mulVec_mulVec, hGi,
      Matrix.one_mulVec]
  obtain ⟨A, hA⟩ := exists_int_matrix _ hle
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 : (A.map (algebraMap O K)).det = algebraMap O K A.det :=
      (RingHom.map_det (algebraMap O K) A).symm
    rw [h0, map_zero, hA, Matrix.det_mul] at h1
    have h2 : Gi.det ≠ 0 := by
      intro h3
      have := congrArg Matrix.det hGi
      rw [Matrix.det_mul, h3, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    exact (mul_ne_zero h2 (det_map_ne_zero B hB)) h1
  refine ⟨A, hA, hdet, ?_⟩
  have hmap : (lat O K G).toAddSubgroup =
      (stdLat O K r).toAddSubgroup.map G.mulVecLin.toAddMonoidHom := by
    ext v
    simp
  rw [hmap, ← AddSubgroup.relIndex_comap, relIndex_stdLat]
  congr 1
  ext x
  simp only [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup,
    LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    rw [stdLat_eq_range] at hx
    obtain ⟨y, hy⟩ := hx
    have h1 : y ∈ (lat O K G).comap (incl O K r) := by
      refine Submodule.mem_comap.2 (mem_lat.2 ⟨x, hy.symm⟩)
    rw [h] at h1
    obtain ⟨z, rfl⟩ := h1
    refine ⟨z, incl_injective (K := K) ?_⟩
    rw [← map_mulVec_incl, hA, ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVecLin_apply, ← map_mulVec_incl (K := K)] at hy
    rw [hy, Matrix.mulVec_mulVec, hGi, Matrix.one_mulVec]
  · rintro ⟨z, rfl⟩
    rw [stdLat_eq_range]
    refine ⟨B.mulVec z, ?_⟩
    rw [← map_mulVec_incl, ← map_mulVec_incl, hA, Matrix.mulVec_mulVec, ← mul_assoc, hGG,
      one_mul]
end GlobalTheory.LatticePairSum
