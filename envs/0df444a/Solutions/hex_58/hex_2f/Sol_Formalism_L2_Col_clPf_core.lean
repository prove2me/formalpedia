-- Prove2me | solution 1 for Formalism.L2.Col.clPf_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:42.703977+00:00
-- url     : https://prove2.me/submissions/e2979341-628a-4a97-b2c3-58182d9cccb5

import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Theorems.hex_1a.hex_8f.Thm_Formalism_L2_Col_clPf_pat_mulL
import Theorems.hex_9c.hex_00.Thm_Formalism_L2_Col_clPf_pat_mulR
import Theorems.hex_0c.hex_11.Thm_Formalism_L2_Col_clPf_S_mulL
import Theorems.hex_86.hex_a2.Thm_Formalism_L2_Col_clPf_S_mulR
import Theorems.hex_33.hex_84.Thm_Formalism_L2_Col_clPf_blk_mulL
import Theorems.hex_07.hex_e0.Thm_Formalism_L2_Col_clPf_blk_mulR
import Theorems.hex_cf.hex_b4.Thm_Formalism_L2_Col_clPf_top_mulL
import Theorems.hex_cd.hex_fa.Thm_Formalism_L2_Col_clPf_top_mul
import Theorems.hex_00.hex_c5.Thm_Formalism_L2_Col_clPf_det_split
import Theorems.hex_28.hex_4d.Thm_Formalism_L2_Col_clPfUV_mul
import Theorems.hex_9a.hex_f9.Thm_Formalism_L2_Col_clPfUV_ne
import Theorems.hex_84.hex_46.Thm_Formalism_L2_Col_clPf_alg
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {k : Type} [CommRing k] {k₀ rS r t : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hr : k₀ + rS < r) (ht : 0 < t) {A J : ℕ} (hA : A = r + J * t) {K : Type} [Field K] (ψ₀ : AddChar k K)
    (χ : ℕ → kˣ →* Kˣ) {G X C : ℕ → ℕ → k} (hG : clPfPat k₀ rS r t (A + t) (A + t) G) (hX : clPfPat k₀ rS r t (A + t) A X)
    (hC : clPfPat k₀ rS r t A A C) (hGu : IsUnit (clPfTop (A + t) G).det) :
    clPfPat k₀ rS r t (A + t) A (clPfMul A (clPfMul (A + t) G X) C) ∧
      clPfLam ψ₀ χ k₀ r t J (clPfMul A (clPfMul (A + t) G X) C) * (clPfUV (χ J) (clPfTop A (clPfMul A (clPfMul (A + t) G X) C)).det)⁻¹ =
        clPfLam ψ₀ χ k₀ r t (J + 1) G * (clPfUV (χ J) (clPfTop (A + t) G).det)⁻¹ *
          (clPfLam ψ₀ χ k₀ r t J C * (clPfUV (χ J) (clPfTop A C).det)⁻¹) *
            (clPfLam ψ₀ χ k₀ r t J X * (clPfUV (χ J) (clPfTop A X).det)⁻¹) := by
  have hrA : r ≤ A := by rw [hA]; exact Nat.le_add_right _ _
  have hAN : A ≤ A + t := Nat.le_add_right _ _
  have hGX := clPf_pat_mulL hr ht hA hAN hG hX
  refine ⟨clPf_pat_mulR hr hrA hAN hGX hC, ?_⟩
  have hS : clPfS k₀ r (clPfMul A (clPfMul (A + t) G X) C) = clPfS k₀ r G + clPfS k₀ r X + clPfS k₀ r C := by
    rw [clPf_S_mulR hr hrA hAN hGX hC, clPf_S_mulL hr hrA hAN hG hX]
  have hB : ∀ i ∈ Finset.range J, clPfUV (χ i) (diagonalBlockMatrix r t i (clPfMul A (clPfMul (A + t) G X) C)).det =
      clPfUV (χ i) (diagonalBlockMatrix r t i G).det * clPfUV (χ i) (diagonalBlockMatrix r t i X).det * clPfUV (χ i) (diagonalBlockMatrix r t i C).det := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hit : r + i * t + t ≤ A := by
      rw [hA]
      have : (i + 1) * t ≤ J * t := Nat.mul_le_mul_right t hi'
      rw [Nat.add_mul, one_mul] at this
      omega
    rw [clPf_blk_mulR hr ht hAN hGX hC hit, clPf_blk_mulL hr ht hAN hG hX hit, Matrix.det_mul, Matrix.det_mul, clPfUV_mul,
      clPfUV_mul]
  have hT : clPfTop A (clPfMul A (clPfMul (A + t) G X) C) = clPfTop A G * clPfTop A X * clPfTop A C := by
    rw [clPf_top_mul]
    congr 1
    have : clPfTop A (clPfMul (A + t) G X) = clPfTop A (clPfMul A G X) := by
      ext s s'
      exact clPf_top_mulL hAN hX s'.2
    rw [this, clPf_top_mul]
  have hD := clPf_det_split hr ht hA hG
  have hBu : IsUnit (diagonalBlockMatrix r t J G).det := by
    rw [hD] at hGu
    exact isUnit_of_mul_isUnit_right hGu
  have hBn := clPfUV_ne (χ J) hBu
  have e1 : clPfLam ψ₀ χ k₀ r t J (clPfMul A (clPfMul (A + t) G X) C) =
      ψ₀ (clPfS k₀ r G) * ψ₀ (clPfS k₀ r X) * ψ₀ (clPfS k₀ r C) *
        ((∏ i ∈ Finset.range J, clPfUV (χ i) (diagonalBlockMatrix r t i G).det) * (∏ i ∈ Finset.range J, clPfUV (χ i) (diagonalBlockMatrix r t i X).det) *
          ∏ i ∈ Finset.range J, clPfUV (χ i) (diagonalBlockMatrix r t i C).det) := by
    unfold clPfLam
    rw [hS, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Finset.prod_congr rfl hB, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have e2 : clPfUV (χ J) (clPfTop A (clPfMul A (clPfMul (A + t) G X) C)).det =
      clPfUV (χ J) (clPfTop A G).det * clPfUV (χ J) (clPfTop A X).det * clPfUV (χ J) (clPfTop A C).det := by
    rw [hT, Matrix.det_mul, Matrix.det_mul, clPfUV_mul, clPfUV_mul]
  have e3 : clPfLam ψ₀ χ k₀ r t (J + 1) G =
      ψ₀ (clPfS k₀ r G) * ((∏ i ∈ Finset.range J, clPfUV (χ i) (diagonalBlockMatrix r t i G).det) * clPfUV (χ J) (diagonalBlockMatrix r t J G).det) := by
    unfold clPfLam
    rw [Finset.prod_range_succ]
  have e4 : clPfUV (χ J) (clPfTop (A + t) G).det = clPfUV (χ J) (clPfTop A G).det * clPfUV (χ J) (diagonalBlockMatrix r t J G).det := by
    rw [hD, clPfUV_mul]
  rw [e1, e2, e3, e4]
  unfold clPfLam
  exact clPf_alg _ _ _ _ _ _ _ _ _ _ hBn
end Formalism.L2.Col
