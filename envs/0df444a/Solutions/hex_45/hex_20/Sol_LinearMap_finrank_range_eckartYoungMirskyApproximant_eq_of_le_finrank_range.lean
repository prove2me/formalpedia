-- Prove2me | solution 1 for LinearMap.finrank_range_eckartYoungMirskyApproximant_eq_of_le_finrank_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:48:38.540019+00:00
-- url     : https://prove2.me/submissions/28f098e8-496a-4bf7-bff7-184ffb8bac6a

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_d4.hex_d7.Thm_LinearMap_finrank_range_eckartYoungMirskyApproximant_le
import Theorems.hex_44.hex_c7.Thm_LinearMap_IsSymmetric_finrank_leadingEigenSubspace
import Theorems.hex_c8.hex_1b.Thm_LinearMap_singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace
import Theorems.hex_ca.hex_b6.Thm_Matrix_singularValues_pos_iff_lt_finrank_range
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
namespace LinearMap
theorem _root_.solution
    (T : E →ₗ[𝕜] F) {d k : ℕ} (hd : finrank 𝕜 E = d)
    (hkdim : k ≤ d) (hk : k ≤ finrank 𝕜 T.range) :
    finrank 𝕜 (T.eckartYoungMirskyApproximant hd hkdim).range = k := by
  by_cases hk0 : k = 0
  · have hle := finrank_range_eckartYoungMirskyApproximant_le T hd hkdim
    omega
  let L : Submodule 𝕜 E := T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hd hkdim
  haveI : CompleteSpace L := FiniteDimensional.complete 𝕜 L
  let TL : L →ₗ[𝕜] F := T.comp L.subtype
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hTLinj : Function.Injective TL := by
    intro x y hxy
    apply Subtype.ext
    let z : E := (x : E) - (y : E)
    have hzL : z ∈ L := by
      dsimp [z]
      exact L.sub_mem x.property y.property
    have hTz : T z = 0 := by
      have hsub : TL (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      simpa [TL, z] using hsub
    have hz0 : z = 0 := by
      by_contra hz_ne
      let i : Fin d := ⟨k - 1, by omega⟩
      have hi_succ : i.1 + 1 = k := by
        simp [i, Nat.sub_add_cancel hkpos]
      have hsing_pos : 0 < T.singularValues i := by
        rw [T.singularValues_pos_iff_lt_finrank_range]
        have hi_lt_k : (i : ℕ) < k := by
          simp [i, Nat.sub_lt hkpos Nat.zero_lt_one]
        exact hi_lt_k.trans_le hk
      have hsing_le : T.singularValues i ≤ singularQuotient T z := by
        have hzLeading :
            z ∈
              T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hd
                (Nat.succ_le_of_lt i.2) := by
          simpa [L, hi_succ] using hzL
        exact singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace
          T hd i hzLeading hz_ne
      have hquot_zero : singularQuotient T z = 0 := by
        unfold singularQuotient
        rw [hTz, norm_zero, zero_div]
      have : 0 < singularQuotient T z := hsing_pos.trans_le hsing_le
      rw [hquot_zero] at this
      exact (lt_irrefl (0 : ℝ)) this
    simpa [z] using sub_eq_zero.mp hz0
  have hTLrange : LinearMap.range TL = L.map T := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  unfold eckartYoungMirskyApproximant
  change finrank 𝕜 (LinearMap.range (T.comp ((L.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E))) = k
  rw [LinearMap.range_comp, Submodule.range_starProjection]
  calc
    finrank 𝕜 (L.map T) = finrank 𝕜 (LinearMap.range TL) := by rw [hTLrange]
    _ = finrank 𝕜 L := LinearMap.finrank_range_of_inj hTLinj
    _ = k := T.isSymmetric_adjoint_comp_self.finrank_leadingEigenSubspace hd hkdim
end LinearMap
