-- Prove2me | solution 1 for LinearMap.finrank_range_eckartYoungMirskyApproximant_eq_of_finrank_range_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:27:39.927283+00:00
-- url     : https://prove2.me/submissions/360edc2e-f31c-472f-8f9f-8cc7fc02e93a

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_44.hex_c7.Thm_LinearMap_IsSymmetric_finrank_leadingEigenSubspace


set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
namespace LinearMap
theorem _root_.solution
    (T : E →ₗ[𝕜] F) {n k : ℕ} (hn : finrank 𝕜 E = n)
    (hTfull : finrank 𝕜 T.range = n) (hk : k ≤ n) :
    finrank 𝕜 (T.eckartYoungMirskyApproximant hn hk).range = k := by
  let L : Submodule 𝕜 E := T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hn hk
  haveI : CompleteSpace L := FiniteDimensional.complete 𝕜 L
  have hkerdim : finrank 𝕜 T.ker = 0 := by
    have h := T.finrank_range_add_finrank_ker
    rw [hTfull, hn] at h
    omega
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp hkerdim
  let TL : L →ₗ[𝕜] F := T.comp L.subtype
  have hTLinj : Function.Injective TL := by
    intro x y hxy
    exact Subtype.ext (hinj hxy)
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
    _ = k := T.isSymmetric_adjoint_comp_self.finrank_leadingEigenSubspace hn hk
end LinearMap
