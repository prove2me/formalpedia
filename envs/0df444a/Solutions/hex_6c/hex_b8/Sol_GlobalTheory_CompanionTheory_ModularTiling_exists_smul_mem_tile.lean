-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModularTiling.exists_smul_mem_tile
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:35.915002+00:00
-- url     : https://prove2.me/submissions/aa606f2f-7e65-4437-aa30-643fce383157

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero
import Theorems.hex_f0.hex_f1.Thm_GlobalTheory_CompanionTheory_ModularTiling_mem_tile_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularGroup CongruenceSubgroup Complex
open scoped MatrixGroups Modular Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModularTiling
attribute [local instance] countableSL
variable (Γ : Subgroup SL(2, ℤ))
variable {Γ}
namespace GlobalTheory.CompanionTheory.ModularTiling
theorem _root_.solution (z : ℍ) : ∃ γ : Γ, (γ : SL(2, ℤ)) • z ∈ tile Γ := by
  obtain ⟨g, hg⟩ := exists_smul_mem_fd z
  have hmem : (Quotient.out (QuotientGroup.mk g : SL(2, ℤ) ⧸ Γ) : SL(2, ℤ))⁻¹ * g ∈ Γ := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  refine ⟨⟨_, hmem⟩, mem_tile_iff.2 ⟨QuotientGroup.mk g, ?_⟩⟩
  show Quotient.out (QuotientGroup.mk g : SL(2, ℤ) ⧸ Γ) •
    ((Quotient.out (QuotientGroup.mk g : SL(2, ℤ) ⧸ Γ) : SL(2, ℤ))⁻¹ * g) • z ∈ 𝒟
  rw [smul_smul, mul_inv_cancel_left]
  exact hg
end GlobalTheory.CompanionTheory.ModularTiling
