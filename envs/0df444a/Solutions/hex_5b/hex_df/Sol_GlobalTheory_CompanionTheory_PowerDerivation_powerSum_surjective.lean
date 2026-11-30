-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PowerDerivation.powerSum_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:35.540659+00:00
-- url     : https://prove2.me/submissions/80e20689-1494-4529-9c7f-3386de052a83

import Mathlib
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRank
import Theorems.hex_e6.hex_5a.Thm_GlobalTheory_CompanionTheory_PowerDerivation_exists_natCast_of_pow_eq
import Theorems.hex_6f.hex_a7.Thm_GlobalTheory_CompanionTheory_PowerDerivation_iSup_eigenspace_eq_top
import Theorems.hex_63.hex_f4.Thm_GlobalTheory_CompanionTheory_PowerDerivation_derivation_inv_pow_of_eq
import Theorems.hex_ff.hex_0f.Thm_GlobalTheory_CompanionTheory_PowerDerivation_powerSum_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PowerDerivation
open Polynomial
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
namespace GlobalTheory.CompanionTheory.PowerDerivation
theorem _root_.solution [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    [Module.Finite k R] (D : Derivation k R R) (hD : ∀ a : R, (⇑D)^[p] a = D a) {z w : R}
    (hz : D z = z) (hw : z * w = 1) : Function.Surjective (powerSum D z p) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← iSup_eigenspace_eq_top k p R (D : R →ₗ[k] R) hD, iSup_le_iff]
  intro μ v hv
  by_cases hv0 : v = 0
  · rw [hv0]; exact Submodule.zero_mem _
  have hev : Module.End.HasEigenvector (D : R →ₗ[k] R) μ v := ⟨hv, hv0⟩
  have hμ : μ ^ p = μ := by
    have h1 := hev.pow_apply p
    rw [Module.End.pow_apply] at h1
    have h2 : (⇑(D : R →ₗ[k] R))^[p] v = D v := hD v
    rw [h2] at h1
    have h3 : D v = μ • v := Module.End.mem_eigenspace_iff.1 hv
    rw [h3] at h1
    exact (smul_left_injective k hv0 h1).symm
  obtain ⟨i, hi, rfl⟩ := exists_natCast_of_pow_eq k p μ hμ
  have h3 : D v = (i : R) * v := by
    rw [show D v = ((i : ℕ) : k) • v from Module.End.mem_eigenspace_iff.1 hv,
      Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have hx : v * w ^ i ∈ LinearMap.ker (D : R →ₗ[k] R) := by
    change D (v * w ^ i) = 0
    rw [D.leibniz, derivation_inv_pow_of_eq D hz hw, h3]
    simp only [smul_eq_mul]
    ring
  refine ⟨Pi.single ⟨i, hi⟩ ⟨v * w ^ i, hx⟩, ?_⟩
  rw [powerSum_single]
  change v * w ^ i * z ^ i = v
  rw [mul_assoc, ← mul_pow, mul_comm w z, hw, one_pow, mul_one]
end GlobalTheory.CompanionTheory.PowerDerivation
