-- Prove2me | solution 1 for KKP.normalizeVector_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:25.264117+00:00
-- url     : https://prove2.me/submissions/92935cd1-f855-4fd3-b907-2bab13fd9b5e

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution {n : Type*} [Fintype n] (u : n → ℝ) (hu : 0 < u ⬝ᵥ u) :
    normalizeVector u ⬝ᵥ normalizeVector u = 1 := by
  simp only [normalizeVector, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hu.le,
    inv_mul_cancel₀ (ne_of_gt hu)]
end KKP
