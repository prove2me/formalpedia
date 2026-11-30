-- Prove2me | solution 1 for GlobalTheory.ConstHT.cot_eq_zero_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:11:24.867946+00:00
-- url     : https://prove2.me/submissions/fd7e5051-0edb-40d1-bba1-65be56852d9e

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantPDivGroupOmegaTrivialHodgeTateBasis
import Theorems.hex_19.hex_c0.Thm_GlobalTheory_ConstHT_exists_eq_apply_of_algHom
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstHT
namespace GlobalTheory.ConstHT
theorem _root_.solution {O A : Type} [CommRing O] [IsDomain O] [CommRing A] [Bialgebra O A]
    {N : ℕ} (e : A ≃ₐ[O] (Fin N → O)) (w : Cot O A) : w = 0 := by
  obtain ⟨a, rfl⟩ := AugCot.d_surjective _ w
  obtain ⟨k, hk⟩ := exists_eq_apply_of_algHom ((counitAlgHom O A).comp (e.symm : (Fin N → O) →ₐ[O] A))
  have he : ∀ x, counitAlgHom O A x = e x k := fun x => by
    have := hk (e x)
    simpa using this
  set b := a - algebraMap O A (counitAlgHom O A a) with hbdef
  set c := e.symm (1 - Pi.single k 1) with hcdef
  have hb : counitAlgHom O A b = 0 := by simp [b]
  have hc : counitAlgHom O A c = 0 := by rw [he]; simp [c]
  have hbc : b = b * c := e.injective <| funext fun j => by
    rw [map_mul, Pi.mul_apply]
    by_cases hj : j = k
    · subst hj
      rw [← he, ← he, hb, zero_mul]
    · simp [c, hj]
  have h : AugCot.d (counitAlgHom O A) b = 0 := by
    rw [hbc, AugCot.d_mul, hb, hc, zero_smul, zero_smul, add_zero]
  rwa [hbdef, map_sub, AugCot.d_algebraMap, sub_zero] at h
end GlobalTheory.ConstHT
