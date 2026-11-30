-- Prove2me | solution 1 for GlobalTheory.exists_integral_idempotent_of_not_dvd_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:42:00.505321+00:00
-- url     : https://prove2.me/submissions/cf538825-295c-4ff2-9aef-e729e6d88cc6

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombination
import Theorems.hex_8b.hex_cf.Thm_GlobalTheory_norm_le_one_of_isIntegral_int_ultrametric
import Theorems.hex_f7.hex_23.Thm_GlobalTheory_norm_intCast_eq_one_of_prime_not_dvd_ultrametric
import Theorems.hex_bf.hex_bd.Thm_GlobalTheory_sum_adjugate_traceMatrix_embeddings

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (p : ℕ), p.Prime → ‖(p : C)‖ < 1 → ¬ p ∣ (NumberField.discr E).natAbs → ∀ σ : E →+* C, ∃ (n : ℕ) (a : Fin n → 𝓞 E) (c : Fin n → C), (∀ j, ‖c j‖ ≤ 1) ∧ ∑ j, c j * σ (a j : E) = 1 ∧ ∀ φ : E →+* C, φ ≠ σ → ∑ j, c j * φ (a j : E) = 0 := by
  classical
  intro E _ _ C _ _ p hp hpn hd σ
  haveI : CharZero C := σ.charZero_iff σ.injective |>.1 inferInstance
  have hD1 : ‖(discr E : C)‖ = 1 := norm_intCast_eq_one_of_prime_not_dvd_ultrametric hp hpn hd
  have hD : (discr E : C) ≠ 0 := by exact_mod_cast discr_ne_zero E
  set b := RingOfIntegers.basis E with hb
  set G := Algebra.traceMatrix ℤ b with hG
  let c : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → C :=
    fun j => (discr E : C)⁻¹ * ∑ k, (G.adjugate j k : C) * σ (b k : E)
  have key : ∀ φ : E →+* C, ∑ j, c j * φ (b j : E) = if φ = σ then 1 else 0 := by
    intro φ
    let ι : C →+* AlgebraicClosure C := algebraMap _ _
    have h := sum_adjugate_traceMatrix_embeddings E (AlgebraicClosure C)
      (ι.comp σ).toRatAlgHom (ι.comp φ).toRatAlgHom
    have hiff : (ι.comp φ).toRatAlgHom = (ι.comp σ).toRatAlgHom ↔ φ = σ := by
      constructor
      · intro hh
        ext x
        exact ι.injective (DFunLike.congr_fun hh x)
      · rintro rfl; rfl
    have h' : ∑ j, (∑ k, (G.adjugate j k : C) * σ (b k : E)) * φ (b j : E)
        = if φ = σ then (discr E : C) else 0 := by
      apply ι.injective
      simp only [hiff] at h
      simp only [map_sum, map_mul, map_intCast, apply_ite ι, map_zero]
      convert h using 2
      rfl
    simp only [c, mul_assoc, ← Finset.mul_sum, h']
    split_ifs
    · exact inv_mul_cancel₀ hD
    · exact mul_zero _
  let e := (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (𝓞 E))).symm
  refine ⟨_, fun j => b (e j), fun j => c (e j), fun j => ?_, ?_, fun φ hφ => ?_⟩
  · simp only [c]
    rw [norm_mul, norm_inv, hD1, inv_one, one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul]
    refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one C _) (norm_nonneg _) ?_
    exact norm_le_one_of_isIntegral_int_ultrametric
      ((RingOfIntegers.isIntegral_coe (b k)).map σ.toIntAlgHom)
  · rw [e.sum_comp (fun j => c j * σ (b j : E)), key, if_pos rfl]
  · rw [e.sum_comp (fun j => c j * φ (b j : E)), key, if_neg hφ]
end GlobalTheory
