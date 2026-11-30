-- Prove2me | solution 1 for GlobalTheory.EtaleCoker.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:48:33.502129+00:00
-- url     : https://prove2.me/submissions/e0c9871b-ef5f-4b0d-a471-db6199a1dc34

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraTraceMapOfCokernelKilledByScalarStatement
import Definitions.hex_a7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfTraceOfSmulMemRangeStatement
import Definitions.hex_ec.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationTensorMapInjectiveCokerKilledStatement
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemRangeOfSurjectiveLocalizedMapStatement
import Definitions.hex_9b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfMaximalIdealPowOfLocallySurjectiveStatement
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLengthCokerOfEtalePuncturedSpectrum
import Theorems.hex_2c.hex_69.Thm_GlobalTheory_T_algebra_trace_map_of_cokernel_killed_by_scalar
import Theorems.hex_29.hex_d6.Thm_GlobalTheory_T_exists_smul_mem_range_of_surjective_localized_map
import Theorems.hex_a3.hex_ae.Thm_GlobalTheory_T_localization_tensor_map_injective_coker_killed
import Theorems.hex_c9.hex_22.Thm_GlobalTheory_T_smul_mem_of_maximalIdeal_pow_of_locally_surjective
import Theorems.hex_43.hex_ef.Thm_GlobalTheory_T_surjective_of_injective_of_trace_eq_of_smul_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.EtaleCoker
namespace GlobalTheory.EtaleCoker
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] (A B : Type) [CommRing A] [Algebra R A] [Module.Finite R A] [CommRing B] [Algebra R B] [Module.Finite R B], (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) B)) → ∀ ψ : A →ₐ[R] B, Function.Injective ψ → (∃ s : R, s ≠ 0 ∧ ∀ b : B, s • b ∈ ψ.range) → ∃ k : ℕ, ∀ x ∈ maximalIdeal R ^ k, ∀ b : B, x • b ∈ ψ.range := by
  intro R _ _ _ _ A B _ _ _ _ _ _ hA hB ψ hψ ⟨s, hs, hsb⟩
  obtain ⟨k, hk⟩ := GlobalTheory.T.smul_mem_of_maximalIdeal_pow_of_locally_surjective R B (ψ.range.toSubmodule.restrictScalars R) (fun p hp hpm => by
    haveI := hp
    haveI := hA p hpm
    haveI := hB p hpm
    let S := Localization.AtPrime p
    haveI : Module.Free S (S ⊗[R] A) := Module.free_of_flat_of_isLocalRing
    haveI : Module.Free S (S ⊗[R] B) := Module.free_of_flat_of_isLocalRing
    obtain ⟨h1, h2, h3⟩ := GlobalTheory.T.localization_tensor_map_injective_coker_killed R A B p ψ hψ s hs hsb
    have htr := GlobalTheory.T.algebra_trace_map_of_cokernel_killed_by_scalar S _ _ _ h1 _ h2 h3
    exact GlobalTheory.T.exists_smul_mem_range_of_surjective_localized_map R A B p ψ (GlobalTheory.T.surjective_of_injective_of_trace_eq_of_smul_mem_range S _ _ _ h1 _ h2 h3 htr))
  exact ⟨k, fun x hx b => hk x hx b⟩
end GlobalTheory.EtaleCoker
