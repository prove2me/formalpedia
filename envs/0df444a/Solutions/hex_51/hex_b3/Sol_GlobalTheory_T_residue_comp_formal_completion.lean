-- Prove2me | solution 1 for GlobalTheory.T.residue_comp_formal_completion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:50:29.365706+00:00
-- url     : https://prove2.me/submissions/f091050c-0a02-4651-984f-65b810fca469

import Mathlib
import Definitions.hex_b0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueCompFormalCompletion
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_8d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueCompFormalCompletionStatement
import Theorems.hex_63.hex_29.Thm_GlobalTheory_LocalChart_exists_localised_base_change

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
theorem solution : ∀ (A B R : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [CommRing B] [IsDomain B] [IsLocalRing B] [CommRing R] [IsDomain R] [IsLocalRing R] (f : A →+* B) (g : A →+* R), IsNoetherianRing A → IsNoetherianRing R → Algebra.EssFiniteType ℤ B → IsLocalHom f → Function.Injective f → (∀ b : B, ∃ a s : A, f s ≠ 0 ∧ f s * b = f a) → IsLocalHom g → GlobalTheory.Toroidal.IsEtaleCompletion g → ((IsLocalRing.residue R).comp g).FormallyUnramified → ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : IsLocalRing C) (φ : R →+* C) (ψ : B →+* C), IsNoetherianRing C ∧ IsLocalHom φ ∧ Function.Injective φ ∧ IsLocalHom ψ ∧ Function.Injective ψ ∧ ψ.Flat ∧ (IsLocalRing.maximalIdeal B).map ψ = IsLocalRing.maximalIdeal C ∧ ((IsLocalRing.residue C).comp ψ).Finite ∧ ((IsLocalRing.residue C).comp ψ).FormallyUnramified ∧ ψ.comp f = φ.comp g := by
  first | exact @GlobalTheory.LocalChart.exists_localised_base_change | exact GlobalTheory.LocalChart.exists_localised_base_change | (intros; apply GlobalTheory.LocalChart.exists_localised_base_change <;> assumption)
