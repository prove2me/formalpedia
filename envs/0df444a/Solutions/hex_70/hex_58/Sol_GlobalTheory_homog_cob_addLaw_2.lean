-- Prove2me | solution 2 for GlobalTheory.homog_cob_addLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:08.314615+00:00
-- url     : https://prove2.me/submissions/b07f8005-337a-4e35-be47-be276dd8c965

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
import Theorems.hex_ce.hex_80.Thm_GlobalTheory_HomogCob_coeff_cob1_addLaw_eq_zero_of_degree_ne
import Theorems.hex_6c.hex_1a.Thm_GlobalTheory_HomogCob_coeff_cob2_addLaw_eq_zero_of_degree_ne
import Theorems.hex_a9.hex_e5.Thm_GlobalTheory_HomogCob_coeff_swap_eq
import Theorems.hex_e7.hex_36.Thm_GlobalTheory_HomogCob_coeff_cob1_additive_law_mixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d N : ℕ), (∀ f : MvPowerSeries (Fin d) R, (∀ α : Fin d →₀ ℕ, α.degree ≠ N → coeff α f = 0) → ∀ γ : Fin d ⊕ Fin d →₀ ℕ, γ.degree ≠ N → coeff γ (cob1 (addLaw R d) f) = 0) ∧ (∀ c : MvPowerSeries (Fin d ⊕ Fin d) R, (∀ α : Fin d ⊕ Fin d →₀ ℕ, α.degree ≠ N → coeff α c = 0) → ∀ γ : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ, γ.degree ≠ N → coeff γ (cob2 (addLaw R d) c) = 0) ∧ (∀ (c : MvPowerSeries (Fin d ⊕ Fin d) R) (γ : Fin d ⊕ Fin d →₀ ℕ), coeff γ (swap c) = coeff (γ.mapDomain Sum.swap) c) ∧ ∀ (f : MvPowerSeries (Fin d) R) (β : Fin d →₀ ℕ) (i : Fin d), β ≠ 0 → coeff (β.mapDomain Sum.inl + Finsupp.single (Sum.inr i) 1) (cob1 (addLaw R d) f) = ((β i + 1 : ℕ) : R) * coeff (β + Finsupp.single i 1) f :=
  fun _ _ d N => ⟨GlobalTheory.HomogCob.coeff_cob1_addLaw_eq_zero_of_degree_ne d N, GlobalTheory.HomogCob.coeff_cob2_addLaw_eq_zero_of_degree_ne d N, GlobalTheory.HomogCob.coeff_swap_eq d,
    GlobalTheory.HomogCob.coeff_cob1_additive_law_mixed d⟩
end GlobalTheory
