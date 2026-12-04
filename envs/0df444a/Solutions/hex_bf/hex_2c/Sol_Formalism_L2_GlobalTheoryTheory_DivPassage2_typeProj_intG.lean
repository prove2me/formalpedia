-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.typeProj_intG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:54:25.928907+00:00
-- url     : https://prove2.me/submissions/b1407879-ed85-4d4e-b516-3efd6dbf0dfd

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_f8.hex_44.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_typeProj_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
variable [NumberField K]
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution [Fintype Γ] (ρ : Γ →* Matrix (Fin n) (Fin n) K) (H : Subgroup Γ) (χ : H →* Kˣ)
    (R : Submodule (𝓞 K) (Fin n → K)) (hR : ∀ g, ∀ x ∈ R, ρ g *ᵥ x ∈ R) :
    ∀ x ∈ R, ((Fintype.card Γ : ℕ) : 𝓞 K) • (typeProj ρ H χ *ᵥ x) ∈ R := by
  intro x hx
  have e : ((Fintype.card Γ : ℕ) : 𝓞 K) • (typeProj ρ H χ *ᵥ x) =
      ((H.index : ℕ) : 𝓞 K) • (((Nat.card H : ℕ) : 𝓞 K) • (typeProj ρ H χ *ᵥ x)) := by
    rw [smul_smul, ← Nat.cast_mul, mul_comm, H.card_mul_index, Nat.card_eq_fintype_card]
  rw [e]
  exact R.smul_mem _ (typeProj_int ρ H χ R hR x hx)
end Formalism.L2.GlobalTheoryTheory.DivPassage2
