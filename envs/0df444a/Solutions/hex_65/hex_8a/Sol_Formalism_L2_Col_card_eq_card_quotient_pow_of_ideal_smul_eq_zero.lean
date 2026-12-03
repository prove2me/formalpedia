-- Prove2me | solution 1 for Formalism.L2.Col.card_eq_card_quotient_pow_of_ideal_smul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:32:52.615216+00:00
-- url     : https://prove2.me/submissions/b7c44b10-6ddf-419f-a6d9-5cfed9812b40

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] (Q : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Col
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (𝓞 E) M] [Finite M]
    (hM : ∀ p ∈ Q.asIdeal, ∀ x : M, p • x = 0) : ∃ m, Nat.card M = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ m := by
  haveI : Q.asIdeal.IsMaximal := Q.isMaximal
  letI : Field (𝓞 E ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
  have htor : Module.IsTorsionBySet (𝓞 E) M (Q.asIdeal : Set (𝓞 E)) := by
    intro x a
    exact hM a.1 a.2 x
  letI : Module (𝓞 E ⧸ Q.asIdeal) M := htor.module
  haveI : Module.Finite (𝓞 E ⧸ Q.asIdeal) M := Module.Finite.of_finite
  refine ⟨Module.finrank (𝓞 E ⧸ Q.asIdeal) M, ?_⟩
  rw [Nat.card_congr (Module.finBasis (𝓞 E ⧸ Q.asIdeal) M).equivFun.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
end Formalism.L2.Col
