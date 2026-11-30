-- Prove2me | solution 1 for GlobalTheory.SmGL.IndTensor.tensorMap_piTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:55:41.636072+00:00
-- url     : https://prove2.me/submissions/6ca0b4b1-af63-48ba-8999-cb37f5d1c627

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedInductionProductParabolicPiTensor
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.IndDual
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.IndTensor
variable {α : Type} [Fintype α] {G V : α → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {P : ∀ i, Subgroup (G i)} (τ : ∀ i, Representation ℂ (P i) (V i))
variable (ρ : Representation ℂ (Subgroup.pi Set.univ P) (⨂[ℂ] i, V i))
  (hρ : ∀ p, ρ p = piTensor τ fun i => ⟨p.1 i, p.2 i trivial⟩)
namespace GlobalTheory.SmGL.IndTensor
theorem _root_.solution (g : ∀ i, G i) (t : ⨂[ℂ] i, smoothPart (ind (P i) (τ i))) :
    tensorMap τ ρ hρ (piTensor (fun i => smInd (P i) (τ i)) g t) =
      smInd _ ρ g (tensorMap τ ρ hρ t) :=
  Subtype.ext (Subtype.ext (funext fun x => (map_ev_right τ x g t).symm))
end GlobalTheory.SmGL.IndTensor
