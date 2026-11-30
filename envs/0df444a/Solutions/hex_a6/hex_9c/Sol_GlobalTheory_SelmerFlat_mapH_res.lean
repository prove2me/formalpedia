-- Prove2me | solution 1 for GlobalTheory.SelmerFlat.mapH_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:34:33.586044+00:00
-- url     : https://prove2.me/submissions/08381f32-a5a9-4933-963a-6ae39f1ec72c

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
variable {O O' : Type} [CommRing O] [CommRing O'] {A A' : Type} [AddCommGroup A] [Module O A]
  [AddCommGroup A'] [Module O' A']
  [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A] [ContinuousConstSMul O A]
  [TopologicalSpace A'] [DiscreteTopology A'] [IsTopologicalAddGroup A'] [ContinuousConstSMul O' A']
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : Representation O Γ A} {ρ' : Representation O' Γ A'}
  (φ : A →+ A') (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m))
namespace GlobalTheory.SelmerFlat
theorem _root_.solution {Δ : Type} [Group Δ] [TopologicalSpace Δ] (θ : Δ →* Γ) (hθ : Continuous θ) (x : H1 ρ) :
    resH1 ρ' θ hθ (mapH φ hφ x) =
      mapH (ρ := ρ.comp θ) (ρ' := ρ'.comp θ) φ (fun g m => hφ (θ g) m) (resH1 ρ θ hθ x) := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl
end GlobalTheory.SelmerFlat
