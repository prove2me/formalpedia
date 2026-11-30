-- Prove2me | solution 1 for GlobalTheory.SelmerFlat.extCond_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:46:39.235129+00:00
-- url     : https://prove2.me/submissions/1b22f392-2fd8-44b2-97f5-8952f09c8aba

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Theorems.hex_84.hex_18.Thm_GlobalTheory_SelmerFlat_Comp_span_p
import Theorems.hex_1b.hex_4b.Thm_GlobalTheory_SelmerFlat_kog_tors
import Theorems.hex_ec.hex_d5.Thm_P2M_GlobalTheory_SelmerFlat_pushKO_comp__67239b15604e
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {O₀ O O' : Type} [CommRing O₀] [IsDomain O₀] [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O']
  [Algebra O O'] (f : O₀ →+* O) (hf : Function.Injective f) (hg : Function.Injective (algebraMap O O'))
  {ι : Type} {b : ι → O'} {k : ℕ} (S : Comp O b (KOG O k) (KOG O' k))
  (hS : S.inc = (pushKO (algebraMap O O') hg k).toAddMonoidHom)
  {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  (ρ₀ : Representation O₀ Γ (KOG O₀ k)) (L₀ : Submodule O₀ (H1 ρ₀))
  {ρ : Representation O Γ (KOG O k)} {ρ' : Representation O' Γ (KOG O' k)}
include hS
namespace GlobalTheory.SelmerFlat
theorem _root_.solution [CompactSpace Γ] (hb : Gen O b) (a : ι)
    (hp : ∀ g m, S.p a (ρ' g m) = ρ g (S.p a m)) (x : H1 ρ')
    (hx : x ∈ extCond ((algebraMap O O').comp f) (hg.comp hf) ρ₀ L₀ ρ') :
    mapH (S.p a) hp x ∈ extCond f hf ρ₀ L₀ ρ := by
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨mapZ (S.p a) hp z, S.span_p hb ?_ hz a, rfl⟩
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨_, ⟨c, hc, rfl⟩, funext fun g => ?_, tors_of_finite kog_tors (finite_range ?_)⟩
  · rw [pushKO_comp' f hf _ hg, hS]
    rfl
  · exact (continuous_of_discreteTopology (f := pushKO f hf k)).comp c.2.1
end GlobalTheory.SelmerFlat
