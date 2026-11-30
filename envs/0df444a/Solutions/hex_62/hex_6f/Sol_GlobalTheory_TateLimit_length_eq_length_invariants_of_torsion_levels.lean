-- Prove2me | solution 1 for GlobalTheory.TateLimit.length_eq_length_invariants_of_torsion_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:48:41.497041+00:00
-- url     : https://prove2.me/submissions/3cb790ac-7f8f-4e8f-a4ee-295f166f4b95

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_95.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsPrimitiveRootPow_85cddf4c39d1fc1a
import Definitions.hex_54.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DecompositionGroupMulEquivLocalGaloisCyclotomicStatement
import Definitions.hex_8e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowNStatement
import Definitions.hex_59.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntLengthEqOfCardQuotientEqCardSubmoduleStatement
import Definitions.hex_e6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTorsionFreeOfCardQuotientPowStatement
import Definitions.hex_77.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntModuleFiniteOfSeparatedOfFiniteQuotientAStatement
import Definitions.hex_be.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QzTorsionZmodEmbeddingStatement
import Definitions.hex_64.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoboundaryOfSubsingletonContCohomologyThreStatement
import Definitions.hex_aa.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCardStatement
import Definitions.hex_cd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContCohomologyTransportMulEquivStatement
import Definitions.hex_4a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundaryStatement
import Definitions.hex_35.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModLThreeCocycleConditionStatement
import Definitions.hex_aa.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisibleStatement
import Definitions.hex_39.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sha1TorsionLevelFiltrationStatement
import Definitions.hex_6b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCardCokerKerPadicModPowStatement
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Theorems.hex_dd.hex_3b.Thm_GlobalTheory_TateLimit_lpow_anti
import Theorems.hex_d8.hex_a1.Thm_GlobalTheory_TateLimit_lpow_sep
import Theorems.hex_aa.hex_c3.Thm_GlobalTheory_T_padicInt_length_eq_of_card_quotient_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.TateLimit
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
namespace GlobalTheory.TateLimit
theorem _root_.solution {X : Type} [AddCommGroup X] [Module ℤ_[l] X] [Module.Finite ℤ_[l] X]
    {A : Type} [AddCommGroup A] [Module ℤ_[l] A] (σ : Representation ℤ_[l] Γ A)
    (hA : ∀ a : A, ∃ r : ℕ, (l : ℤ_[l]) ^ r • a = 0)
    (N : ℕ → Type) [∀ r, AddCommGroup (N r)] [∀ r, Module (ZMod (l ^ r)) (N r)] [∀ r, Finite (N r)]
    (τ : ∀ r, Representation (ZMod (l ^ r)) Γ (N r)) (ι : ∀ r, N r →+ A)
    (hι : ∀ r, Function.Injective (ι r))
    (hr : ∀ r (a : A), (l : ℤ_[l]) ^ r • a = 0 ↔ a ∈ Set.range (ι r))
    (he : ∀ r g n, ι r (τ r g n) = σ g (ι r n))
    (hc : ∀ r, 0 < r → Nat.card (X ⧸ lpow l X r) = Nat.card (H0 (τ r))) :
    Module.length ℤ_[l] X = Module.length ℤ_[l] (H0 σ) := by
  refine GlobalTheory.T.padicInt_length_eq_of_card_quotient_eq l X (H0 σ) (lpow l X)
    (fun r => Submodule.torsionBy ℤ_[l] (H0 σ) ((l : ℤ_[l]) ^ r)) 1 (lpow_anti X) (lpow_sep X)
    (fun r s h => Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow _ h))
    (fun y => (hA y.1).imp fun r h => Subtype.ext h) fun r h => ?_
  let f : H0 (τ r) → Submodule.torsionBy ℤ_[l] (H0 σ) ((l : ℤ_[l]) ^ r) := fun n =>
    ⟨⟨ι r n.1, fun g => by rw [← he, n.2 g]⟩, Subtype.ext ((hr r _).2 ⟨n.1, rfl⟩)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (hι r (congrArg (fun x => x.1.1) h)), fun a => ?_⟩
    obtain ⟨n, hn⟩ := (hr r a.1.1).1 (congrArg Subtype.val a.2)
    exact ⟨⟨n, fun g => hι r (by rw [he, hn, a.1.2 g])⟩, Subtype.ext (Subtype.ext hn)⟩
  exact ⟨Finite.of_surjective f hf.2, (hc r h).trans (Nat.card_eq_of_bijective f hf)⟩
end GlobalTheory.TateLimit
