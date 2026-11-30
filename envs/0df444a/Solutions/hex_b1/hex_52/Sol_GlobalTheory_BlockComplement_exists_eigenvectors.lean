-- Prove2me | solution 1 for GlobalTheory.BlockComplement.exists_eigenvectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:05:35.836934+00:00
-- url     : https://prove2.me/submissions/92498ca2-8e03-47bf-93bd-bcc131276b73

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Theorems.hex_41.hex_57.Thm_GlobalTheory_BlockComplement_IsChar_of_hom
import Theorems.hex_c9.hex_63.Thm_GlobalTheory_BlockComplement_semisimple_iff
import Theorems.hex_57.hex_9b.Thm_GlobalTheory_BlockComplement_semisimple_of_injective
import Theorems.hex_28.hex_14.Thm_GlobalTheory_BlockComplement_trace_eq_add
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_fa.hex_a6.Thm_GlobalTheory_exists_eigenvector_of_trace_eq_add_character
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockComplement
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
variable {K Γ : Type} [Field K] [Group Γ]
namespace GlobalTheory.BlockComplement
theorem _root_.solution {L : Type} [Field L] [CharZero L] (φ : K →+* L) {T : Γ → L} (hT : IsChar T)
    (t : ℕ) : ∀ (χ : Fin t → (Γ →* Kˣ)) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Representation K Γ V), ρ.IsSemisimpleRepresentation →
      (∀ g, φ (LinearMap.trace K V (ρ g)) = T g + ∑ c, φ ((χ c g : Kˣ) : K)) →
      ∃ v : Fin t → V, LinearIndependent K v ∧ ∀ c g, ρ g (v c) = ((χ c g : Kˣ) : K) • v c := by
  induction t with
  | zero => exact fun χ V _ _ _ ρ _ _ => ⟨fun c => c.elim0, linearIndependent_empty_type, fun c => c.elim0⟩
  | succ t ih =>
    intro χ V _ _ _ ρ hρ h
    obtain ⟨ι, _, _, σ, hσ⟩ := hT.add (IsChar.sum Finset.univ
      (fun (c : Fin t) g => φ ((χ c.succ g : Kˣ) : K)) fun c _ =>
        IsChar.of_hom (φ.toMonoidHom.comp ((Units.coeHom K).comp (χ c.succ))))
    obtain ⟨v₀, hv₀, he⟩ := GlobalTheory.exists_eigenvector_of_trace_eq_add_character K L Γ V ι φ ρ σ (χ 0) hρ fun g => by
      rw [h, ← hσ, Fin.sum_univ_succ]; ring
    obtain ⟨C, hC, hc⟩ := (semisimple_iff ρ).1 hρ (K ∙ v₀) fun g x hx => by
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, he]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    let C' : Subrepresentation ρ := ⟨C, fun g v hv => hC g v hv⟩
    obtain ⟨v, hv, hve⟩ := ih (fun c => χ c.succ) C C'.toRepresentation
      (semisimple_of_injective hρ C.subtype C.injective_subtype fun g x => rfl) fun g => by
        have h1 := h g
        rw [trace_eq_add (ρ g) hv₀ (he g) (hC g) hc, map_add, Fin.sum_univ_succ] at h1
        change φ (LinearMap.trace K C ((ρ g).restrict (hC g))) = _
        linear_combination h1
    refine ⟨Fin.cons v₀ fun c => (v c : V), ?_, fun c g => ?_⟩
    · rw [linearIndependent_finCons]
      refine ⟨hv.map' C.subtype C.ker_subtype, fun hm => hv₀ ?_⟩
      refine Submodule.disjoint_def.1 hc.disjoint _ (Submodule.mem_span_singleton_self _) ?_
      refine (Submodule.span_le.2 ?_) hm
      rintro _ ⟨c, rfl⟩
      exact (v c).2
    · refine Fin.cases ?_ (fun c => ?_) c
      · exact he g
      · exact congrArg Subtype.val (hve c g)
end GlobalTheory.BlockComplement
