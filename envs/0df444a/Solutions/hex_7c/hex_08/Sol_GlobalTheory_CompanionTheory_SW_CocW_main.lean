-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.CocW.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:52:37.195244+00:00
-- url     : https://prove2.me/submissions/c99937c4-e335-4153-ac45-9f09feaeeba2

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_a3.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdeleRingCocompactDiscreteNumberFieldStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_fb.hex_96.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RationalTuplesDiscreteCocompactAdelic
import Theorems.hex_94.hex_65.Thm_GlobalTheory_CompanionTheory_SW_CocW_scalar
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.CocW
namespace GlobalTheory.CompanionTheory.SW.CocW
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n M : ℕ), (∃ C : Set (Fin n → Fin M → AF F ⊗[F] E), IsCompact C ∧ ∀ y, ∃ X : Fin n → Fin M → E, y - ratTup (AF F) X ∈ C) ∧ (∀ C : Set (Fin n → Fin M → AF F ⊗[F] E), IsCompact C → {X : Fin n → Fin M → E | ratTup (AF F) X ∈ C}.Finite) ∧ (0 < n → 0 < M → NoncompactSpace (Fin n → Fin M → AF F ⊗[F] E)) := by
  intro F E _ _ _ _ _ σ h n M
  obtain ⟨⟨C, hCc, hCy⟩, hfin, hnc⟩ := scalar F E σ h
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => C,
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hCc, ?_⟩
    intro y
    choose X hX using fun a i => hCy (y a i)
    exact ⟨X, fun a _ i _ => hX a i⟩
  · intro C hCc
    have hcont : ∀ a i, Continuous fun Y : Fin n → Fin M → AF F ⊗[F] E => Y a i :=
      fun a i => (continuous_apply i).comp (continuous_apply a)
    have hS : ∀ a i, {e : E | inclR (AF F) e ∈ (fun Y : Fin n → Fin M → AF F ⊗[F] E => Y a i) '' C}.Finite :=
      fun a i => hfin _ (hCc.image (hcont a i))
    refine (Set.Finite.pi fun a => Set.Finite.pi (hS a)).subset ?_
    intro X hX a _ i _
    exact ⟨ratTup (AF F) X, hX, rfl⟩
  · intro hn hM
    refine ⟨fun hK => hnc.noncompact_univ ?_⟩
    have hsurj : Function.Surjective fun Y : Fin n → Fin M → AF F ⊗[F] E => Y ⟨0, hn⟩ ⟨0, hM⟩ :=
      fun r => ⟨fun _ _ => r, rfl⟩
    have hc : Continuous fun Y : Fin n → Fin M → AF F ⊗[F] E => Y ⟨0, hn⟩ ⟨0, hM⟩ :=
      (continuous_apply (⟨0, hM⟩ : Fin M)).comp (continuous_apply (⟨0, hn⟩ : Fin n))
    have := hK.image hc
    rwa [Set.image_univ, hsurj.range_eq] at this
end GlobalTheory.CompanionTheory.SW.CocW
