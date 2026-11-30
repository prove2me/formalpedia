-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.isLatFamily_idGraph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:05:17.673579+00:00
-- url     : https://prove2.me/submissions/2187ebf0-2c3a-4fd0-8f93-0baa6a47204a

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_pow_add_smul_mem
import Theorems.hex_4b.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_mem_idGraph

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
  [AddCommGroup V₂] [Module Ω V₂]
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution {x : (Σ k, ι k) → Ω} {A B' : (∀ k, ι k) → AddSubgroup V}
    (hA : IsLatFamily o x A) (hB : IsLatFamily o x B') : IsLatFamily o x (idGraph A B') := by
  refine ⟨fun s hs a ha ⟨v, w⟩ h => ?_, fun s t hs ht ⟨v, w⟩ h => ?_⟩
  · rw [mem_idGraph] at h
    rw [Prod.smul_mk, mem_idGraph, ← smul_sub]
    exact ⟨hA.1 s hs a ha _ h.1, hB.1 s hs a ha _ h.2⟩
  · rw [mem_idGraph] at h
    obtain ⟨m, hm⟩ := hA.2 s t hs ht _ h.1
    obtain ⟨n, hn⟩ := hB.2 s t hs ht _ h.2
    refine ⟨n + m, ?_⟩
    rw [Prod.smul_mk, mem_idGraph, ← smul_sub]
    exact ⟨pow_add_smul_mem hA ht n hm, add_comm m n ▸ pow_add_smul_mem hB ht m hn⟩
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
