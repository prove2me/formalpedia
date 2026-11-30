-- Prove2me | solution 1 for GlobalTheory.QuadPlaces.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:54:35.079689+00:00
-- url     : https://prove2.me/submissions/2cf644ee-d21f-4cd2-bb68-8c9b2214e84e

import Mathlib
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_51.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfAbsNormEqSq
import Theorems.hex_dc.hex_f1.Thm_GlobalTheory_QuadPlaces_conjSrc_one
import Theorems.hex_20.hex_54.Thm_GlobalTheory_QuadPlaces_eq_of_absNorm_eq_sq
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
import Theorems.hex_ad.hex_2f.Thm_GlobalTheory_Mem_Chr_under_eq_iff_conjPl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.QuadPlaces
namespace GlobalTheory.QuadPlaces
theorem _root_.solution : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M], Module.finrank K M = 2 → ∀ (s : M ≃ₐ[K] M), s ≠ 1 → ∀ w : HeightOneSpectrum (𝓞 M), (∀ w' : HeightOneSpectrum (𝓞 M), w'.under (𝓞 K) = w.under (𝓞 K) → w' = w ∨ w' = GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w) ∧ (GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w).under (𝓞 K) = w.under (𝓞 K) ∧ GlobalTheory.CuspRep.conjSrc ((1 : M ≃ₐ[K] M) : M ≃+* M) w = w ∧ (Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ 2 → GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w = w) := by
  intro K M _ _ _ _ _ _ h2 s hs w
  have hu : GlobalTheory.Mem.Chr.ConjPl s.toRingEquiv (GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w) w :=
    GlobalTheory.CuspRep.conjPl_conjSrc (s : M ≃+* M) w
  have hunder : (GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w).under (𝓞 K) = w.under (𝓞 K) :=
    ((GlobalTheory.Mem.Chr.under_eq_iff_conjPl s h2 hs (GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w) w).2 (Or.inr hu)).symm
  refine ⟨fun w' hw' => ?_, hunder, conjSrc_one w, fun hN => eq_of_absNorm_eq_sq h2 w _ hN hunder⟩
  rcases (GlobalTheory.Mem.Chr.under_eq_iff_conjPl s h2 hs (GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w) w').1
      (hw'.trans hunder.symm) with h | h
  · exact Or.inr h
  · exact Or.inl ((GlobalTheory.Mem.Chr.existsUnique_conjPl _ _).unique h hu)
end GlobalTheory.QuadPlaces
