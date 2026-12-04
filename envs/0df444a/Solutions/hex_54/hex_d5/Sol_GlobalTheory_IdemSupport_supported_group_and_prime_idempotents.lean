-- Prove2me | solution 1 for GlobalTheory.IdemSupport.supported_group_and_prime_idempotents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:28:22.630743+00:00
-- url     : https://prove2.me/submissions/6969e492-1f6e-452d-98d6-8899590f31c9

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Theorems.hex_95.hex_f0.Thm_GlobalTheory_IdemSupport_exists_split
import Theorems.hex_6d.hex_5b.Thm_GlobalTheory_IdemSupport_commute_of_suppF
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_IdemSupport_mem_GfC_of_suppF
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_da.hex_db.Thm_GlobalTheory_IdemSupport_cA_algebraMap
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_IdemSupport_delta_unique
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_IdemSupport_place_comp
import Theorems.hex_8a.hex_ff.Thm_GlobalTheory_IdemSupport_eq_or_eq_cP
import Theorems.hex_f0.hex_8d.Thm_GlobalTheory_IdemSupport_placeIdem_unique
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_IdemSupport_place_idem
import Theorems.hex_60.hex_44.Thm_GlobalTheory_IdemSupport_place_orth
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_IdemSupport_of_isPrimeIdem
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_IdemSupport_exists_isPrimeIdem
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IdemSupport
variable {D : D7}
namespace GlobalTheory.IdemSupport
theorem _root_.solution : ∀ {D : D7} (V : HSp D), (∀ f : Formalism.L2.Theta.AE D, f * f = f → cA D f = f → (∃ L : Subgroup (GA D V), ∀ g, g ∈ L ↔ SuppF V f g) ∧ (∀ g : GA D V, ∃ g₁ g₂, SuppF V f g₁ ∧ SuppF V (1 - f) g₂ ∧ g = g₁ * g₂) ∧ ∀ f' g g', f * f' = 0 → SuppF V f g → SuppF V f' g' → Commute g g') ∧ (∀ (P : HeightOneSpectrum (𝓞 D.host.E)), ∃ e f, IsPrimeIdem P e f) ∧ (∀ (P : HeightOneSpectrum (𝓞 D.host.E)) e f, IsPrimeIdem P e f → f * f = f ∧ cA D f = f ∧ (∀ g, SuppF V f g → g ∈ GfC V) ∧ (∀ e' f', IsPrimeIdem P e' f' → e' = e ∧ f' = f) ∧ ∀ P' e' f', IsPrimeIdem P' e' f' → f * f' = 0 ∨ (f' = f ∧ (P' = P ∨ Formalism.IndefR.Lev.IsConjPl P P'))) ∧ ∀ (P : HeightOneSpectrum (𝓞 D.host.E)) P' e, IsIdemAt e P → Formalism.IndefR.Lev.IsConjPl P P' → IsIdemAt (cA D e) P' := by
  intro D V
  obtain ⟨Φ, hΦ⟩ := exists_comp D
  refine ⟨fun f hf hc => ⟨⟨suppGroup V f, fun _ => Iff.rfl⟩, exists_split V hf hc,
    fun f' g g' h hg hg' => commute_of_suppF V h hg hg'⟩, exists_isPrimeIdem hΦ, fun P e f h => ?_,
    fun P P' e h hc => ?_⟩
  · obtain ⟨hd, ε, hε, rfl⟩ := of_isPrimeIdem hΦ h
    refine ⟨place_idem hΦ hε, cA_algebraMap ε, fun g hg => mem_GfC_of_suppF V (place_comp hΦ hε).1 hg,
      fun e' f' h' => ?_, fun P' e' f' h' => ?_⟩
    · obtain ⟨hd', ε', hε', rfl⟩ := of_isPrimeIdem hΦ h'
      exact ⟨delta_unique hΦ hd' hd, by rw [placeIdem_unique hε' hε]⟩
    · obtain ⟨-, ε', hε', rfl⟩ := of_isPrimeIdem hΦ h'
      by_cases hv : P'.under (𝓞 D.host.F) = P.under (𝓞 D.host.F)
      · rw [hv] at hε'
        exact Or.inr ⟨by rw [placeIdem_unique hε' hε], (eq_or_eq_cP hv).imp id (isConjPl_iff P P').2⟩
      · exact Or.inl (place_orth hΦ hε hε' (Ne.symm hv))
  · rw [(isConjPl_iff P P').1 hc]
    obtain ⟨⟨h1, h2, v, ε, hε, h3⟩, ht⟩ := h
    exact ⟨⟨by rw [← RingHom.map_mul, h1], by rw [cA_cA, mul_comm, h2], v, ε, hε, by rw [cA_cA, add_comm, h3]⟩,
      Comparison₂.conj ht⟩
end GlobalTheory.IdemSupport
