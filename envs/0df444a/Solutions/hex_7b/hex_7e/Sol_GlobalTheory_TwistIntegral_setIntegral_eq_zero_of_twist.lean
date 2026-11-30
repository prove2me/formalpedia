-- Prove2me | solution 1 for GlobalTheory.TwistIntegral.setIntegral_eq_zero_of_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:43.122279+00:00
-- url     : https://prove2.me/submissions/5c8eddae-c564-41d9-abca-50a4d4187dfc

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralZeroOfTwistedPeriodic
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mem_prodLpLattice



set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.TwistIntegral
namespace GlobalTheory.TwistIntegral
theorem _root_.solution : ∀ {g : ℕ} (M : Submodule ℤ (Fl g)), IsLat M → ∀ (D : Set (Fl g)),
    IsAddFundamentalDomain M D volume → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (ψ : Fl g → V) (l₀ : Fl g) (a : ℂ), (∀ l ∈ M, ∀ x, ψ (x + l) = ψ x) → (∀ x, ψ (x + l₀) = a • ψ x) →
    a ≠ 1 → ∫ x in D, ψ x = 0 := by
  intro g M hM D hD V _ _ _ ψ l₀ a hper htw ha
  obtain ⟨hdisc, hlat⟩ := hM
  haveI : MeasurableVAdd M (Fl g) := (inferInstance : MeasurableVAdd M.toAddSubgroup (Fl g))
  haveI : VAddInvariantMeasure M (Fl g) volume :=
    (inferInstance : VAddInvariantMeasure M.toAddSubgroup (Fl g) volume)
  haveI : Countable M := inferInstance
  have ht : IsAddFundamentalDomain M (l₀ +ᵥ D) volume := hD.vadd_of_comm l₀
  have e1 : ∫ y in D, ψ y = ∫ y in l₀ +ᵥ D, ψ y :=
    hD.setIntegral_eq ht (fun m y => by
      rcases m with ⟨m, hm⟩
      simpa [Submodule.vadd_def, add_comm] using hper m hm y)
  have e2 : ∫ y in l₀ +ᵥ D, ψ y = ∫ y in D, ψ (y + l₀) := by
    have := (measurePreserving_add_right (volume : Measure (Fl g)) l₀).setIntegral_preimage_emb
      (measurableEmbedding_addRight l₀) ψ (l₀ +ᵥ D)
    rw [← this]
    congr 2
    ext y
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]
  have e3 : ∫ y in D, ψ (y + l₀) = a • ∫ y in D, ψ y := by
    simp_rw [htw]
    exact integral_smul a _
  have h0 : (1 - a) • ∫ y in D, ψ y = 0 := by rw [sub_smul, one_smul, ← e3, ← e2, ← e1, sub_self]
  exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm ha))
end GlobalTheory.TwistIntegral
