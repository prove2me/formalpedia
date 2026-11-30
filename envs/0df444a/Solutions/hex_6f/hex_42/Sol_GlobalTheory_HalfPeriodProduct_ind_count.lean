-- Prove2me | solution 1 for GlobalTheory.HalfPeriodProduct.ind_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:17.885633+00:00
-- url     : https://prove2.me/submissions/3f53bee3-9d8b-4664-afeb-038333a5f44b

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_a2.hex_76.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IsogenyP
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.HalfPeriodProduct
open Formalism.L2.Th1.F
namespace GlobalTheory.HalfPeriodProduct
theorem _root_.solution (L L' : PeriodPair) (T : Finset ℂ) (hLL : L.lattice ≤ L'.lattice)
    (hT1 : ∀ t ∈ T, t ∈ L'.lattice ∧ t ∉ L.lattice)
    (hT2 : ∀ t ∈ T, ∀ t' ∈ T, t - t' ∈ L.lattice → t = t')
    (hT3 : ∀ x ∈ L'.lattice, x ∈ L.lattice ∨ ∃ t ∈ T, x - t ∈ L.lattice) (x : ℂ) :
    ind L' x = ind L x + ∑ t ∈ T, ind L (x + -t) := by
  classical
  have hsub : ∀ t ∈ T, x + -t ∈ L.lattice → x ∈ L'.lattice := fun t ht h => by
    simpa using L'.lattice.add_mem (hLL h) (hT1 t ht).1
  by_cases hx : x ∈ L'.lattice
  · have e1 : ind L' x = 1 := by unfold ind; simp [hx]
    rw [e1]
    by_cases hxL : x ∈ L.lattice
    · have e2 : ind L x = 1 := by unfold ind; simp [hxL]
      have e3 : ∀ t ∈ T, ind L (x + -t) = 0 := fun t ht => by
        have : x + -t ∉ L.lattice := fun h => (hT1 t ht).2 (by simpa using L.lattice.sub_mem hxL h)
        unfold ind; simp [this]
      rw [e2, Finset.sum_eq_zero e3]; simp
    · have e2 : ind L x = 0 := by unfold ind; simp [hxL]
      obtain ⟨t₀, ht₀, hxt⟩ := (hT3 x hx).resolve_left hxL
      have e3 : ind L (x + -t₀) = 1 := by unfold ind; simp [← sub_eq_add_neg, hxt]
      rw [e2, Finset.sum_eq_single t₀ (fun t ht hne => ?_) (fun h => absurd ht₀ h), e3]
      · simp
      · have : x + -t ∉ L.lattice := fun h => hne (hT2 t ht t₀ ht₀ (by
          have := L.lattice.sub_mem hxt h
          rw [← sub_eq_add_neg] at this
          simpa using this))
        unfold ind; simp [this]
  · have e1 : ind L' x = 0 := by unfold ind; simp [hx]
    have hxL : x ∉ L.lattice := fun h => hx (hLL h)
    have e2 : ind L x = 0 := by unfold ind; simp [hxL]
    have e3 : ∀ t ∈ T, ind L (x + -t) = 0 := fun t ht => by
      have : x + -t ∉ L.lattice := fun h => hx (hsub t ht h)
      unfold ind; simp [this]
    rw [e1, e2, Finset.sum_eq_zero e3]; simp
end GlobalTheory.HalfPeriodProduct
