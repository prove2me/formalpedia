-- Prove2me | solution 1 for GlobalTheory.TiltFaithful.reps_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:05:53.197179+00:00
-- url     : https://prove2.me/submissions/9c287915-ad28-48b5-b17a-2a026234a9d6

import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_da.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicKernelTiltInvariantsFaithful
import Definitions.hex_b9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTowerTraceAlmostSurjective
import Definitions.hex_4b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormRootSubOneLt
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc GlobalTheory.Cyc.TraceTilt
open GlobalTheory GlobalTheory.TiltFaithful
theorem _root_.solution {G : Type*} [Group G] {H V U : Subgroup G} (hVH : V ≤ H) (hUV : U ≤ V)
    {S T : Finset G} (hS : Reps H V S) (hT : Reps V U T) :
    ∃ R : Finset G, Reps H U R ∧ ∀ {M : Type} [AddCommMonoid M] (f : G → M),
      ∑ r ∈ R, f r = ∑ s ∈ S, ∑ t ∈ T, f (s * t)  := by
  classical
  obtain ⟨hS1, hS2⟩ := hS
  obtain ⟨hT1, hT2⟩ := hT
  refine ⟨(S ×ˢ T).image (fun p => p.1 * p.2), ⟨?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := Finset.mem_image.1 hr
    have hst2 : s ∈ S ∧ t ∈ T := by simpa using hst
    exact H.mul_mem (hS1 s hst2.1) (hVH (hT1 t hst2.2))
  · intro h hh
    obtain ⟨s, ⟨hsS, hsV⟩, hsu⟩ := hS2 h hh
    obtain ⟨t, ⟨htT, htU⟩, htu⟩ := hT2 (s⁻¹ * h) hsV
    refine ⟨s * t, ⟨Finset.mem_image.2 ⟨(s, t), Finset.mem_product.2 ⟨hsS, htT⟩, rfl⟩, ?_⟩, ?_⟩
    · simpa [mul_inv_rev, mul_assoc] using htU
    · rintro r ⟨hr, hru⟩
      obtain ⟨⟨s', t'⟩, hst', rfl⟩ := Finset.mem_image.1 hr
      have hst2 : s' ∈ S ∧ t' ∈ T := by simpa using hst'
      have h1 : s'⁻¹ * h ∈ V := by
        have e : s'⁻¹ * h = t' * ((s' * t')⁻¹ * h) := by group
        rw [e]
        exact V.mul_mem (hT1 t' hst2.2) (hUV hru)
      have hs : s' = s := hsu s' ⟨hst2.1, h1⟩
      subst hs
      have h2 : t' = t := htu t' ⟨hst2.2, by simpa [mul_inv_rev, mul_assoc] using hru⟩
      rw [h2]
  · intro M _ f
    rw [Finset.sum_image, Finset.sum_product]
    rintro ⟨s, t⟩ hst ⟨s', t'⟩ hst' heq
    have hst2 : s ∈ S ∧ t ∈ T := by simpa using hst
    have hst2' : s' ∈ S ∧ t' ∈ T := by simpa using hst'
    have heq' : s * t = s' * t' := heq
    have hhm : s * t ∈ H := H.mul_mem (hS1 s hst2.1) (hVH (hT1 t hst2.2))
    have h1 : s⁻¹ * (s * t) ∈ V := by simpa using hT1 t hst2.2
    have h2 : s'⁻¹ * (s * t) ∈ V := by
      rw [heq']; simpa using hT1 t' hst2'.2
    obtain ⟨s0, _, hs0⟩ := hS2 (s * t) hhm
    have e1 : s = s0 := hs0 s ⟨hst2.1, h1⟩
    have e2 : s' = s0 := hs0 s' ⟨hst2'.1, h2⟩
    have e3 : s = s' := e1.trans e2.symm
    subst e3
    have : t = t' := mul_left_cancel heq'
    rw [this]

