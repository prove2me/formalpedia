-- Prove2me | solution 1 for GlobalTheory.SimpleCharIndep.linearIndependent_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:20:09.589145+00:00
-- url     : https://prove2.me/submissions/c03e2729-3c5a-47b7-9862-4e633ef786db

import Mathlib
import Definitions.hex_90.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EndoApplyEq
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentTrace
import Theorems.hex_13.hex_ad.Thm_GlobalTheory_SimpleCharIndep_exists_smul_eq_ite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.SimpleCharIndep
namespace GlobalTheory.SimpleCharIndep
theorem _root_.solution : ∀ (A : Type) [Ring A] [Algebra ℂ A] (ι : Type) [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ i, Module A (M i)] [∀ i, IsScalarTower ℂ A (M i)] [∀ i, Module.Finite ℂ (M i)], (∀ i, IsSimpleModule A (M i)) → (∀ i j, Nonempty (M i ≃ₗ[A] M j) → i = j) → LinearIndependent ℂ fun (i : ι) (a : A) => LinearMap.trace ℂ (M i) (Algebra.lsmul ℂ ℂ (M i) a) := by
  intro A _ _ ι _ M _ _ _ _ _ hs hne
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  have hzero : ∀ i j, i ≠ j → ∀ f : M i →ₗ[A] M j, f = 0 := fun i j hij f =>
    (f.bijective_or_eq_zero).resolve_left fun hb => hij (hne i j ⟨LinearEquiv.ofBijective f hb⟩)
  let b : ∀ i, Module.Basis (Fin (Module.finrank ℂ (M i))) ℂ (M i) := fun i => Module.finBasis ℂ _
  obtain ⟨x, hx⟩ := exists_smul_eq_ite (R := A) M hzero i₀ (fun i => Finset.univ.image (b i))
  have hQ : ∀ i, (Algebra.lsmul ℂ ℂ (M i) x : Module.End ℂ (M i))
      = if i = i₀ then LinearMap.id else 0 := by
    intro i
    refine (b i).ext fun k => ?_
    have h1 := hx i _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    by_cases hi : i = i₀
    · simpa [hi] using h1
    · simpa [hi] using h1
  have h := congr_fun hg x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [hQ i, if_neg hi, map_zero, mul_zero])
    (by simp)] at h
  rw [hQ i₀, if_pos rfl, LinearMap.trace_id] at h
  haveI := IsSimpleModule.nontrivial A (M i₀)
  have hpos : 0 < Module.finrank ℂ (M i₀) := Module.finrank_pos
  have hne0 : (Module.finrank ℂ (M i₀) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  exact (mul_eq_zero.1 h).resolve_right hne0
end GlobalTheory.SimpleCharIndep
