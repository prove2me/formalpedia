-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.step_down
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:08:00.079953+00:00
-- url     : https://prove2.me/submissions/13dd520e-6772-480d-9917-a9e8677f9c0f

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_9c.hex_e4.Thm_GlobalTheory_DerivFaithful_filt_vanish
import Theorems.hex_da.hex_92.Thm_GlobalTheory_DerivFaithful_pair_ne_zero_iff
import Theorems.hex_e3.hex_63.Thm_GlobalTheory_DerivFaithful_perm_sub_mem
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_DerivFaithful_testProd_mem_pow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]
variable [DecidableEq ι] (e : ι → U)
    (hcomm : ∀ a b, e a * e b - e b * e a ∈ Submodule.span ℂ (Set.range e))
    (π : U →ₐ[ℂ] Module.End ℂ A)
    (hder : ∀ k (x y : A), π (e k) (x * y) = π (e k) x * y + x * π (e k) y)
    (χ : A →ₐ[ℂ] ℂ) (a : ι → A) (ha : ∀ k, χ (a k) = 0)
    (hδ : ∀ i k, χ (π (e i) (a k)) = if i = k then 1 else 0)
include hcomm hder ha hδ
theorem solution [Fintype ι] (d : ℕ) (u : U)
    (hu : u ∈ filt e (d + 1)) (hz : ∀ x : A, χ (π u x) = 0) : u ∈ filt e d := by
  let W : Sym ι (d + 1) → U := fun s => wordProd e (s : Multiset ι).toList
  let G : Submodule ℂ U := Submodule.span ℂ (Set.range W)
  have hle : filt e (d + 1) ≤ filt e d ⊔ G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    rcases Nat.lt_or_ge l.length (d + 1) with h | h
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨l, by omega, rfl⟩)
    · have hl' : l.length = d + 1 := by omega
      let s : Sym ι (d + 1) := ⟨(l : Multiset ι), by simpa using hl'⟩
      have hp : l.Perm (s : Multiset ι).toList := by
        rw [← Multiset.coe_eq_coe, Multiset.coe_toList]; rfl
      have hdiff := perm_sub_mem e hcomm hp d (by omega)
      have e1 : wordProd e l = (wordProd e l - W s) + W s := by abel
      rw [e1]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
        (Submodule.mem_sup_right (Submodule.subset_span ⟨s, rfl⟩))
  obtain ⟨v, hv, t, ht, rfl⟩ := Submodule.mem_sup.mp (hle hu)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ht
  have hc : ∀ s0, c s0 = 0 := by
    intro s0
    have hx : testProd a (s0 : Multiset ι) ∈ (RingHom.ker χ) ^ (d + 1) := by
      have := testProd_mem_pow χ a ha (s0 : Multiset ι)
      rwa [show Multiset.card (s0 : Multiset ι) = d + 1 from s0.2] at this
    have h1 := hz (testProd a (s0 : Multiset ι))
    rw [map_add, LinearMap.add_apply, map_add, filt_vanish e π hder χ d v hv _ hx, zero_add] at h1
    rw [map_sum, LinearMap.sum_apply, map_sum] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [Finset.sum_eq_single s0] at h1
    · have hne := (pair_ne_zero_iff e hcomm π hder χ a ha hδ ((s0 : Multiset ι).toList) s0
        (by simp [s0.2])).mpr (by simp)
      exact (mul_eq_zero.mp h1).resolve_right hne
    · intro s _ hs
      have hiff := pair_ne_zero_iff e hcomm π hder χ a ha hδ ((s : Multiset ι).toList) s0
        (by simp [s.2, s0.2])
      have h0 : χ (π (W s) (testProd a s0)) = 0 := by
        by_contra hh
        exact hs (Sym.coe_injective (by simpa using hiff.mp hh))
      rw [h0, mul_zero]
    · simp
  simp [hc, hv]
