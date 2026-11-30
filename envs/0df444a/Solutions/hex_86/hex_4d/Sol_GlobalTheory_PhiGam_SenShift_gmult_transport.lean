-- Prove2me | solution 1 for GlobalTheory.PhiGam.SenShift.gmult_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:03.119633+00:00
-- url     : https://prove2.me/submissions/1535c69a-631d-43a5-8927-e3bc5a40f791

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenMultiplicityShiftLatticeVariablePow
import Theorems.hex_2d.hex_f5.Thm_GlobalTheory_PhiGam_SenShift_mem_iSup_comap_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.SenShift
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.PhiGam.SenShift
theorem _root_.solution {k U : Type} [Field k] [AddCommGroup U] [Module k U] (T T' : Module.End k U)
    (P Q P' Q' : Submodule k U) (e : U ≃ₗ[k] U) (x y : k)
    (heP : ∀ u, e u ∈ P' ↔ u ∈ P) (heQ : ∀ u, e u ∈ Q' ↔ u ∈ Q)
    (hP : ∀ p ∈ P, T p ∈ P) (hQ : ∀ p ∈ Q, T p ∈ Q) (hQ' : ∀ p ∈ Q', T' p ∈ Q')
    (h : ∀ p ∈ P, T' (e p) - x • e p - e (T p - y • p) ∈ Q') :
    gmult T' P' Q' x = gmult T P Q y := by
  unfold gmult
  set S := T - algebraMap k (Module.End k U) y with hSdef
  set S' := T' - algebraMap k (Module.End k U) x with hS'def
  have hS : ∀ u, S u = T u - y • u := fun u => by simp [hSdef, Module.algebraMap_end_apply]
  have hS' : ∀ u, S' u = T' u - x • u := fun u => by simp [hS'def, Module.algebraMap_end_apply]
  have hSP : ∀ p ∈ P, S p ∈ P := fun p hp => by rw [hS]; exact P.sub_mem (hP p hp) (P.smul_mem _ hp)
  have hSQ : ∀ p ∈ Q, S p ∈ Q := fun p hp => by rw [hS]; exact Q.sub_mem (hQ p hp) (Q.smul_mem _ hp)
  have hSQ' : ∀ p ∈ Q', S' p ∈ Q' := fun p hp => by
    rw [hS']; exact Q'.sub_mem (hQ' p hp) (Q'.smul_mem _ hp)
  have hpow : ∀ m : ℕ, ∀ p ∈ P, (S ^ m) p ∈ P ∧ (S' ^ m) (e p) - e ((S ^ m) p) ∈ Q' := by
    intro m p hp
    induction m with
    | zero => simpa using hp
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      refine ⟨hSP _ h1, ?_⟩
      have h3 := h _ h1
      rw [← hS, ← hS'] at h3
      have h4 := Q'.add_mem (hSQ' _ h2) h3
      rw [map_sub] at h4
      simpa using h4
  set A := P ⊓ ⨆ m : ℕ, Q.comap (S ^ m) with hA
  set A' := P' ⊓ ⨆ m : ℕ, Q'.comap (S' ^ m) with hA'
  have heA : ∀ u, e u ∈ A' ↔ u ∈ A := by
    intro u
    rw [hA, hA', Submodule.mem_inf, Submodule.mem_inf, heP, mem_iSup_comap_pow S Q hSQ,
      mem_iSup_comap_pow S' Q' hSQ']
    refine and_congr_right fun hu => exists_congr fun m => ?_
    rw [← heQ]
    have h2 := (hpow m u hu).2
    constructor
    · intro h1; simpa using Q'.sub_mem h1 h2
    · intro h1; simpa using Q'.add_mem h2 h1
  have hmap : A.map (e : U →ₗ[k] U) = A' := by
    ext u
    obtain ⟨u, rfl⟩ := e.surjective u
    rw [heA]
    exact Submodule.mem_map_equiv A |>.trans (by simp)
  let E : A ≃ₗ[k] A' := e.ofSubmodules A A' hmap
  have hE : ∀ z : A, ((E z : A') : U) = e z := fun z => rfl
  refine (Submodule.Quotient.equiv (Q.submoduleOf A) (Q'.submoduleOf A') E ?_).finrank_eq.symm
  ext z
  obtain ⟨z, rfl⟩ := E.surjective z
  refine (Submodule.mem_map_equiv _).trans ?_
  rw [LinearEquiv.symm_apply_apply]
  change (z : U) ∈ Q ↔ ((E z : A') : U) ∈ Q'
  rw [hE, heQ]
end GlobalTheory.PhiGam.SenShift
