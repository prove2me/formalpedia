-- Prove2me | solution 1 for UpperTheory.GalS.Dbl.span_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:18:46.695738+00:00
-- url     : https://prove2.me/submissions/7060e8c5-0209-4cae-b671-b7384bb4dc8d

import Mathlib
import Definitions.hex_2f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SpanMulMem
import Theorems.hex_30.hex_aa.Thm_UpperTheory_GalS_Dbl_span_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Dbl
open Polynomial Matrix
namespace UpperTheory.GalS.Dbl
theorem _root_.solution {k Γ : Type} [Field k] [Monoid Γ] {a t : ℕ} (ha : 2 ≤ a) (ρ : Γ →* Matrix (Fin a) (Fin a) k)
    (χ : Fin t → Γ →* k) (hχ : Function.Injective χ) (hρ : Submodule.span k (Set.range ρ) = ⊤)
    (M : Matrix (Fin a) (Fin a) k) (v : Fin t → k) :
    (M, v) ∈ Submodule.span k (Set.range (ρ.prod (Pi.monoidHom χ))) := by
  set B := Submodule.span k (Set.range (ρ.prod (Pi.monoidHom χ))) with hB
  have h1 : ∀ N : Matrix (Fin a) (Fin a) k, ∃ w, (N, w) ∈ B := fun N => by
    have hN : N ∈ Submodule.span k (Set.range ρ) := hρ ▸ Submodule.mem_top
    induction hN using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact ⟨_, Submodule.subset_span ⟨g, rfl⟩⟩
    | zero => exact ⟨0, B.zero_mem⟩
    | add _ _ _ _ h h' => obtain ⟨w, h⟩ := h; obtain ⟨w', h'⟩ := h'; exact ⟨_, B.add_mem h h'⟩
    | smul c _ _ h => obtain ⟨w, h⟩ := h; exact ⟨_, B.smul_mem c h⟩
  have h2 : ∀ w : Fin t → k, ∃ N, (N, w) ∈ B := fun w => by
    have hli : LinearIndependent k (fun j => (χ j : Γ → k)) := (linearIndependent_monoidHom Γ k).comp χ hχ
    have hw : w ∈ Submodule.span k (Set.range (flip fun j => (χ j : Γ → k))) :=
      (span_flip_eq_top_iff_linearIndependent.2 hli) ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact ⟨_, Submodule.subset_span ⟨g, rfl⟩⟩
    | zero => exact ⟨0, B.zero_mem⟩
    | add _ _ _ _ h h' => obtain ⟨w, h⟩ := h; obtain ⟨w', h'⟩ := h'; exact ⟨_, B.add_mem h h'⟩
    | smul c _ _ h => obtain ⟨w, h⟩ := h; exact ⟨_, B.smul_mem c h⟩
  have h3 : ∀ N N' : Matrix (Fin a) (Fin a) k, (N', (0 : Fin t → k)) ∈ B → (N * N', (0 : Fin t → k)) ∈ B := fun N N' h => by
    obtain ⟨w, hw⟩ := h1 N
    simpa using span_mul_mem (R := k) _ hw h
  have h4 : ∀ N N' : Matrix (Fin a) (Fin a) k, (N * N' - N' * N, (0 : Fin t → k)) ∈ B := fun N N' => by
    obtain ⟨w, hw⟩ := h1 N
    obtain ⟨w', hw'⟩ := h1 N'
    have := B.sub_mem (span_mul_mem (R := k) _ hw hw') (span_mul_mem (R := k) _ hw' hw)
    simpa [mul_comm w w'] using this
  haveI : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.2 ha
  have h5 : ∀ i : Fin a, (single i i (1 : k), (0 : Fin t → k)) ∈ B := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    have e := h3 (single i j 1) _ (h4 (single j j 1) (single j i 1))
    rw [single_mul_single_same, single_mul_single_of_ne (h := hj.symm), sub_zero, single_mul_single_same] at e
    simpa using e
  have h6 : ((1 : Matrix (Fin a) (Fin a) k), (0 : Fin t → k)) ∈ B := by
    have := B.sum_mem (t := Finset.univ) fun i _ => h5 i
    rwa [← prod_mk_sum, sum_single_one, Finset.sum_const_zero] at this
  obtain ⟨N, hN⟩ := h2 v
  have := B.add_mem hN (h3 (M - N) 1 h6)
  simpa using this
end UpperTheory.GalS.Dbl
