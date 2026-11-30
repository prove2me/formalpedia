-- Prove2me | solution 1 for GlobalTheory.TupleCone.exists_spanning_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:37:32.975139+00:00
-- url     : https://prove2.me/submissions/be5b3cbc-7e7b-494a-94ae-a4f3cae6850e

import Mathlib
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIntegralRatioRingIffMemAdjoin
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_TupleCone_pow_mem_piece
import Theorems.hex_dc.hex_6a.Thm_GlobalTheory_TupleCone_piece_fg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TupleCone
open Polynomial
variable (o : Type*) [CommRing o] {L : Type*} [Field L] [Algebra o L] {σ : Type*} (t : σ → L)
variable {o t}
variable (o t) [IsDedekindDomain o] [CharZero L] [Algebra.EssFiniteType o L] [Finite σ]
namespace GlobalTheory.TupleCone
theorem _root_.solution (e : ℕ) : ∃ (M : ℕ) (z : Fin (M + 1) → L) (c : σ → Fin (M + 1)),
    Submodule.span o (Set.range z) = piece o t e ∧ ∀ j, z (c j) = t j ^ e := by
  classical
  obtain ⟨G, hG⟩ := piece_fg o t e
  have hfin : (insert 0 ((G : Set L) ∪ Set.range fun j => t j ^ e)).Finite :=
    (G.finite_toSet.union (Set.finite_range _)).insert _
  obtain ⟨n, z, -, hz⟩ := hfin.fin_param
  obtain ⟨k, -⟩ : (0 : L) ∈ Set.range z := hz ▸ Set.mem_insert _ _
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by have := k.2; omega⟩
  have hc : ∀ j, ∃ k, z k = t j ^ e := fun j =>
    show _ ∈ Set.range z from hz ▸ Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)
  choose c hc using hc
  refine ⟨M, z, c, ?_, hc⟩
  rw [hz, Submodule.span_insert_zero, Submodule.span_union, hG, sup_eq_left, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact pow_mem_piece j e
end GlobalTheory.TupleCone
