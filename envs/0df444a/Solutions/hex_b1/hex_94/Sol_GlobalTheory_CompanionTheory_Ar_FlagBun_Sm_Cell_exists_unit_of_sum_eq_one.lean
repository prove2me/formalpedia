-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.exists_unit_of_sum_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:36:31.110614+00:00
-- url     : https://prove2.me/submissions/aa7904d3-c5bb-49aa-b46b-d62d3b3b4bbd

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
theorem _root_.solution {F : Type} [Field F] (O : Subring F) [IsLocalRing O] {ι : Type}
    (s : Finset ι) (a : ι → F) (ha : ∀ i ∈ s, a i ∈ O) (h1 : ∑ i ∈ s, a i = 1) :
    ∃ i ∈ s, a i ≠ 0 ∧ (a i)⁻¹ ∈ O := by
  classical
  by_contra hcon
  push_neg at hcon
  have key : ∀ t : Finset ι, t ⊆ s → ∃ h : ∑ i ∈ t, a i ∈ O, (⟨_, h⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
    intro t
    induction t using Finset.cons_induction with
    | empty => intro _; exact ⟨by simp, Ideal.zero_mem _⟩
    | cons i t hi ih =>
      intro hts
      rw [Finset.cons_eq_insert, Finset.insert_subset_iff] at hts
      obtain ⟨h2, h3⟩ := ih hts.2
      have h4 : a i ∈ O := ha i hts.1
      have h5 : (⟨a i, h4⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨v, hv⟩ := hu.exists_right_inv
        have hv' : a i * (v : F) = 1 := congrArg Subtype.val hv
        have h0 : a i ≠ 0 := left_ne_zero_of_mul_eq_one hv'
        refine hcon i hts.1 h0 ?_
        rw [eq_comm.1 (eq_inv_of_mul_eq_one_right hv')]
        exact v.2
      rw [Finset.sum_cons]
      refine ⟨O.add_mem h4 h2, ?_⟩
      exact Ideal.add_mem _ h5 h3
  obtain ⟨h, hm⟩ := key s subset_rfl
  have : (⟨∑ i ∈ s, a i, h⟩ : O) = 1 := Subtype.ext h1
  rw [this] at hm
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 hm)
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
