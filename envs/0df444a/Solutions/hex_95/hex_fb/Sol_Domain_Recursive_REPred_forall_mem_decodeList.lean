-- Prove2me | solution 1 for Domain.Recursive.REPred.forall_mem_decodeList
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:18.151137+00:00
-- url     : https://prove2.me/submissions/14acb701-2d44-4272-ad9d-efc565905f48

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_a4.hex_d1.Thm_Domain_Recursive_decodeList_encodeList
import Theorems.hex_d9.hex_ce.Thm_Domain_Recursive_reForallChar_eq_one_iff
import Theorems.hex_ee.hex_47.Thm_Domain_Recursive_primrec_reForallChar
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_3a.hex_38.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_succ
import Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_f6.hex_08.Thm_Scott1980_Neighborhood_Exercise722_capNonempty_iff_consistent
import Theorems.hex_f6.hex_35.Thm_Scott1980_Neighborhood_Exercise722_catEps_accept
import Theorems.hex_14.hex_50.Thm_Scott1980_Neighborhood_Exercise722_catEps_start
import Theorems.hex_6f.hex_ef.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_none
import Theorems.hex_f4.hex_6d.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inl_some
import Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
import Theorems.hex_81.hex_62.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_some
import Theorems.hex_2b.hex_c6.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff
import Theorems.hex_47.hex_92.Thm_Scott1980_Neighborhood_Exercise722_denote_emptyExpr
import Theorems.hex_06.hex_0a.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_succ
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.Exercise722.capNonempty_iff_consistent
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_accept
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_start
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inl_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
attribute [local simp] Scott1980.Neighborhood.Exercise722.catEps_step_inr_some
attribute [local simp] Scott1980.Neighborhood.Exercise722.consistentB_iff
attribute [local simp] Scott1980.Neighborhood.Exercise722.denote_emptyExpr
attribute [local simp] Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal


attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero

set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
namespace REPred
theorem _root_.solution {p : ℕ → Prop} (hp : REPred p) :
    REPred (fun c => ∀ e ∈ decodeList c, p e) := by
  obtain ⟨q, hq, hqe⟩ := hp
  obtain ⟨qc, hqcp, hqcs⟩ := hq
  -- per-entry: `p e ↔ ∃ j, qc ⟨j, e⟩ = 1`
  have hpe : ∀ e, p e ↔ ∃ j, qc (Nat.pair j e) = 1 := by
    intro e; rw [hqe e]; exact exists_congr (fun j => hqcs (Nat.pair j e))
  -- membership gives an index whose `getD` recovers the element
  have hmemgetD : ∀ (l : List ℕ) (e : ℕ), e ∈ l → ∃ k, k < l.length ∧ l.getD k 0 = e := by
    intro l
    induction l with
    | nil => intro e he; cases he
    | cons a l ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨0, by simp only [List.length_cons]; omega, by rw [List.getD_cons_zero]⟩
      · obtain ⟨k, hk, hek⟩ := ih e he'
        exact ⟨k + 1, by simp only [List.length_cons]; omega, by rw [List.getD_cons_succ]; exact hek⟩
  refine ⟨fun t => reForallChar qc t.unpair.1 t.unpair.2 = 1,
    ⟨fun t => reForallChar qc t.unpair.1 t.unpair.2, primrec_reForallChar hqcp,
      fun _ => Iff.rfl⟩, fun c => ?_⟩
  simp only [unpair_pair_fst, unpair_pair_snd]
  constructor
  · intro hall
    -- build a witness list for `decodeList c`
    have hwit : ∀ (l : List ℕ), (∀ e ∈ l, ∃ j, qc (Nat.pair j e) = 1) →
        ∃ iws : List ℕ, ∀ k, k < l.length →
          qc (Nat.pair (iws.getD k 0) (l.getD k 0)) = 1 := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      | cons e l ih =>
        intro hh
        obtain ⟨j, hj⟩ := hh e (List.mem_cons.mpr (Or.inl rfl))
        obtain ⟨iws, hiws⟩ := ih (fun e' he' => hh e' (List.mem_cons.mpr (Or.inr he')))
        refine ⟨j :: iws, fun k hk => ?_⟩
        rcases k with _ | k'
        · rw [List.getD_cons_zero, List.getD_cons_zero]; exact hj
        · rw [List.getD_cons_succ, List.getD_cons_succ]
          exact hiws k' (by simp only [List.length_cons] at hk; omega)
    obtain ⟨iws, hiws⟩ := hwit (decodeList c) (fun e he => (hpe e).mp (hall e he))
    refine ⟨encodeList iws, (reForallChar_eq_one_iff qc _ c).mpr (fun k hk => ?_)⟩
    rw [decodeList_encodeList]; exact hiws k hk
  · rintro ⟨w, hw⟩
    rw [reForallChar_eq_one_iff] at hw
    intro e he
    obtain ⟨k, hk, hek⟩ := hmemgetD (decodeList c) e he
    rw [hpe e]
    refine ⟨(decodeList w).getD k 0, ?_⟩
    have := hw k hk
    rwa [hek] at this
end REPred
end Domain.Recursive
