-- Prove2me | solution 1 for Scott1980.Neighborhood.consUpd_foldl_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:55.864141+00:00
-- url     : https://prove2.me/submissions/e795780c-0f68-490a-966e-6ce03fa65705

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_f4.hex_95.Thm_Scott1980_Neighborhood_interFrom_subset
import Theorems.hex_fa.hex_76.Thm_Scott1980_Neighborhood_bitSelect_cons
import Theorems.hex_91.hex_d2.Thm_Scott1980_Neighborhood_consUpd_eval
import Theorems.hex_8a.hex_12.Thm_Scott1980_Neighborhood_consUpd_foldl_flag_zero
import Theorems.hex_ba.hex_d1.Thm_Domain_Recursive_isOne_eq_one_iff
import Theorems.hex_c5.hex_b6.Thm_Domain_Recursive_isOne_le_one
import Theorems.hex_17.hex_85.Thm_Domain_Recursive_isOne_one
import Theorems.hex_8d.hex_3d.Thm_Domain_Recursive_isOne_zero
import Theorems.hex_94.hex_b1.Thm_Domain_Recursive_natEqChar_eq_one_iff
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
import Theorems.hex_a3.hex_e0.Thm_Scott1980_Neighborhood_sumPresentation_X
attribute [local simp] Domain.Recursive.isOne_one
attribute [local simp] Domain.Recursive.isOne_zero
attribute [local simp] Domain.Recursive.natEqChar_eq_one_iff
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
attribute [local simp] Scott1980.Neighborhood.sumPresentation_X



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
namespace Scott1980.Neighborhood
theorem _root_.solution (projFn fc : ℕ → ℕ)
    (hfc : ∀ s, fc s = 1 ↔ ∃ k, P.X k ⊆ P.X s.unpair.1 ∩ P.X s.unpair.2)
    (el : List ℕ) (b a : ℕ) :
    (List.foldl (fun s x => consUpd P projFn fc s x)
        (Nat.pair b (Nat.pair a 1)) el).unpair.2.unpair.2 = 1 ↔
      V.mem (interFrom P (P.X a) (List.map projFn (bitSelect el b))) := by
  induction el generalizing b a with
  | nil =>
    have hL : (List.foldl (fun s x => consUpd P projFn fc s x)
        (Nat.pair b (Nat.pair a 1)) []).unpair.2.unpair.2 = 1 := by
      simp only [List.foldl_nil, unpair_pair_snd]
    rw [bitSelect_nil, List.map_nil, show interFrom P (P.X a) [] = P.X a from rfl]
    exact iff_of_true hL (P.mem_X a)
  | cons e el ih =>
    rw [List.foldl_cons, consUpd_eval, bitSelect_cons]
    by_cases hb : b % 2 = 1
    · rw [if_pos hb, List.map_cons, hb, selectFn_one, selectFn_one,
        show interFrom P (P.X a) (projFn e :: List.map projFn (bitSelect el (b / 2)))
          = interFrom P (P.X a ∩ P.X (projFn e)) (List.map projFn (bitSelect el (b / 2))) from rfl]
      by_cases hfce : fc (Nat.pair a (projFn e)) = 1
      · have hcons : ∃ k, P.X k ⊆ P.X a ∩ P.X (projFn e) := by
          have h := (hfc (Nat.pair a (projFn e))).mp hfce
          rwa [unpair_pair_fst, unpair_pair_snd] at h
        have hXa' : P.X (P.inter a (projFn e)) = P.X a ∩ P.X (projFn e) := P.inter_spec hcons
        rw [(isOne_eq_one_iff _).mpr hfce, ih (b / 2) (P.inter a (projFn e)), hXa']
      · have his0 : isOne (fc (Nat.pair a (projFn e))) = 0 := by
          have hle := isOne_le_one (fc (Nat.pair a (projFn e)))
          rcases (show isOne (fc (Nat.pair a (projFn e))) = 0 ∨
              isOne (fc (Nat.pair a (projFn e))) = 1 by omega) with h | h
          · exact h
          · exact absurd ((isOne_eq_one_iff _).mp h) hfce
        rw [his0]
        constructor
        · intro h
          rw [consUpd_foldl_flag_zero P projFn fc el (b / 2) (P.inter a (projFn e))] at h
          exact absurd h (by decide)
        · intro h
          exact absurd
            ((hfc (Nat.pair a (projFn e))).mpr (by
              obtain ⟨k, hk⟩ := P.surj h
              rw [unpair_pair_fst, unpair_pair_snd]
              exact ⟨k, by rw [hk]; exact interFrom_subset P⟩))
            hfce
    · rw [if_neg hb, show b % 2 = 0 by omega, selectFn_zero]
      exact ih (b / 2) a
end Scott1980.Neighborhood
