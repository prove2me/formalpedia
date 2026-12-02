-- Prove2me | solution 1 for MonoidProdQ.core_prefix_word
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:09:33.951837+00:00
-- url     : https://prove2.me/submissions/422e10c3-d5eb-4fe9-a13d-c72d15e682db

import Definitions.hex_5c.hex_61.Def_MonoidProdQ_IsAperiodic
import Definitions.hex_a8.hex_21.Def_MonoidProdQ_productBreadth

set_option autoImplicit false

open MonoidProdQ

private theorem a179_exists_core {M : Type*} [Monoid M] (G : Finset M) (k : ℕ)
    (hk : (k : ℕ∞) ≤ productBreadth G) :
    ∃ w : List M, (∀ a ∈ w, a ∈ G) ∧ w.length = k ∧
      ∀ u : List M, u.Sublist w → u.prod = w.prod → u = w := by
  classical
  by_cases hz : k = 0
  · subst k
    refine ⟨[], by simp, rfl, ?_⟩
    intro u hu _
    exact List.sublist_nil.mp hu
  have hkpos : 0 < k := Nat.pos_of_ne_zero hz
  have hpred : ((k - 1 : ℕ) : ℕ∞) < productBreadth G := by
    apply lt_of_lt_of_le _ hk
    exact_mod_cast Nat.sub_lt hkpos (by decide : 0 < 1)
  unfold productBreadth at hpred
  obtain ⟨v, hv⟩ := lt_iSup_iff.mp hpred
  obtain ⟨hGv, hv⟩ := lt_iSup_iff.mp hv
  have hex : ∃ m : ℕ, ∃ u : List M, u.Sublist v ∧ u.prod = v.prod ∧ u.length = m :=
    ⟨v.length, v, List.Sublist.refl _, rfl, rfl⟩
  obtain ⟨u, huv, hup, hul⟩ := Nat.find_spec hex
  have hcore : ∀ z : List M, z.Sublist u → z.prod = u.prod → z = u := by
    intro z hzu hzp
    apply hzu.length_eq.mp
    apply Nat.le_antisymm hzu.length_le
    rw [hul]
    exact Nat.find_min' hex ⟨z, hzu.trans huv, hzp.trans hup, rfl⟩
  have hku : k ≤ u.length := by
    have hb : ((k - 1 : ℕ) : ℕ∞) < (u.length : ℕ∞) :=
      lt_of_lt_of_le hv (iInf_le_of_le u (iInf_le_of_le ⟨huv, hup⟩ le_rfl))
    have hb' : k - 1 < u.length := by exact_mod_cast hb
    omega
  refine ⟨u.take k, ?_, List.length_take_of_le hku, ?_⟩
  · intro a ha
    exact hGv a (huv.subset (List.take_subset k u ha))
  · intro z hzu hzp
    have ha : (z ++ u.drop k).Sublist u := by
      conv_rhs => rw [← List.take_append_drop k u]
      exact hzu.append (List.Sublist.refl _)
    have hp : (z ++ u.drop k).prod = u.prod := by
      rw [List.prod_append, hzp, ← List.prod_append, List.take_append_drop]
    have heq := hcore _ ha hp
    apply List.append_cancel_right (bs := u.drop k)
    rw [List.take_append_drop]
    exact heq

theorem solution {M : Type*} [CommMonoid M] [Finite M] (hM : IsAperiodic M)
    (G : Finset M) (hG : (1 : M) ∈ G) (hβ : 1 ≤ productBreadth G) (n : ℕ) (hn : 1 ≤ n) :
    ∃ w : List M, (∀ a ∈ w, a ∈ G) ∧
      w.length = (min (productBreadth G) (((n + 1) / 2 : ℕ) : ℕ∞)).toNat ∧
      (∀ u : List M, u.Sublist w → u.prod = w.prod → u = w) ∧ ∀ a ∈ w, a ≠ 1 := by
  classical
  let r := (min (productBreadth G) (((n + 1) / 2 : ℕ) : ℕ∞)).toNat
  have hr : (r : ℕ∞) ≤ productBreadth G :=
    (ENat.natCast_toNat_le_self _).trans (min_le_left _ _)
  obtain ⟨w, hwG, hwl, hcore⟩ := a179_exists_core G r hr
  refine ⟨w, hwG, hwl, hcore, ?_⟩
  intro a ha heq
  subst a
  have hp : (w.erase 1).prod = w.prod := by
    simpa only [one_mul] using List.prod_erase ha
  have he := hcore _ List.erase_sublist hp
  exact (List.erase_eq_self_iff.mp he) ha

