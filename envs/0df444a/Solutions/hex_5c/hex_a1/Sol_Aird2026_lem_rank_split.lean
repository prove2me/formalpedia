-- Prove2me | solution 1 for Aird2026.lem_rank_split
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:37:28.41654+00:00
-- url     : https://prove2.me/submissions/09aa378c-3e4d-42f3-9476-e6d6f3f70941

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

open Aird2026

namespace AirdSolB

variable {N : Type} [Monoid N] [Finite N]

lemma unit_mem_closure_units [DecidablePred (IsUnit : N → Prop)] (A : Finset N) (hA : Submonoid.closure (A : Set N) = ⊤) (x : N)
    (hx : IsUnit x) : x ∈ Submonoid.closure ((A.filter IsUnit : Finset N) : Set N) := by
  have hmem : x ∈ Submonoid.closure (A : Set N) := by rw [hA]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem a ha =>
    apply Submonoid.subset_closure
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨ha, hx⟩
  | one => exact Submonoid.one_mem _
  | mul a b _ _ iha ihb =>
    exact Submonoid.mul_mem _ (iha (isUnit_of_mul_isUnit_left hx))
      (ihb (isUnit_of_mul_isUnit_right hx))

lemma inv_mem_of {G : Type} [Group G] [Finite G] (M : Submonoid G) (u : G) (hu : u ∈ M) :
    u⁻¹ ∈ M := by
  have hpos := orderOf_pos u
  have h1 : u ^ (orderOf u - 1) * u = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  have : u⁻¹ = u ^ (orderOf u - 1) := (eq_inv_of_mul_eq_one_left h1).symm
  rw [this]
  exact Submonoid.pow_mem _ hu _

end AirdSolB

open AirdSolB in
theorem solution (N : Type) [Monoid N] [Finite N] :
    mrank N = grank Nˣ + relRank N (IsUnit.submonoid N) := by
  classical
  have : Fintype N := Fintype.ofFinite N
  have : Fintype Nˣ := Fintype.ofFinite Nˣ
  have hm_ne : {k : ℕ | ∃ S : Finset N, S.card = k ∧ Submonoid.closure (S : Set N) = ⊤}.Nonempty :=
    ⟨_, Finset.univ, rfl, by simp⟩
  have hg_ne : {k : ℕ | ∃ S : Finset Nˣ, S.card = k ∧ Subgroup.closure (S : Set Nˣ) = ⊤}.Nonempty :=
    ⟨_, Finset.univ, rfl, by simp⟩
  have hr_ne : {k : ℕ | ∃ T : Finset N, T.card = k ∧
      Submonoid.closure (((IsUnit.submonoid N : Submonoid N) : Set N) ∪ (T : Set N)) = ⊤}.Nonempty :=
    ⟨_, Finset.univ, rfl, by
      rw [eq_top_iff]; intro x _; exact Submonoid.subset_closure (Or.inr (by simp))⟩
  apply le_antisymm
  · -- mrank ≤ grank + relRank
    obtain ⟨S, hScard, hS⟩ := Nat.sInf_mem hg_ne
    obtain ⟨T, hTcard, hT⟩ := Nat.sInf_mem hr_ne
    let A : Finset N := S.image (fun u : Nˣ => (u : N)) ∪ T
    have hA : Submonoid.closure (A : Set N) = ⊤ := by
      rw [eq_top_iff, ← hT]
      rw [Submonoid.closure_le]
      intro x hx
      rcases hx with hx | hx
      · -- x is a unit
        obtain ⟨u, rfl⟩ := (show IsUnit x from hx)
        clear hx
        have hu : u ∈ Subgroup.closure (S : Set Nˣ) := by rw [hS]; trivial
        induction hu using Subgroup.closure_induction with
        | mem a ha =>
          apply Submonoid.subset_closure
          simp only [A, Finset.coe_union, Finset.coe_image]
          exact Or.inl ⟨a, ha, rfl⟩
        | one => simpa using Submonoid.one_mem _
        | mul a b _ _ iha ihb => simpa using Submonoid.mul_mem _ iha ihb
        | inv a _ iha =>
          have hM : a ∈ (Submonoid.closure (A : Set N)).comap (Units.coeHom N) := iha
          exact inv_mem_of _ a hM
      · exact Submonoid.subset_closure (by simp [A, hx])
    have hle : mrank N ≤ A.card := Nat.sInf_le ⟨A, rfl, hA⟩
    have hAc : A.card ≤ S.card + T.card :=
      (Finset.card_union_le _ _).trans (by
        have := Finset.card_image_le (s := S) (f := fun u : Nˣ => (u : N))
        omega)
    unfold grank relRank
    rw [← hScard, ← hTcard]
    omega
  · -- grank + relRank ≤ mrank
    obtain ⟨A, hAcard, hA⟩ := Nat.sInf_mem hm_ne
    let S : Finset Nˣ := Finset.univ.filter (fun u : Nˣ => (u : N) ∈ A)
    have hSc : S.card ≤ (A.filter IsUnit).card := by
      apply Finset.card_le_card_of_injOn (fun u : Nˣ => (u : N))
      · intro u hu
        simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
        simp only [Finset.coe_filter, Set.mem_ofPred_eq]
        exact ⟨hu, u.isUnit⟩
      · intro u _ v _ h
        exact Units.ext h
    have hS : Subgroup.closure (S : Set Nˣ) = ⊤ := by
      rw [eq_top_iff]
      intro u _
      have hx := unit_mem_closure_units A hA (u : N) u.isUnit
      have key : ∀ x (hx : x ∈ Submonoid.closure ((A.filter IsUnit : Finset N) : Set N))
          (h : IsUnit x), h.unit ∈ Subgroup.closure (S : Set Nˣ) := by
        intro x hx
        induction hx using Submonoid.closure_induction with
        | mem a ha =>
          intro h
          apply Subgroup.subset_closure
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha
          simp [S, ha.1]
        | one =>
          intro h
          have : h.unit = 1 := Units.ext rfl
          rw [this]; exact Subgroup.one_mem _
        | mul a b _ _ iha ihb =>
          intro h
          have ha := isUnit_of_mul_isUnit_left h
          have hb := isUnit_of_mul_isUnit_right h
          have : h.unit = ha.unit * hb.unit := Units.ext rfl
          rw [this]
          exact Subgroup.mul_mem _ (iha ha) (ihb hb)
      have := key _ hx u.isUnit
      have e : u.isUnit.unit = u := Units.ext rfl
      rwa [e] at this
    have hg : grank Nˣ ≤ S.card := Nat.sInf_le ⟨S, rfl, hS⟩
    have hr : relRank N (IsUnit.submonoid N) ≤ (A.filter (fun x => ¬ IsUnit x)).card := by
      apply Nat.sInf_le
      refine ⟨_, rfl, ?_⟩
      rw [eq_top_iff, ← hA, Submonoid.closure_le]
      intro x hx
      apply Submonoid.subset_closure
      by_cases hu : IsUnit x
      · exact Or.inl hu
      · exact Or.inr (by simp [hu, show x ∈ A from hx])
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (p := IsUnit)
    unfold mrank
    rw [← hAcard]
    omega
