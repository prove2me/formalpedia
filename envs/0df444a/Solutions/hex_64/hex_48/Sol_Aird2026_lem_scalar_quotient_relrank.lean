-- Prove2me | solution 1 for Aird2026.lem_scalar_quotient_relrank
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:15:30.229974+00:00
-- url     : https://prove2.me/submissions/f714d9db-bc95-4142-b10e-e307d119847d

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

open Aird2026

open Matrix
open scoped MatrixGroups

private lemma transfer {M N : Type} [Monoid M] [Monoid N] [Finite M] (f : M → N)
    (hf : ∀ s : Finset M, Submonoid.closure ((IsUnit.submonoid M : Set M) ∪ s) = ⊤ →
      Submonoid.closure ((IsUnit.submonoid N : Set N) ∪ (f '' (s : Set M))) = ⊤) :
    relRank N (IsUnit.submonoid N) ≤ relRank M (IsUnit.submonoid M) := by
  classical
  let _ := Fintype.ofFinite M
  apply le_csInf
  · exact ⟨_, Finset.univ, rfl, by simp⟩
  rintro _ ⟨s, rfl, hs⟩
  refine le_trans (b := (s.image f).card) (csInf_le (OrderBot.bddBelow _) ?_) Finset.card_image_le
  exact ⟨s.image f, rfl, by rw [Finset.coe_image]; exact hf s hs⟩

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    relRank (PMnm n m) (IsUnit.submonoid (PMnm n m)) =
      relRank (Mnm n m) (IsUnit.submonoid (Mnm n m)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  let q := (scalarCon n m).mk'
  have hq : Function.Surjective q := (scalarCon n m).mk'_surjective
  have : Finite (PMnm n m) := Finite.of_surjective q hq
  have fiber (x y : Mnm n m) (h : q x = q y) : ∃ a : Mnm n m, IsUnit a ∧ x = a * y := by
    obtain ⟨u, hu⟩ := (scalarCon n m).eq.mp h
    refine ⟨(u : ZMod m) • (1 : Mnm n m), ?_, by rw [Matrix.smul_mul, one_mul, hu]⟩
    apply IsUnit.of_mul_eq_one ((↑(u⁻¹) : ZMod m) • (1 : Mnm n m))
    rw [Matrix.smul_mul, one_mul, smul_smul, Units.mul_inv, one_smul]
  apply le_antisymm
  · apply transfer q
    intro s hs
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := hq y
    suffices Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set _) ∪ s) ≤
        (Submonoid.closure ((IsUnit.submonoid (PMnm n m) : Set _) ∪ q '' (s : Set _))).comap q by
      exact this (show x ∈ _ by rw [hs]; trivial)
    apply Submonoid.closure_le.mpr
    rintro z (hz | hz)
    · exact Submonoid.subset_closure (Or.inl (IsUnit.map q (show IsUnit z from hz)))
    · exact Submonoid.subset_closure (Or.inr ⟨z, hz, rfl⟩)
  · let f := Function.surjInv hq
    have hf : Function.RightInverse f q := Function.rightInverse_surjInv hq
    apply transfer f
    intro s hs
    let H := Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set _) ∪ f '' (s : Set _))
    have hunit {z} (hz : IsUnit z) : z ∈ H := Submonoid.subset_closure (Or.inl hz)
    have hall : (⊤ : Submonoid (PMnm n m)) ≤ H.map q := by
      rw [← hs]
      apply Submonoid.closure_le.mpr
      rintro z (hz | hz)
      · obtain ⟨w, hw⟩ := (show IsUnit z from hz).exists_right_inv
        obtain ⟨a, ha, he⟩ := fiber (f z * f w) 1 (by rw [map_mul, hf z, hf w, hw, map_one])
        rw [mul_one] at he
        exact ⟨f z, hunit (isUnit_of_mul_isUnit_left (he.symm ▸ ha : IsUnit (f z * f w))), hf z⟩
      · exact ⟨f z, Submonoid.subset_closure (Or.inr ⟨z, hz, rfl⟩), hf z⟩
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := hall (show q x ∈ ⊤ from trivial)
    obtain ⟨a, ha, rfl⟩ := fiber x y he.symm
    exact H.mul_mem (hunit ha) hy
