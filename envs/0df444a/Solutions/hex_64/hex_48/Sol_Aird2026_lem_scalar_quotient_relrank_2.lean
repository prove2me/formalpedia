-- Prove2me | solution 2 for Aird2026.lem_scalar_quotient_relrank
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:23:56.696515+00:00
-- url     : https://prove2.me/submissions/62790500-ebb2-486b-b677-0079b1a3c160

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    relRank (PMnm n m) (IsUnit.submonoid (PMnm n m)) =
      relRank (Mnm n m) (IsUnit.submonoid (Mnm n m)) := by
  haveI : NeZero m := ⟨by omega⟩
  let π : Mnm n m →* PMnm n m := (scalarCon n m).mk'
  have hπ : ∀ A B : Mnm n m, π A = π B ↔ ∃ u : (ZMod m)ˣ, A = (u : ZMod m) • B := by
    intro A B
    exact Con.eq (scalarCon n m)
  have hsurj : Function.Surjective π := Con.mk'_surjective
  have hlift : ∀ A : Mnm n m, IsUnit (π A) → IsUnit A := by
    intro A hA
    obtain ⟨B, hB⟩ := hsurj (↑hA.unit⁻¹)
    have h1 : π (A * B) = π 1 := by
      rw [map_mul, hB, map_one]
      have := hA.unit.mul_inv
      simpa using this
    obtain ⟨u, hu⟩ := (hπ _ _).1 h1
    have h2 : A * ((↑u⁻¹ : ZMod m) • B) = 1 := by
      rw [Matrix.mul_smul, hu, smul_smul]
      simp
    have h3 : ((↑u⁻¹ : ZMod m) • B) * A = 1 := mul_eq_one_comm.1 h2
    exact ⟨⟨A, _, h2, h3⟩, rfl⟩
  have hunit : ∀ u : (ZMod m)ˣ, IsUnit ((u : ZMod m) • (1 : Mnm n m)) := by
    intro u
    refine ⟨⟨(u : ZMod m) • 1, (↑u⁻¹ : ZMod m) • 1, ?_, ?_⟩, rfl⟩ <;>
      simp [smul_smul]
  have hfin : Finite (Mnm n m) := inferInstance
  haveI : Finite (PMnm n m) := Finite.of_surjective π hsurj
  -- M-side to PM-side
  have hA : ∀ k ∈ {k : ℕ | ∃ T : Finset (Mnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) = ⊤},
      ∃ k' ≤ k, k' ∈ {k : ℕ | ∃ T : Finset (PMnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (PMnm n m) : Set (PMnm n m)) ∪ (T : Set (PMnm n m))) = ⊤} := by
    classical
    rintro k ⟨T, hT, hc⟩
    refine ⟨(T.image π).card, hT ▸ Finset.card_image_le, T.image π, rfl, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨A, rfl⟩ := hsurj x
    have : A ∈ Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) := by
      rw [hc]; trivial
    have h2 := Submonoid.mem_map_of_mem π this
    rw [MonoidHom.map_mclosure] at h2
    refine Submonoid.closure_mono ?_ h2
    rintro y ⟨z, hz | hz, rfl⟩
    · exact Or.inl (IsUnit.map π hz)
    · exact Or.inr (by simpa using Finset.mem_image_of_mem π (Finset.mem_coe.1 hz))
  have hB : ∀ k ∈ {k : ℕ | ∃ T : Finset (PMnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (PMnm n m) : Set (PMnm n m)) ∪ (T : Set (PMnm n m))) = ⊤},
      ∃ k' ≤ k, k' ∈ {k : ℕ | ∃ T : Finset (Mnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) = ⊤} := by
    classical
    rintro k ⟨T', hT, hc⟩
    let s : PMnm n m → Mnm n m := fun x => (hsurj x).choose
    have hs : ∀ x, π (s x) = x := fun x => (hsurj x).choose_spec
    refine ⟨(T'.image s).card, hT ▸ Finset.card_image_le, T'.image s, rfl, ?_⟩
    set C := Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ ((T'.image s : Finset (Mnm n m)) : Set (Mnm n m))) with hC
    have hDle : Submonoid.closure ((IsUnit.submonoid (PMnm n m) : Set (PMnm n m)) ∪ (T' : Set (PMnm n m))) ≤ C.map π := by
      rw [Submonoid.closure_le]
      rintro y (hy | hy)
      · obtain ⟨B, rfl⟩ := hsurj y
        have hBu : IsUnit B := hlift B hy
        exact ⟨B, Submonoid.subset_closure (Or.inl hBu), rfl⟩
      · exact ⟨s y, Submonoid.subset_closure (Or.inr (by simpa using ⟨y, hy, rfl⟩)), hs y⟩
    rw [hc] at hDle
    rw [eq_top_iff]
    intro A _
    obtain ⟨B, hBC, hB⟩ := hDle (Submonoid.mem_top (π A))
    obtain ⟨u, hu⟩ := (hπ _ _).1 hB.symm
    have : A = ((u : ZMod m) • (1 : Mnm n m)) * B := by
      rw [smul_mul_assoc, one_mul]; exact hu
    rw [this]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure (Or.inl (hunit u))) hBC
  have hne1 : {k : ℕ | ∃ T : Finset (Mnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (Mnm n m) : Set (Mnm n m)) ∪ (T : Set (Mnm n m))) = ⊤}.Nonempty := by
    classical
    haveI := Fintype.ofFinite (Mnm n m)
    exact ⟨_, Finset.univ, rfl, by
      rw [eq_top_iff]; intro x _
      exact Submonoid.subset_closure (Or.inr (by simp))⟩
  have hne2 : {k : ℕ | ∃ T : Finset (PMnm n m), T.card = k ∧
      Submonoid.closure ((IsUnit.submonoid (PMnm n m) : Set (PMnm n m)) ∪ (T : Set (PMnm n m))) = ⊤}.Nonempty := by
    classical
    haveI := Fintype.ofFinite (PMnm n m)
    exact ⟨_, Finset.univ, rfl, by
      rw [eq_top_iff]; intro x _
      exact Submonoid.subset_closure (Or.inr (by simp))⟩
  unfold relRank
  apply le_antisymm
  · obtain ⟨k', hk', hk'm⟩ := hA _ (Nat.sInf_mem hne1)
    exact (Nat.sInf_le hk'm).trans hk'
  · obtain ⟨k', hk', hk'm⟩ := hB _ (Nat.sInf_mem hne2)
    exact (Nat.sInf_le hk'm).trans hk'

end Aird2026

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.relRank (Aird2026.PMnm n m) (IsUnit.submonoid (Aird2026.PMnm n m)) =
      Aird2026.relRank (Aird2026.Mnm n m) (IsUnit.submonoid (Aird2026.Mnm n m)) :=
  Aird2026.main n m hn hm
