-- Prove2me | solution 1 for B66P01_04.exchange_new_circuit_count
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:26:59.548568+00:00
-- url     : https://prove2.me/submissions/3b70fd51-3b64-47c3-94f9-72bbfe1758f4

import Definitions.hex_7f.hex_62.Def_B66P0104

open B66P01_04

theorem solution {α : Type*} [Finite α] (M : Matroid α) (B : Set α) (z x : α)
    (hB : M.IsBase B) (hz : z ∈ B) (hx : x ∈ M.E \ B)
    (hB' : M.IsBase (B66P01_04.swapped B z x)) :
    M.fundCircuit z (B66P01_04.swapped B z x) = M.fundCircuit x B ∧
    Nat.card ↥(B66P01_04.family M (B66P01_04.swapped B z x) \ B66P01_04.family M B) =
      Nat.card ↥(B66P01_04.affected M B z x) := by
  classical
  let T := swapped B z x
  have xz : x ≠ z := fun h => hx.2 (h ▸ hz)
  have zT : z ∉ T := by simp [T,swapped,xz.symm]
  have off {y : α} (hy : y ∉ B) (hn : y ≠ x) : y ∉ T := by simp [T,swapped,hy,hn]
  have pivot : M.fundCircuit x B = M.fundCircuit z T := by
    apply (hB.fundCircuit_isCircuit hx.1 hx.2).eq_fundCircuit_of_subset hB'.indep
    intro t ht; rcases M.fundCircuit_subset_insert x B ht with h|h
    · exact Or.inr (Or.inl h)
    · by_cases e : t = z
      · exact Or.inl e
      · exact Or.inr (Or.inr ⟨h,e⟩)
  have unchanged {y : α} (he : y ∈ M.E \ B) (hn : z ∉ M.fundCircuit y B) :
      M.fundCircuit y B = M.fundCircuit y T := by
    apply (hB.fundCircuit_isCircuit he.1 he.2).eq_fundCircuit_of_subset hB'.indep
    intro t ht; rcases M.fundCircuit_subset_insert y B ht with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h,fun e => hn (e ▸ ht)⟩)
  have key {y : α} (he : y ∈ M.E \ B) (hn : y ≠ x) :
      M.fundCircuit y T ∉ family M B ↔ z ∈ M.fundCircuit y B := by
    constructor
    · intro h; by_contra hno; exact h ⟨y,he,unchanged he hno⟩
    · intro h ⟨t,ht,eq⟩
      have yy := M.mem_fundCircuit y T
      rw [← eq] at yy
      have yt := (M.fundCircuit_subset_insert t B yy).resolve_right he.2
      subst t
      rw [eq] at h
      rcases M.fundCircuit_subset_insert y T h with e|e
      · exact he.2 (e ▸ hz)
      · exact zT e
  let f (y : ↥(affected M B z x)) : ↥(family M T \ family M B) :=
    ⟨M.fundCircuit y.val T,⟨⟨y.val,⟨y.property.1.1,off y.property.1.2 y.property.2.1⟩,rfl⟩,
      (key y.property.1 y.property.2.1).2 y.property.2.2⟩⟩
  have bi : Function.Bijective f := by
    constructor
    · intro u v hv; apply Subtype.ext
      have h : M.fundCircuit u.val T = M.fundCircuit v.val T := congrArg Subtype.val hv
      have hu := M.mem_fundCircuit u.val T
      rw [h] at hu
      exact (M.fundCircuit_subset_insert v.val T hu).resolve_right (off u.property.1.2 u.property.2.1)
    · rintro ⟨C,hC,hnot⟩; obtain ⟨y,hy,rfl⟩ := hC
      have yz : y ≠ z := by
        rintro rfl; exact hnot ⟨x,hx,pivot⟩
      have yb : y ∉ B := fun h => hy.2 (Or.inr ⟨h,yz⟩)
      have yx : y ≠ x := fun h => hy.2 (Or.inl h)
      have hey : y ∈ M.E \ B := ⟨hy.1,yb⟩
      exact ⟨⟨y,hey,yx,(key hey yx).1 hnot⟩,rfl⟩
  exact ⟨pivot.symm,(Nat.card_congr (Equiv.ofBijective f bi)).symm⟩
