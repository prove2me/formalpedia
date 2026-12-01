-- Prove2me | solution 1 for LiuHelsenDesigns.OneD.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T02:44:08.694428+00:00
-- url     : https://prove2.me/submissions/03f221b7-f160-4e70-8287-537c5aff1a1e

import Definitions.hex_9e.hex_db.Def_LiuHelsenDesigns_OneD_elementary

open LiuHelsenDesigns.OneD

private theorem add_transvection {I R : Type} [Fintype I] [DecidableEq I] [Ring R]
    {i j : I} (h : i ≠ j) (r s : R) :
    elementary i j r * elementary i j s = elementary i j (r + s) := by
  simp [elementary, Matrix.single_add, add_mul, mul_add, h.symm]
  abel

private theorem commutator_transvection {I R : Type} [Fintype I] [DecidableEq I] [Ring R]
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (r s : R) :
    elementary i k r * elementary k j s * elementary i k (-r) * elementary k j (-s) =
      elementary i j (r * s) := by
  simp [elementary, add_mul, mul_add, hij.symm, hik.symm,
    hkj.symm, add_assoc, add_left_comm, add_comm]
  simp only [← Matrix.single_neg]
  abel

private theorem mem_elementary {I R : Type} [Fintype I] [DecidableEq I] [Ring R]
    {i j : I} (h : i ≠ j) (r : R) : elementary i j r ∈ EL I R :=
  Submonoid.subset_closure ⟨i, j, h, r, rfl⟩

theorem solution (R : Type) [Ring R] (n m : ℕ) (hn : 2 ≤ n) (_hm : 2 ≤ m)
    (A : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) R)) :
    A ∈ EL (Fin n) (Matrix (Fin m) (Fin m) R) ↔
      flattenBlocks A ∈ EL (Fin n × Fin m) R := by
  let F := Matrix.compRingEquiv (Fin n) (Fin m) R
  let G := EL (Fin n) (Matrix (Fin m) (Fin m) R)
  let H := EL (Fin n × Fin m) R
  change A ∈ G ↔ F A ∈ H
  have hflatten (i j : Fin n) (b c : Fin m) (x : R) :
      F (elementary i j (Matrix.single b c x)) = elementary (i, b) (j, c) x := by
    simp only [elementary, map_add, map_one]
    congr 1
    exact Matrix.comp_single_single i j b c x
  have hforward : G ≤ H.comap F.toMonoidHom := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i, j, hij, B, rfl⟩
    change F (elementary i j B) ∈ H
    induction B using Matrix.induction_on' with
    | h_zero => simp [elementary]
    | h_add B C hB hC =>
      rw [← add_transvection hij, map_mul]
      exact H.mul_mem hB hC
    | h_std_basis b c x =>
      rw [hflatten]
      exact mem_elementary (fun he => hij (congrArg Prod.fst he)) x
  let K := G.map F.toMonoidHom
  have hcross (i j : Fin n × Fin m) (hij : i.1 ≠ j.1) (x : R) :
      elementary i j x ∈ K := by
    rcases i with ⟨i, b⟩
    rcases j with ⟨j, c⟩
    exact ⟨elementary i j (Matrix.single b c x), mem_elementary hij _, hflatten i j b c x⟩
  have hbackward : H ≤ K := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨i, j, hij, x, rfl⟩
    change elementary i j x ∈ K
    by_cases h : i.1 = j.1
    · have hw : 1 < Fintype.card (Fin n) := by
        simpa using (show 1 < n by omega)
      obtain ⟨k₀, hk₀⟩ := Fintype.exists_ne_of_one_lt_card hw i.1
      let k : Fin n × Fin m := (k₀, i.2)
      have hik : i.1 ≠ k.1 := hk₀.symm
      have hkj : k.1 ≠ j.1 := by simpa [k, ← h] using hk₀
      suffices elementary i j (x * 1) ∈ K by simpa only [mul_one] using this
      rw [← commutator_transvection hij (fun e => hik (congrArg Prod.fst e))
        (fun e => hkj (congrArg Prod.fst e))]
      exact K.mul_mem (K.mul_mem (K.mul_mem (hcross i k hik x) (hcross k j hkj 1))
        (hcross i k hik (-x))) (hcross k j hkj (-1))
    · exact hcross i j h x
  constructor
  · exact fun h => hforward h
  · intro h
    obtain ⟨B, hB, hEq⟩ := hbackward h
    exact (F.injective hEq) ▸ hB
