-- Prove2me | solution 1 for TransducerLCU.cayleySelectSandwich
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T13:29:42.911839+00:00
-- url     : https://prove2.me/submissions/073f5c3d-316a-4a73-993d-b1a1625fdf36

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Kronecker

private abbrev Stage {Ix : Type} (C : Ix → ℕ) := Σ j : Ix, Fin (C j + 1)

private abbrev ClockBasis (H Ix : Type) (C : Ix → ℕ) :=
  (Ix × H) ⊕ ((Σ j : Ix, Fin (C j)) × H)

private def inLayout {H Ix : Type} (C : Ix → ℕ) :
    ClockBasis H Ix C ≃ H × Stage C where
  toFun
    | .inl (j, x) => (x, ⟨j, 0⟩)
    | .inr (⟨j, k⟩, x) => (x, ⟨j, k.succ⟩)
  invFun z := Fin.cases (.inl (z.2.1, z.1))
    (fun k => .inr (⟨z.2.1, k⟩, z.1)) z.2.2
  left_inv := by
    rintro (⟨j, x⟩ | ⟨⟨j, k⟩, x⟩) <;> simp
  right_inv := by
    rintro ⟨x, ⟨j, k⟩⟩
    induction k using Fin.cases <;> simp

private def outLayout {H Ix : Type} (C : Ix → ℕ) :
    ClockBasis H Ix C ≃ H × Stage C where
  toFun
    | .inl (j, x) => (x, ⟨j, Fin.last (C j)⟩)
    | .inr (⟨j, k⟩, x) => (x, ⟨j, k.castSucc⟩)
  invFun z := Fin.lastCases (.inl (z.2.1, z.1))
    (fun k => .inr (⟨z.2.1, k⟩, z.1)) z.2.2
  left_inv := by
    rintro (⟨j, x⟩ | ⟨⟨j, k⟩, x⟩) <;> simp
  right_inv := by
    rintro ⟨x, ⟨j, k⟩⟩
    induction k using Fin.lastCases <;> simp

private theorem unitaryRelabel {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (U : Matrix B B ℂ)
    (hU : U ∈ Matrix.unitaryGroup B ℂ) (e f : A ≃ B) :
    U.submatrix e f ∈ Matrix.unitaryGroup A ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change U.submatrix e f * (U.submatrix e f)ᴴ = 1
  have hh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hh,
    Matrix.submatrix_one_equiv]

private theorem unitaryBlockDiagonal {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : B → Matrix A A ℂ) (hM : ∀ b, M b ∈ Matrix.unitaryGroup A ℂ) :
    Matrix.blockDiagonal M ∈ Matrix.unitaryGroup (A × B) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change Matrix.blockDiagonal M * (Matrix.blockDiagonal M)ᴴ = 1
  rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  have h : (fun b => M b * (M b)ᴴ) = (1 : B → Matrix A A ℂ) := by
    funext b
    exact Matrix.mem_unitaryGroup_iff.mp (hM b)
  rw [h, Matrix.blockDiagonal_one]

private theorem unitaryFromBlocks {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix A A ℂ) (hU : U ∈ Matrix.unitaryGroup A ℂ) :
    Matrix.fromBlocks U 0 0 (1 : Matrix B B ℂ) ∈ Matrix.unitaryGroup (A ⊕ B) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change Matrix.fromBlocks U 0 0 (1 : Matrix B B ℂ) *
    (Matrix.fromBlocks U 0 0 (1 : Matrix B B ℂ))ᴴ = 1
  have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, h, Matrix.fromBlocks_one]

private theorem unitaryKronOne {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix A A ℂ) (hU : U ∈ Matrix.unitaryGroup A ℂ) :
    (U ⊗ₖ (1 : Matrix B B ℂ)) ∈ Matrix.unitaryGroup (A × B) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change (U ⊗ₖ (1 : Matrix B B ℂ)) * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ = 1
  have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, h, mul_one, Matrix.one_kronecker_one]

private theorem unitaryPhase {Sys Sig Ix : Type}
    [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] {r : ℕ} (D : SharedCircuits (Sig × Sys) Ix r)
    (i0 : Ix) (sig0 : Sig) :
    phaseOp D i0 sig0 ∈ Matrix.unitaryGroup _ ℂ := by
  let d : Ix × (Sig × Sys) → ℂ :=
    fun a => if a.1 = i0 ∧ a.2.1 = sig0 then -Complex.I else Complex.I
  have hdiag : (Complex.I • (1 - (2 : ℂ) • (Matrix.of fun a b : Ix × (Sig × Sys) =>
      if a = b ∧ a.1 = i0 ∧ a.2.1 = sig0 then (1 : ℂ) else 0))) = Matrix.diagonal d := by
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases hp : a.1 = i0 ∧ a.2.1 = sig0
      · simp [Matrix.one_apply, Matrix.diagonal_apply, d, hp]
        <;> ring
      · simp [Matrix.one_apply, Matrix.diagonal_apply, d, hp]
    · simp [Matrix.one_apply, Matrix.diagonal_apply, d, hab]
  have hd : (Matrix.diagonal d) ∈ Matrix.unitaryGroup (Ix × (Sig × Sys)) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    by_cases hp : a.1 = i0 ∧ a.2.1 = sig0 <;> simp [d, hp, Complex.I_mul_I]
  unfold phaseOp
  rw [hdiag]
  exact unitaryFromBlocks _ hd

private theorem tag_eq_same {Ix : Type} (C : Ix → ℕ) (j : Ix)
    (a b : Fin (C j + 1)) :
    (⟨j, a⟩ : Stage C) = ⟨j, b⟩ ↔ a.val = b.val := by simp [Fin.ext_iff]

private theorem tag_ne {Ix : Type} (C : Ix → ℕ) {j l : Ix} (h : j ≠ l)
    (a : Fin (C j + 1)) (b : Fin (C l + 1)) :
    (⟨j, a⟩ : Stage C) ≠ ⟨l, b⟩ :=
  fun hab => h (congrArg Sigma.fst hab)

private def slotMatrix {H Ix : Type} [Fintype H] [DecidableEq H] {r : ℕ}
    (D : SharedCircuits H Ix r) (P : Fin r → Matrix H H ℂ)
    (z : Stage D.C) : Matrix H H ℂ := Fin.cases 1 (D.Q P z.1) z.2

private theorem selectInLayout {H Ix : Type}
    [Fintype H] [DecidableEq H] [Fintype Ix] [DecidableEq Ix] {r : ℕ}
    (D : SharedCircuits H Ix r) (P : Fin r → Matrix H H ℂ) :
    (Matrix.blockDiagonal (slotMatrix D P)).submatrix (inLayout (H := H) D.C) (inLayout D.C) =
      Matrix.fromBlocks 1 0 0 (D.selQ P) := by
  ext a b
  rcases a with ⟨j, x⟩ | ⟨⟨j, k⟩, x⟩ <;> rcases b with ⟨l, y⟩ | ⟨⟨l, t⟩, y⟩
  · simp only [Matrix.submatrix_apply, inLayout, Matrix.blockDiagonal_apply,
      Matrix.fromBlocks_apply₁₁, slotMatrix, Fin.cases_zero]
    by_cases h : j = l
    · subst l
      simp [Matrix.one_apply]
    · have hstage := tag_ne D.C h 0 0
      simp [hstage, Matrix.one_apply, h]
  · simp only [Matrix.submatrix_apply, inLayout, Matrix.blockDiagonal_apply,
      Matrix.fromBlocks_apply₁₂, slotMatrix, Fin.cases_zero]
    by_cases h : j = l
    · subst l
      simp [tag_eq_same, Fin.ext_iff]
    · simp [tag_ne D.C h]
  · simp only [Matrix.submatrix_apply, inLayout, Matrix.blockDiagonal_apply,
      Matrix.fromBlocks_apply₂₁, slotMatrix, Fin.cases_succ]
    by_cases h : j = l
    · subst l
      simp [tag_eq_same, Fin.ext_iff]
    · simp [tag_ne D.C h]
  · simp only [Matrix.submatrix_apply, inLayout, Matrix.blockDiagonal_apply,
      Matrix.fromBlocks_apply₂₂, slotMatrix, Fin.cases_succ, SharedCircuits.selQ]
    by_cases h : j = l
    · subst l
      simp [tag_eq_same, Fin.ext_iff]
    · have hslot : (⟨j, k⟩ : D.SelIdx) ≠ ⟨l, t⟩ :=
        fun e => h (congrArg Sigma.fst e)
      simp [tag_ne D.C h, hslot]

set_option maxHeartbeats 600000 in
private theorem clockInOutLayout {Sys Sig Ix : Type}
    [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r)
    (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) :
    (Matrix.blockDiagonal (fun z : Stage D.C => D.G z.1 z.2 * slotMatrix D P z)).submatrix
      (outLayout D.C) (inLayout D.C) = selectTransducer D P := by
  ext a b
  rcases a with ⟨j, x⟩ | ⟨⟨j, k⟩, x⟩ <;> rcases b with ⟨l, y⟩ | ⟨⟨l, t⟩, y⟩
  · simp only [Matrix.submatrix_apply, outLayout, inLayout, Matrix.blockDiagonal_apply,
      selectTransducer, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, clockD]
    by_cases h : j = l
    · subst l
      by_cases hz : D.C j = 0
      · have hk : Fin.last (D.C j) = 0 := Fin.ext (by simpa using hz)
        simp [hk, hz, slotMatrix]
      · simp [tag_eq_same, Fin.ext_iff, hz]
    · simp [h, tag_ne D.C h]
  · simp only [Matrix.submatrix_apply, outLayout, inLayout, Matrix.blockDiagonal_apply,
      selectTransducer, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, clockE]
    by_cases h : j = l
    · subst l
      by_cases hk : t.val + 1 = D.C j
      · have he : Fin.last (D.C j) = t.succ := Fin.ext (by simpa using hk.symm)
        simp [he, hk, slotMatrix]
      · simp [tag_eq_same, Fin.ext_iff, hk, Ne.symm hk]
    · simp [h, tag_ne D.C h]
  · simp only [Matrix.submatrix_apply, outLayout, inLayout, Matrix.blockDiagonal_apply,
      selectTransducer, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, clockB]
    by_cases h : j = l
    · subst l
      by_cases hk : k.val = 0
      · have he : k.castSucc = 0 := Fin.ext (by simpa using hk)
        simp [he, hk, slotMatrix]
      · simp [tag_eq_same, Fin.ext_iff, hk]
    · simp [h, tag_ne D.C h]
  · simp only [Matrix.submatrix_apply, outLayout, inLayout, Matrix.blockDiagonal_apply,
      selectTransducer, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, clockT]
    by_cases h : j = l
    · subst l
      by_cases hk : k.val = t.val + 1
      · have he : k.castSucc = t.succ := Fin.ext (by simpa using hk)
        simp [he, hk, slotMatrix]
      · simp [tag_eq_same, Fin.ext_iff, hk]
    · simp [h, tag_ne D.C h]

set_option maxHeartbeats 600000 in
theorem solution
    {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig]
    [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (Up : Matrix Ix Ix ℂ)
    (hUp : Up ∈ Matrix.unitaryGroup Ix ℂ) :
    ∃ W₀ W₁ : Matrix ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys)))
        ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys))) ℂ,
      W₀ ∈ Matrix.unitaryGroup _ ℂ ∧ W₁ ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        cayleyS D i0 sig0 Up P = W₁ * Matrix.fromBlocks 1 0 0 (D.selQ P) * W₀ := by
  let G := fun z : Stage D.C => D.G z.1 z.2
  let B := (Matrix.blockDiagonal G).submatrix (outLayout (H := Sig × Sys) D.C) (inLayout D.C)
  have hB : B ∈ Matrix.unitaryGroup _ ℂ :=
    unitaryRelabel _ (unitaryBlockDiagonal G fun z => D.G_unitary z.1 z.2) _ _
  have hUpBig : bigUp D Up ∈ Matrix.unitaryGroup _ ℂ :=
    unitaryFromBlocks _ (unitaryKronOne (B := Sig × Sys) Up hUp)
  have hUpAdj : (bigUp D Up)ᴴ ∈ Matrix.unitaryGroup _ ℂ :=
    (Matrix.mem_unitaryGroup_iff.mpr (by
      change (bigUp D Up)ᴴ * ((bigUp D Up)ᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hUpBig))
  refine ⟨bigUp D Up, phaseOp D i0 sig0 * (bigUp D Up)ᴴ * B, hUpBig,
    (Matrix.unitaryGroup _ ℂ).mul_mem
      ((Matrix.unitaryGroup _ ℂ).mul_mem (unitaryPhase D i0 sig0) hUpAdj) hB, ?_⟩
  intro P
  have hFactor : selectTransducer D P = B * Matrix.fromBlocks 1 0 0 (D.selQ P) := by
    rw [← selectInLayout D P]
    unfold B
    rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
    exact (clockInOutLayout D P).symm
  rw [cayleyS, hFactor]
  simp only [mul_assoc]
