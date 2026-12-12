-- Prove2me | solution 1 for MindUploadOpen.DirectionalGluing.component_menu
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T10:00:32.732749+00:00
-- url     : https://prove2.me/submissions/6e0c879c-ef65-40eb-9914-9662149a8776

import Definitions.hex_0f.hex_66.Def_MOP_DirectionalGluing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MindUploadOpen.CTLNGrowth MindUploadOpen.DirectionalGluing
open scoped BigOperators

set_option linter.unusedVariables false in
theorem solution
    (n N : ℕ) (B : NonEdgeMatrix n) (hB : ∀ i, B i i = false)
    (ε δ θ : ℝ) (hlegal : Legal ε δ) (hθ : 0 < θ)
    (hnd : Nondegenerate (systemMatrix B ε δ))
    (P : Fin (N + 1) → Finset (Fin n))
    (hpartition : Partition P) (hsimple : SimplyEmbedded B P)
    (σ : Finset (Fin n)) (hσ : FixedSupportIn B ε δ θ Finset.univ σ) :
    ∀ i, σ ∩ P i = ∅ ∨ FixedSupportIn B ε δ θ (P i) (σ ∩ P i) := by
  classical
  intro i
  by_cases hem : σ ∩ P i = ∅
  · exact Or.inl hem
  right
  let U := σ ∩ P i
  let V := σ \ P i
  let A := systemMatrix B ε δ
  have hU : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
  obtain ⟨a, ha⟩ := hU
  have haσ : a ∈ σ := (Finset.mem_inter.mp ha).1
  have haP : a ∈ P i := (Finset.mem_inter.mp ha).2
  rcases hσ with ⟨_, x, _, hxpos, hxOn, hxOff⟩
  have hδ := hlegal.2.1
  have hε1 : ε < 1 := hlegal.2.2.trans ((div_lt_iff₀ (by linarith)).2 (by linarith))
  have hA (j k : Fin n) : 0 < A j k := by
    change 0 < systemMatrix B ε δ j k
    unfold systemMatrix
    split
    · exact zero_lt_one
    · split <;> linarith
  have hcol (k : Fin n) (hk : k ∈ P i) (j : Fin n) (hj : j ∉ P i) : A k j = A a j := by
    have hkj : k ≠ j := fun e => hj (e ▸ hk)
    have haj : a ≠ j := fun e => hj (e ▸ haP)
    change systemMatrix B ε δ k j = systemMatrix B ε δ a j
    rcases hsimple i j hj with hall | hnone
    · simp [systemMatrix, hkj, haj, (hall k hk).2, (hall a haP).2]
    · have hfalse (l : Fin n) (hl : l ∈ P i) : B l j = true := by
        cases e : B l j with
        | false => exact (hnone l hl ⟨fun he => hj (he.symm ▸ hl), e⟩).elim
        | true => rfl
      simp [systemMatrix, hkj, haj, hfalse k hk, hfalse a haP]
  let C := ∑ j ∈ V, A a j * x j
  have hsdiff : σ \ U = V := by
    ext j
    simp [U, V]
  have hsplit (k : Fin n) (hk : k ∈ P i) :
      (∑ j ∈ σ, A k j * x j) = (∑ j ∈ U, A k j * x j) + C := by
    have hs := Finset.sum_sdiff (f := fun j => A k j * x j)
      (show U ⊆ σ from Finset.inter_subset_left)
    rw [hsdiff] at hs
    have hc : (∑ j ∈ V, A k j * x j) = C := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcol k hk j (Finset.mem_sdiff.mp hj).2]
    rw [hc] at hs
    linarith
  let b := θ - C
  have haOn : (∑ j ∈ U, A a j * x j) = b := by
    have hh := hxOn a haσ
    change (∑ j ∈ σ, A a j * x j) = θ at hh
    rw [hsplit a haP] at hh
    dsimp [b]
    linarith
  have hb : 0 < b := by
    rw [← haOn]
    exact Finset.sum_pos (fun j hj => mul_pos (hA a j) (hxpos j (Finset.mem_inter.mp hj).1)) ⟨a, ha⟩
  let q := θ / b
  have hq : 0 < q := div_pos hθ hb
  have hqb : q * b = θ := div_mul_cancel₀ θ hb.ne'
  let y (j : Fin n) := if j ∈ U then q * x j else 0
  have hySum (k : Fin n) : (∑ j ∈ U, A k j * y j) = q * (∑ j ∈ U, A k j * x j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [y, if_pos hj]
    ring
  change FixedSupportIn B ε δ θ (P i) U
  refine ⟨Finset.inter_subset_right, y, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [y, hj]
  · intro j hj
    simpa [y, hj] using mul_pos hq (hxpos j (Finset.mem_inter.mp hj).1)
  · intro k hk
    change (∑ j ∈ U, A k j * y j) = θ
    rw [hySum, ← hqb]
    congr 1
    have hglob := hxOn k (Finset.mem_inter.mp hk).1
    change (∑ j ∈ σ, A k j * x j) = θ at hglob
    rw [hsplit k (Finset.mem_inter.mp hk).2] at hglob
    dsimp [b]
    linarith
  · intro k hk hkU
    have hkσ : k ∉ σ := fun h => hkU (Finset.mem_inter.mpr ⟨h, hk⟩)
    have hglob := hxOff k (Finset.mem_univ _) hkσ
    change θ ≤ ∑ j ∈ σ, A k j * x j at hglob
    rw [hsplit k hk] at hglob
    have hl : b ≤ ∑ j ∈ U, A k j * x j := by
      dsimp [b]
      linarith
    change θ ≤ ∑ j ∈ U, A k j * y j
    rw [hySum, ← hqb]
    exact mul_le_mul_of_nonneg_left hl hq.le
