-- Prove2me | solution 1 for EqualSubsetSum.Faster.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:19:52.824236+00:00
-- url     : https://prove2.me/submissions/511f0f3b-1c04-4278-a66b-36772377a360

import Mathlib
import Definitions.hex_b0.hex_5c.Def_EqualSubsetSum_Faster_Problem
import Definitions.hex_61.hex_b7.Def_EqualSubsetSum_Faster_Cube
import Theorems.hex_09.hex_cd.Thm_EqualSubsetSum_Faster_lemma_3_4

open EqualSubsetSum.Faster Finset

private def maskBits : Bool → Finset Bool
  | true => {true}
  | false => {false, true}

private def coordSet : Bool → Bool → Finset ℤ
  | true, _ => {-1, 1}
  | false, true => {0, 2}
  | false, false => {-2, 0}

private theorem coordCount (t : Bool) (x : ℤ) (lo : -2 ≤ x) (hi : x ≤ 2)
    (h : Odd x ↔ t = true) :
    ((maskBits t).filter fun b => x ∈ coordSet t b).card *
      (if x = 2 ∨ x = -2 then 2 else 1) = (maskBits t).card := by
  interval_cases x <;> cases t <;> revert h <;> decide

private theorem coordStep (t b : Bool) : ∃ c : ℤ, coordSet t b = {c, c + 2} := by
  cases t <;> cases b
  · exact ⟨-2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨-1, by decide⟩
  · exact ⟨-1, by decide⟩

theorem solution {n : ℕ} (z : Fin n → ℤ)
    (hz : ∀ d, IsSolution z d → (2 * n : ℝ) / 3 < (supp d).card) (T : Finset (Fin n)) :
    ∑ v ∈ parityClass z T, ((2 : ℝ) ^ doubledCount v)⁻¹ ≤ 2 := by
  classical
  let t (i : Fin n) := decide (i ∈ T)
  let B (i : Fin n) := maskBits (t i)
  let M := Fintype.piFinset B
  let C (m : Fin n → Bool) (i : Fin n) := coordSet (t i) (m i)
  let D := parityClass z T
  have word {v} (hv : v ∈ D) : (∀ i, v i ∈ Icc (-2 : ℤ) 2) ∧
      weightedSum v z = 0 ∧ ∀ i, Odd (v i) ↔ i ∈ T := by
    simpa only [D, parityClass, mem_filter, Fintype.mem_piFinset] using hv
  let s := 2 * n / 3 + 1
  have hs (d) (hd : IsSolution z d) : s ≤ (supp d).card := by
    have hr := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp (hz d hd)
    have hn : 2 * n < (supp d).card * 3 := by exact_mod_cast hr
    dsimp [s]
    omega
  have column (m) : (D.filter fun v => v ∈ cubeMembers (C m)).card ≤ 2 := by
    have hc : IsTranslatedCube (C m) := ⟨2, Or.inr rfl, fun i => Or.inr (coordStep _ _)⟩
    have hf : freeCoords (C m) ≤ n := by
      unfold freeCoords
      exact le_trans (Finset.card_le_card (filter_subset _ _)) (by simp)
    have hsmall : 2 * freeCoords (C m) < 3 * s := by dsimp [s]; omega
    apply (lemma_3_4 z s hs (C m) hc).2.2.1 hsmall
    · intro v hv
      exact (mem_filter.mp hv).2
    · intro v hv w hw
      exact (word (mem_filter.mp hv).1).2.1.trans (word (mem_filter.mp hw).1).2.1.symm
  have row (v) (hv : v ∈ D) :
      (M.filter fun m => v ∈ cubeMembers (C m)).card * 2 ^ doubledCount v = M.card := by
    let A (i : Fin n) := (B i).filter fun b => v i ∈ coordSet (t i) b
    have fibers : (M.filter fun m => v ∈ cubeMembers (C m)) = Fintype.piFinset A := by
      ext m
      simp only [M, A, C, cubeMembers, mem_filter, Fintype.mem_piFinset, forall_and]
    have powCount : 2 ^ doubledCount v = ∏ i, (if v i = 2 ∨ v i = -2 then 2 else 1 : ℕ) := by
      simp [Finset.prod_ite, doubledCount]
    rw [fibers, powCount, Fintype.card_piFinset, ← Finset.prod_mul_distrib]
    change _ = (Fintype.piFinset B).card
    rw [Fintype.card_piFinset]
    apply prod_congr rfl
    intro i _
    have bounds := Finset.mem_Icc.mp ((word hv).1 i)
    exact coordCount (t i) (v i) bounds.1 bounds.2 (by simpa [t] using (word hv).2.2 i)
  have total : (∑ v ∈ D, (M.filter fun m => v ∈ cubeMembers (C m)).card) ≤ M.card * 2 := calc
    _ = ∑ v ∈ D, ∑ m ∈ M, (if v ∈ cubeMembers (C m) then 1 else 0 : ℕ) := by
      simp only [Finset.card_filter]
    _ = ∑ m ∈ M, ∑ v ∈ D, (if v ∈ cubeMembers (C m) then 1 else 0 : ℕ) := Finset.sum_comm
    _ ≤ ∑ _m ∈ M, 2 := by
      apply sum_le_sum
      intro m _
      simpa only [Finset.card_filter] using column m
    _ = _ := by simp
  have hM : 0 < M.card := by
    apply Finset.card_pos.mpr
    refine ⟨fun _ => true, Fintype.mem_piFinset.mpr (fun i => ?_)⟩
    change true ∈ maskBits (t i)
    cases t i <;> decide
  have scale (v) (hv : v ∈ D) : ((2 : ℝ) ^ doubledCount v)⁻¹ * M.card =
      ((M.filter fun m => v ∈ cubeMembers (C m)).card : ℝ) := by
    have hr : ((M.filter fun m => v ∈ cubeMembers (C m)).card : ℝ) * 2 ^ doubledCount v = M.card := by
      exact_mod_cast row v hv
    rw [← hr]
    field_simp
  have scaled : (∑ v ∈ D, ((2 : ℝ) ^ doubledCount v)⁻¹) * M.card ≤ 2 * M.card := by
    rw [Finset.sum_mul, Finset.sum_congr rfl scale, mul_comm (2 : ℝ)]
    exact_mod_cast total
  have pos : (0 : ℝ) < M.card := by exact_mod_cast hM
  exact (mul_le_mul_iff_left₀ pos).mp (by first | exact scaled | simpa only [mul_comm (M.card : ℝ)] using scaled)
