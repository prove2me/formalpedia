-- Prove2me | solution 1 for PrecDTree.Main.claim_4_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:30:32.782507+00:00
-- url     : https://prove2.me/submissions/bd7c3189-5f1b-42ce-9934-ca5c64ae8685

import Mathlib
import Definitions.hex_8d.hex_d3.Def_PrecDTree_Main_RBSC

set_option autoImplicit false

namespace PrecDTree.Main

namespace C43

open Classical

variable (I : RBInstance)

/-- One set of `S*` covering the blue element `u`, if any. -/
noncomputable def pick (Sstar : Finset (Fin I.m)) (u : Fin I.n) : Option (Fin I.m) :=
  (Sstar.filter fun S => u ∈ I.blue S).toList.head?

theorem pick_mem (Sstar : Finset (Fin I.m)) (u : Fin I.n) (S : Fin I.m)
    (h : pick I Sstar u = some S) : S ∈ Sstar ∧ u ∈ I.blue S := by
  unfold pick at h
  have := List.mem_of_mem_head? h
  rw [Finset.mem_toList, Finset.mem_filter] at this
  exact this

theorem pick_some (Sstar : Finset (Fin I.m)) (u : Fin I.n) (hu : u ∈ I.blueCov Sstar) :
    ∃ S, pick I Sstar u = some S := by
  unfold RBInstance.blueCov at hu
  obtain ⟨S, hS, huS⟩ := Finset.mem_biUnion.1 hu
  have hne : (Sstar.filter fun S => u ∈ I.blue S).toList ≠ [] := by
    rw [ne_eq, Finset.toList_eq_nil, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
    exact ⟨S, Finset.mem_filter.2 ⟨hS, huS⟩⟩
  unfold pick
  cases h : (Sstar.filter fun S => u ∈ I.blue S).toList with
  | nil => exact absurd h hne
  | cons a l => exact ⟨a, rfl⟩

theorem part2 (Sstar : Finset (Fin I.m)) (ht : I.t ≤ (I.blueCov Sstar).card)
    (hopt : (I.redCov Sstar).card = I.opt) :
    ∃ s : LPSol I, LPFeasible I I.opt s ∧ (∀ S, s.x S = if S ∈ Sstar then 1 else 0) ∧
      ∀ r, s.y r = if r ∈ I.redCov Sstar then 1 else 0 := by
  obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq ht
  set R := I.redCov Sstar
  let y : Fin I.k → ℝ := fun r => if r ∈ R then 1 else 0
  let x : Fin I.m → ℝ := fun S => if S ∈ Sstar then 1 else 0
  let z : Fin I.n → ℝ := fun u => if u ∈ Z then 1 else 0
  let a : Fin I.n → Fin I.m → ℝ := fun u S => if u ∈ Z ∧ pick I Sstar u = some S then 1 else 0
  let yy : Fin I.k → Fin I.k → ℝ := fun r q => y r * y q
  have a01 : ∀ u S, 0 ≤ a u S ∧ a u S ≤ 1 := by
    intro u S; simp only [a]; split_ifs <;> norm_num
  have a1 : ∀ u S, a u S ≠ 0 → u ∈ Z ∧ S ∈ Sstar ∧ u ∈ I.blue S := by
    intro u S h
    simp only [a] at h
    split_ifs at h with hh
    · exact ⟨hh.1, pick_mem I Sstar u S hh.2⟩
    · exact absurd rfl h
  -- the sum of `a u ·` over any finset is at most `z u`
  have asum : ∀ u (F : Finset (Fin I.m)), ∑ S ∈ F, a u S ≤ z u := by
    intro u F
    rcases hp : pick I Sstar u with _ | S0
    · have : ∀ S ∈ F, a u S = 0 := by
        intro S _; simp only [a, hp, reduceCtorEq, and_false, if_false]
      rw [Finset.sum_eq_zero this]
      simp only [z]; split_ifs <;> norm_num
    · have hoth : ∀ S, S ≠ S0 → a u S = 0 := by
        intro S hS
        simp only [a, hp, Option.some.injEq]
        rw [if_neg]; rintro ⟨_, h⟩; exact hS h.symm
      have hle : a u S0 ≤ z u := by
        simp only [a, z, hp]; split_ifs <;> simp_all
      by_cases hF : S0 ∈ F
      · rw [Finset.sum_eq_single S0 (fun S _ hS => hoth S hS) (fun h => absurd hF h)]
        exact hle
      · rw [Finset.sum_eq_zero (fun S hS => hoth S (fun e => hF (e ▸ hS)))]
        simp only [z]; split_ifs <;> norm_num
  have zsum : ∑ u, z u = (I.t : ℝ) := by
    simp only [z]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hZcard]
  have ysum : ∑ r, y r = (R.card : ℝ) := by
    simp only [y]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- the total of `a` over any family is at most `t`
  have atot : ∀ (F : Finset (Fin I.m)), ∑ S ∈ F, ∑ u ∈ I.blue S, a u S ≤ (I.t : ℝ) := by
    intro F
    calc ∑ S ∈ F, ∑ u ∈ I.blue S, a u S ≤ ∑ S ∈ F, ∑ u, a u S := by
          refine Finset.sum_le_sum fun S _ => ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun u _ _ => (a01 u S).1)
      _ = ∑ u, ∑ S ∈ F, a u S := Finset.sum_comm
      _ ≤ ∑ u, z u := Finset.sum_le_sum fun u _ => asum u F
      _ = I.t := zsum
  refine ⟨⟨y, x, z, a, yy⟩, ?_, fun S => rfl, fun r => rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; simp only [y]; split_ifs <;> norm_num
  · intro S; simp only [x]; split_ifs <;> norm_num
  · intro u; simp only [z]; split_ifs <;> norm_num
  · intro S u _; exact a01 u S
  · intro r q; simp only [yy, y]; split_ifs <;> norm_num
  · -- (2) red budget
    show ∑ r, y r ≤ (I.opt : ℝ)
    rw [ysum, hopt]
  · exact zsum
  · -- (3)
    intro u
    show ∑ S ∈ Finset.univ.filter (fun S => u ∈ I.blue S), a u S = z u
    by_cases hu : u ∈ Z
    · obtain ⟨S0, hS0⟩ := pick_some I Sstar u (hZsub hu)
      have hS0m := pick_mem I Sstar u S0 hS0
      rw [Finset.sum_eq_single S0]
      · simp only [a, z, hu, hS0, true_and, if_true]
      · intro S _ hS
        simp only [a, hS0, Option.some.injEq]
        rw [if_neg]; rintro ⟨_, h⟩; exact hS h.symm
      · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ S0, hS0m.2⟩) h
    · have : ∀ S ∈ Finset.univ.filter (fun S => u ∈ I.blue S), a u S = 0 := by
        intro S _; simp only [a, hu, false_and, if_false]
      rw [Finset.sum_eq_zero this]
      simp only [z, hu, if_false]
  · -- (4)
    intro S u _
    show a u S ≤ x S
    by_cases h : a u S = 0
    · rw [h]; simp only [x]; split_ifs <;> norm_num
    · have := a1 u S h
      simp only [x, this.2.1, if_true]
      exact (a01 u S).2
  · -- (5)
    intro S
    show ∑ u ∈ I.blue S, a u S ≤ (I.t : ℝ) * x S
    by_cases hS : S ∈ Sstar
    · simp only [x, hS, if_true, mul_one]
      have := atot {S}
      simpa using this
    · have : ∀ u ∈ I.blue S, a u S = 0 := by
        intro u _
        by_contra h
        exact hS (a1 u S h).2.1
      rw [Finset.sum_eq_zero this]
      simp only [x, hS, if_false, mul_zero, le_refl]
  · -- (6)
    intro S r hr
    show x S ≤ y r
    by_cases hS : S ∈ Sstar
    · have : r ∈ R := Finset.mem_biUnion.2 ⟨S, hS, hr⟩
      simp only [x, y, hS, this, if_true, le_refl]
    · simp only [x, hS, if_false, y]; split_ifs <;> norm_num
  · -- (7)
    intro r u
    show ∑ S ∈ Finset.univ.filter (fun S => r ∈ I.red S ∧ u ∈ I.blue S), a u S ≤ y r
    by_cases hr : r ∈ R
    · simp only [y, hr, if_true]
      refine (asum u _).trans ?_
      simp only [z]; split_ifs <;> norm_num
    · have : ∀ S ∈ Finset.univ.filter (fun S => r ∈ I.red S ∧ u ∈ I.blue S), a u S = 0 := by
        intro S hS
        by_contra h
        rw [Finset.mem_filter] at hS
        exact hr (Finset.mem_biUnion.2 ⟨S, (a1 u S h).2.1, hS.2.1⟩)
      rw [Finset.sum_eq_zero this]
      simp only [y, hr, if_false, le_refl]
  · -- (8)
    intro r
    show ∑ S ∈ Finset.univ.filter (fun S => r ∈ I.red S), ∑ u ∈ I.blue S, a u S ≤
      (I.t : ℝ) * y r
    by_cases hr : r ∈ R
    · simp only [y, hr, if_true, mul_one]
      exact atot _
    · have : ∀ S ∈ Finset.univ.filter (fun S => r ∈ I.red S), ∑ u ∈ I.blue S, a u S = 0 := by
        intro S hS
        refine Finset.sum_eq_zero fun u _ => ?_
        by_contra h
        rw [Finset.mem_filter] at hS
        exact hr (Finset.mem_biUnion.2 ⟨S, (a1 u S h).2.1, hS.2⟩)
      rw [Finset.sum_eq_zero this]
      simp only [y, hr, if_false, mul_zero, le_refl]
  · -- (9)
    intro S r hr q hq
    show x S ≤ y r * y q
    by_cases hS : S ∈ Sstar
    · have h1 : r ∈ R := Finset.mem_biUnion.2 ⟨S, hS, hr⟩
      have h2 : q ∈ R := Finset.mem_biUnion.2 ⟨S, hS, hq⟩
      simp only [x, y, hS, h1, h2, if_true, mul_one, le_refl]
    · simp only [x, hS, if_false, y]; split_ifs <;> norm_num
  · -- (10)
    intro r
    show ∑ q, y r * y q ≤ (I.opt : ℝ) * y r
    rw [← Finset.mul_sum, ysum, hopt, mul_comm]

theorem main (hI : I.Feasible) :
    (∃ s : LPSol I, LPFeasible I I.opt s) ∧
      ∀ Sstar : Finset (Fin I.m), I.t ≤ (I.blueCov Sstar).card →
        (I.redCov Sstar).card = I.opt →
        ∃ s : LPSol I, LPFeasible I I.opt s ∧ (∀ S, s.x S = if S ∈ Sstar then 1 else 0) ∧
          ∀ r, s.y r = if r ∈ I.redCov Sstar then 1 else 0 := by
  refine ⟨?_, fun Sstar h1 h2 => part2 I Sstar h1 h2⟩
  have hmem : I.opt ∈
      {c | ∃ C : Finset (Fin I.m), I.t ≤ (I.blueCov C).card ∧ (I.redCov C).card = c} :=
    Nat.sInf_mem ⟨_, Finset.univ, hI, rfl⟩
  obtain ⟨C, hC1, hC2⟩ := hmem
  obtain ⟨s, hs, _⟩ := part2 I C hC1 hC2
  exact ⟨s, hs⟩

end C43

end PrecDTree.Main

open PrecDTree.Main in
theorem solution (I : RBInstance) (hI : I.Feasible) :
    (∃ s : LPSol I, LPFeasible I I.opt s) ∧
      ∀ Sstar : Finset (Fin I.m), I.t ≤ (I.blueCov Sstar).card →
        (I.redCov Sstar).card = I.opt →
        ∃ s : LPSol I, LPFeasible I I.opt s ∧ (∀ S, s.x S = if S ∈ Sstar then 1 else 0) ∧
          ∀ r, s.y r = if r ∈ I.redCov Sstar then 1 else 0 :=
  C43.main I hI

#print axioms solution
