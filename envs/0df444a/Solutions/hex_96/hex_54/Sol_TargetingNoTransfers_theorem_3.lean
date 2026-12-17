-- Prove2me | solution 1 for TargetingNoTransfers.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:05:09.974318+00:00
-- url     : https://prove2.me/submissions/b9dced43-57e5-42f0-835d-0ecc45c2468c

import Theorems.hex_8f.hex_4a.Thm_TargetingNoTransfers_mixed_supply_improvement
import Theorems.hex_e9.hex_a2.Thm_TargetingNoTransfers_uniform_redistribution_bound
import Theorems.hex_de.hex_24.Thm_TargetingNoTransfers_uniform_assignment_benchmark
import Theorems.hex_78.hex_26.Thm_TargetingNoTransfers_group_value_upper
open MeasureTheory TargetingNoTransfers

theorem solution {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (sr : Fin R → Pt N)
    (hsr : SolvesOuter GP sr) :
    ∀ r : Fin R,
      ((∀ i, 0 < sr r i) ∨ (∀ i, sr r i = 0)) ∧
      ((∀ i, vGroup GP r i ≤ maxOther (fun k => etaGroup GP k i) r) →
        (∃ i, vGroup GP r i < maxOther (fun k => etaGroup GP k i) r) → ∀ i, sr r i = 0) ∧
      ((∃ B : Finset (Fin N), B.Nonempty ∧
          ∑ i ∈ Bᶜ, GP.s i * (maxOther (fun l => vGroup GP l i) r -
              maxOther (fun k => etaGroup GP k i) r) <
            ∑ i ∈ B, GP.s i * (etaGroup GP r i - maxOther (fun l => vGroup GP l i) r)) →
        ∀ i, 0 < sr r i) := by
  classical
  intro r
  have dich : (∀ i, 0 < sr r i) ∨ ∀ i, sr r i = 0 := by
    by_cases ha : ∀ i, 0 < sr r i
    · exact Or.inl ha
    push_neg at ha
    obtain ⟨j,hj⟩ := ha
    right
    intro i
    by_contra hne
    obtain ⟨u,hn,hf,hw⟩ := mixed_supply_improvement GP hGP sr hsr.1 hsr.2.1 r j i
      (le_antisymm hj (hsr.1 r j)) (lt_of_le_of_ne (hsr.1 r i) (Ne.symm hne))
    exact hw.not_ge (hsr.2.2 u hn hf)
  refine ⟨dich, ?_, ?_⟩
  · intro hdom ⟨j,hj⟩
    rcases dich with ha | he
    · exfalso
      have hlt : ∑ i, vGroup GP r i * sr r i < ∑ i, maxOther (fun k => etaGroup GP k i) r * sr r i :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hdom i) (hsr.1 r i))
          ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_right hj (ha j)⟩
      exact hlt.not_ge ((uniform_redistribution_bound GP hGP sr hsr r).trans
        (group_value_upper GP hGP r _ (hsr.1 r)))
    · exact he
  · rintro ⟨B,hB,hgain⟩
    rcases dich with ha | he
    · exact ha
    exfalso
    let v (i : Fin N) := maxOther (fun l => vGroup GP l i) r
    have rival (l : Fin R) (hl : l ≠ r) (i : Fin N) : vGroup GP l i ≤ v i := by
      exact le_ciSup (Finite.bddAbove_range (fun k : {k : Fin R // k ≠ r} => vGroup GP k.1 i)) (⟨l,hl⟩ : {k : Fin R // k ≠ r})
    have vpos (i : Fin N) : 0 ≤ v i := by
      haveI : Nontrivial (Fin R) := Fin.nontrivial_iff_two_le.mpr hGP.2.1
      obtain ⟨l,hl⟩ := exists_ne r
      have ht : basisVec i ∈ simplex N := by
        constructor
        · intro j; simp [basisVec,mk]; split <;> norm_num
        · simp [basisVec,mk]
      obtain ⟨_,hn,⟨C,hC⟩⟩ := hGP.2.2.2.2.2.2.1 l
      apply le_trans _ (rival l hl i)
      apply (mul_nonneg (hn _ ht) (ht.1 i)).trans
      unfold vGroup
      refine le_csSup ?_ ⟨_,ht,rfl⟩
      refine ⟨C,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      have h1 : t i ≤ 1 := ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
      exact (mul_le_of_le_one_right (hn _ ht) h1).trans (hC _ ht)
    have ub : ∑ l, groupValue GP l (sr l) ≤ ∑ i, GP.s i * v i := by
      calc
        _ ≤ ∑ l, ∑ i, sr l i * v i := by
          apply Finset.sum_le_sum
          intro l _
          apply (group_value_upper GP hGP l _ (hsr.1 l)).trans
          apply Finset.sum_le_sum
          intro i _
          by_cases hh : l = r
          · subst l; simp [he]
          · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (rival l hh i) (hsr.1 l i)
        _ = ∑ i, (∑ l, sr l i) * v i := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hsr.2.1 i) (vpos i)
    have bench := (uniform_assignment_benchmark GP hGP sr hsr r B).trans ub
    rw [← Finset.sum_add_sum_compl B] at bench
    simp only [mul_sub,Finset.sum_sub_distrib] at hgain
    dsimp only [v] at bench
    linarith
