-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.probMixed_ignore_spectator
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-04T10:07:33.382787+00:00
-- url     : https://prove2.me/submissions/0c902a26-63d9-4774-9f7f-4417dbbfb60c

import Mathlib
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed

set_option autoImplicit false
open Matrix QuantumLTF.Membership.Supplement
open Classical in
theorem solution
    {α β : Type} [Fintype α] [Fintype β]
    (V : Matrix α α ℂ) (ρ : Matrix (β×α) (β×α) ℂ) (E : α → Prop) :
    let B : Matrix (β×α) (β×α) ℂ := fun i j =>
      if i.1 = j.1 then V i.2 j.2 else 0
    let σ : Matrix α α ℂ := fun i j => ∑ b : β, ρ (b,i) (b,j)
    probMixed B ρ (fun z : β×α => E z.2) = probMixed V σ E := by
  classical
  intro B σ
  have row (b : β) (a : α) (g : β×α → ℂ) :
      ∑ i : β×α, B (b,a) i * g i = ∑ x : α, V a x * g (b,x) := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single b]
    · simp [B]
    · intro b' _ h
      simp [B,Ne.symm h]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have column (b : β) (a : α) (g : β×α → ℂ) :
      ∑ j : β×α, g j * B.conjTranspose j (b,a) = ∑ y : α, g (b,y) * star (V a y) := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single b]
    · apply Finset.sum_congr rfl
      intro y _
      change g (b,y) * star (B (b,a) (b,y)) = _
      simp [B]
    · intro b' _ h
      apply Finset.sum_eq_zero
      intro y _
      change g (b',y) * star (B (b,a) (b',y)) = 0
      simp [B,Ne.symm h]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have entry (b : β) (a : α) :
      (B * ρ * B.conjTranspose) (b,a) (b,a) =
        ∑ y : α, (∑ x : α, V a x * ρ (b,x) (b,y)) * star (V a y) := by
    rw [Matrix.mul_apply, column]
    apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.mul_apply,row]
  have sum_entry (a : α) :
      (V * σ * V.conjTranspose) a a =
        ∑ b : β, (B * ρ * B.conjTranspose) (b,a) (b,a) := by
    simp_rw [entry]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
    change (∑ y : α, (∑ x : α, V a x * (∑ b : β, ρ (b,x) (b,y))) * star (V a y)) = _
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    calc
      _ = ∑ y : α, ∑ b : β, ∑ x : α, (V a x * ρ (b,x) (b,y)) * star (V a y) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  unfold probMixed
  rw [Finset.sum_filter,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : E a
  · simp only [h,if_true,sum_entry,← Complex.coe_reAddGroupHom,map_sum]
  · simp [h]
