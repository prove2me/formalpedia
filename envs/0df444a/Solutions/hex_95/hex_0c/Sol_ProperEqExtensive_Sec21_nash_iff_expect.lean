-- Prove2me | solution 1 for ProperEqExtensive.Sec21.nash_iff_expect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:08:41.024289+00:00
-- url     : https://prove2.me/submissions/8613b305-e492-4d46-b6cb-bf098a3656e0

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_d9.hex_2d.Thm_ProperEqExtensive_Sec21_expUtil_eq_U

namespace ProperEqExtensive.Sec21

open ProperEqExtensive NFGame Classical

theorem nash_iff_expect' (Γ : EFG) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ) (hπ : IsMixedProfile π) :
    Γ.toVGame.toNF.IsNash π ↔
      ∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
        Γ.U i (Function.update (fun j => Γ.toVGame.expect π j) i (a : Fin (Γ.T i).m → ℝ)) ≤
          Γ.U i (fun j => Γ.toVGame.expect π j) := by
  have hdev : ∀ i (a : ↥((Γ.T i).pure)), Γ.toVGame.toNF.devUtil i a π =
      Γ.U i (Function.update (fun j => Γ.toVGame.expect π j) i (a : Fin (Γ.T i).m → ℝ)) := by
    intro i a
    unfold NFGame.devUtil
    rw [expUtil_eq_U]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      unfold VGame.expect
      simp only [Function.update_self, pureMixed]
      refine (Fintype.sum_eq_single a (fun b hb => ?_)).trans ?_
      · rw [ite_smul, if_neg (by exact hb), zero_smul]
      · rw [ite_smul, if_pos (by rfl), one_smul]
    · simp only [Function.update_of_ne hj]
      unfold VGame.expect
      simp [hj]
  constructor
  · rintro ⟨-, h⟩ i a
    have := h i a
    unfold NFGame.IsBestResponse at this
    rw [hdev, expUtil_eq_U] at this
    exact this
  · intro h
    refine ⟨hπ, fun i a => ?_⟩
    have := h i a
    rw [← hdev i a, ← expUtil_eq_U] at this
    exact this

end ProperEqExtensive.Sec21

open ProperEqExtensive NFGame Classical in
theorem solution (Γ : EFG) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ) (hπ : IsMixedProfile π) :
    Γ.toVGame.toNF.IsNash π ↔
      ∀ (i : Fin Γ.n) (a : ↥((Γ.T i).pure)),
        Γ.U i (Function.update (fun j => Γ.toVGame.expect π j) i (a : Fin (Γ.T i).m → ℝ)) ≤
          Γ.U i (fun j => Γ.toVGame.expect π j) :=
  ProperEqExtensive.Sec21.nash_iff_expect' Γ π hπ
