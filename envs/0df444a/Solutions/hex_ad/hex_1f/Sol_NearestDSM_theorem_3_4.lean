-- Prove2me | solution 1 for NearestDSM.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-15T21:36:00.488665+00:00
-- url     : https://prove2.me/submissions/0cef4d87-21e3-4455-8b97-0539c7d376ea

import Mathlib
import Definitions.hex_90.hex_34.Def_NearestDSM_IsConnectedMat
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass

namespace NearestDSMThm34

open Matrix NearestDSM

private def rowVal {n : ℕ} (d : Dual n) (a : Fin (n + 1)) : ℝ :=
  Fin.lastCases (0 : ℝ) (fun r => d (Sum.inr r)) a

private lemma Amat_transpose_mulVec_apply {n : ℕ} (y : Dual n) (a b : Fin (n + 1)) :
    ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) = y (Sum.inl b) + rowVal y a := by
  simp only [mulVec, dotProduct, transpose_apply, Amat, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  have hc : ∑ j : Fin (n + 1), (if b = j then (1 : ℝ) else 0) * y (Sum.inl j) = y (Sum.inl b) := by
    simp
  rw [hc]
  congr 1
  unfold rowVal
  refine Fin.lastCases ?_ ?_ a
  · simp [fun r : Fin n => (Fin.castSucc_ne_last r).symm]
  · intro r; simp [Fin.castSucc_inj]

private lemma pot_eq_of_reachable {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (yt y : Dual n) (hy : y ∈ equivClass Xh yt) :
    let d := yt - y
    let pot : Fin (n + 1) ⊕ Fin (n + 1) → ℝ :=
      Sum.elim (fun a => rowVal d a) (fun b => -d (Sum.inl b))
    ∀ u v, (bipGraph (Xmat Xh yt)).Reachable u v → pot u = pot v := by
  intro d pot u v hreach
  have hedge : ∀ u v, (bipGraph (Xmat Xh yt)).Adj u v → pot u = pot v := by
    intro u v hadj
    have hrel : (∃ a b, u = Sum.inl a ∧ v = Sum.inr b ∧ Xmat Xh yt a b ≠ 0) ∨
        (∃ a b, v = Sum.inl a ∧ u = Sum.inr b ∧ Xmat Xh yt a b ≠ 0) := by
      rw [bipGraph, SimpleGraph.fromRel_adj] at hadj
      exact hadj.2
    have hkey : ∀ a b, Xmat Xh yt a b ≠ 0 → rowVal d a = -d (Sum.inl b) := by
      intro a b hne
      have hpos : 0 < Xmat Xh yt a b := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
      have hX : Xmat Xh y a b = Xmat Xh yt a b := congrFun (congrFun hy a) b
      have hYt : 0 < Ymat Xh yt a b := by unfold Xmat at hpos; simpa using hpos
      have hY : 0 < Ymat Xh y a b := by
        rw [← hX] at hpos; unfold Xmat at hpos; simpa using hpos
      have hYeq : Ymat Xh y a b = Ymat Xh yt a b := by
        unfold Xmat at hX; rw [max_eq_left hY.le, max_eq_left hYt.le] at hX; exact hX
      unfold Ymat at hYeq
      have hdiff : ((Amat n)ᵀ *ᵥ WithLp.ofLp d) (a, b) = 0 := by
        have hlin : (Amat n)ᵀ *ᵥ WithLp.ofLp (yt - y) =
            (Amat n)ᵀ *ᵥ WithLp.ofLp yt - (Amat n)ᵀ *ᵥ WithLp.ofLp y := by
          simpa using mulVec_sub (Amat n)ᵀ (WithLp.ofLp yt) (WithLp.ofLp y)
        dsimp only [d]; rw [hlin]; simp; linarith
      rw [Amat_transpose_mulVec_apply] at hdiff
      linarith
    rcases hrel with ⟨a, b, rfl, rfl, hne⟩ | ⟨a, b, rfl, rfl, hne⟩
    · exact hkey a b hne
    · exact (hkey a b hne).symm
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hedge _ _ hadj).trans ih

theorem theorem_3_4_impl {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (yt : Dual n)
    (hconn : IsConnectedMat (Xmat Xh yt)) : equivClass Xh yt = {yt} := by
  ext y
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hy
    have hpot := pot_eq_of_reachable Xh yt y hy
    have h0 : rowVal (yt - y) (Fin.last n) = 0 := by simp [rowVal]
    have hcol : ∀ b : Fin (n + 1), (yt - y) (Sum.inl b) = 0 := fun b => by
      have hr := hpot (Sum.inr b) (Sum.inl (Fin.last n)) (hconn.preconnected _ _)
      dsimp only [Sum.elim] at hr
      linarith
    have hrow : ∀ r : Fin n, (yt - y) (Sum.inr r) = 0 := fun r => by
      have hr := hpot (Sum.inl (Fin.castSucc r)) (Sum.inl (Fin.last n)) (hconn.preconnected _ _)
      dsimp only [Sum.elim] at hr
      rw [h0] at hr
      simpa [rowVal] using hr
    have hd0 : yt - y = 0 := by
      ext i
      rcases i with b | r
      · exact hcol b
      · exact hrow r
    exact (sub_eq_zero.mp hd0).symm
  · intro rfl; rfl

end NearestDSMThm34

open NearestDSM

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (yt : Dual n)
    (hconn : IsConnectedMat (Xmat Xh yt)) : equivClass Xh yt = {yt} :=
  NearestDSMThm34.theorem_3_4_impl Xh yt hconn
