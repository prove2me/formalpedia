-- Prove2me | solution 1 for MetricTSPSublinear.tsp_union_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:35:13.091436+00:00
-- url     : https://prove2.me/submissions/616048fc-c257-44a4-9597-b775eae39bcf

import Theorems.hex_fa.hex_64.Thm_MetricTSPSublinear_tsp_le_closed_walk

namespace TspUnionAux

theorem rot_val : ∀ (N : ℕ) (i : Fin N), (finRotate N i : ℕ) = if (i : ℕ) + 1 = N then 0 else (i : ℕ) + 1
  | 0, i => i.elim0
  | K + 1, i => by
    rw [coe_finRotate]
    by_cases h : i = Fin.last K
    · subst h; simp
    · have : (i : ℕ) + 1 ≠ K + 1 := by
        intro h'; apply h; ext; simp; omega
      have hK : (i : ℕ) ≠ K := by omega
      simp [h, this, hK]

theorem rotated_cost {n M : ℕ} (d : Fin n → Fin n → ℝ) (ι : Fin (M + 1) → Fin n)
    (σ : Equiv.Perm (Fin (M + 1))) (c : Fin (M + 1)) :
    MetricTSP.tourCost (fun i j => d (ι i) (ι j)) σ =
      ∑ t : Fin M, d (ι (σ (t.castSucc + c))) (ι (σ (t.succ + c))) +
        d (ι (σ (Fin.last M + c))) (ι (σ (0 + c))) := by
  unfold MetricTSP.tourCost
  rw [← Equiv.sum_comp (Equiv.addRight c)]
  simp only [Equiv.coe_addRight, finRotate_apply]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [show t.castSucc + c + 1 = t.succ + c by rw [← Fin.coeSucc_eq_succ, add_right_comm]]
  · rw [show Fin.last M + c + 1 = 0 + c by rw [add_right_comm, Fin.last_add_one]]

end TspUnionAux

open MetricTSPSublinear TspUnionAux in
theorem solution {n m₁ m₂ : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι₁ : Fin m₁ → Fin n) (ι₂ : Fin m₂ → Fin n) (hcov : ∀ u, (∃ j, ι₁ j = u) ∨ (∃ j, ι₂ j = u))
    (a : Fin m₁) (b : Fin m₂) :
    MetricTSP.tspOpt d ≤ MetricTSP.tspOpt (fun i j => d (ι₁ i) (ι₁ j)) +
      MetricTSP.tspOpt (fun i j => d (ι₂ i) (ι₂ j)) + 2 * d (ι₁ a) (ι₂ b) := by
  classical
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (ι₁ a).isLt)
  obtain ⟨M₁, rfl⟩ : ∃ M, m₁ = M + 1 := ⟨m₁ - 1, by have := a.isLt; omega⟩
  obtain ⟨M₂, rfl⟩ : ∃ M, m₂ = M + 1 := ⟨m₂ - 1, by have := b.isLt; omega⟩
  have key : ∀ σ₁ : Equiv.Perm (Fin (M₁ + 1)), ∀ σ₂ : Equiv.Perm (Fin (M₂ + 1)),
      MetricTSP.tspOpt d ≤ MetricTSP.tourCost (fun i j => d (ι₁ i) (ι₁ j)) σ₁ +
        MetricTSP.tourCost (fun i j => d (ι₂ i) (ι₂ j)) σ₂ + 2 * d (ι₁ a) (ι₂ b) := by
    intro σ₁ σ₂
    set c₁ : Fin (M₁ + 1) := σ₁.symm a + 1 with hc₁
    set c₂ : Fin (M₂ + 1) := σ₂.symm b with hc₂
    set x : Fin (M₁ + 1) → Fin n := fun t => ι₁ (σ₁ (t + c₁)) with hx
    set y : Fin (M₂ + 1) → Fin n := fun t => ι₂ (σ₂ (t + c₂)) with hy
    have hxl : x (Fin.last M₁) = ι₁ a := by
      simp only [hx, hc₁]
      rw [← add_assoc, add_comm (Fin.last M₁) (σ₁.symm a), add_assoc, Fin.last_add_one, add_zero,
        Equiv.apply_symm_apply]
    have hy0 : y 0 = ι₂ b := by simp [hy, hc₂]
    set g : Fin (M₁ + 1 + (M₂ + 1)) → Fin n := Fin.append x y with hg
    have hsurj : Function.Surjective g := by
      intro u
      rcases hcov u with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨Fin.castAdd _ (σ₁.symm j - c₁), by simp [hg, hx]⟩
      · exact ⟨Fin.natAdd _ (σ₂.symm j - c₂), by simp [hg, hy]⟩
    have hwalk := tsp_le_closed_walk hn d hd g hsurj
    have e1 : ∀ k : Fin M₁, finRotate _ (Fin.castAdd (M₂ + 1) k.castSucc) = Fin.castAdd (M₂ + 1) k.succ := by
      intro k; ext; rw [rot_val]; split_ifs with h <;> simp at h ⊢ <;> omega
    have e2 : finRotate _ (Fin.castAdd (M₂ + 1) (Fin.last M₁)) = Fin.natAdd (M₁ + 1) (0 : Fin (M₂ + 1)) := by
      ext; rw [rot_val]; split_ifs with h <;> simp at h ⊢ <;> omega
    have e3 : ∀ k : Fin M₂, finRotate _ (Fin.natAdd (M₁ + 1) k.castSucc) = Fin.natAdd (M₁ + 1) k.succ := by
      intro k; ext; rw [rot_val]; split_ifs with h <;> simp at h ⊢ <;> omega
    have e4 : finRotate _ (Fin.natAdd (M₁ + 1) (Fin.last M₂)) = Fin.castAdd (M₂ + 1) (0 : Fin (M₁ + 1)) := by
      ext; rw [rot_val]; split_ifs with h <;> simp at h ⊢ <;> omega
    have hS : ∑ i, d (g i) (g (finRotate _ i)) =
        (∑ k : Fin M₁, d (x k.castSucc) (x k.succ) + d (x (Fin.last M₁)) (y 0)) +
        (∑ k : Fin M₂, d (y k.castSucc) (y k.succ) + d (y (Fin.last M₂)) (x 0)) := by
      rw [Fin.sum_univ_add, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [e1, e2, e3, e4, hg, Fin.append_left, Fin.append_right]
    have h1 : MetricTSP.tourCost (fun i j => d (ι₁ i) (ι₁ j)) σ₁ =
        ∑ k : Fin M₁, d (x k.castSucc) (x k.succ) + d (x (Fin.last M₁)) (x 0) :=
      rotated_cost d ι₁ σ₁ c₁
    have h2 : MetricTSP.tourCost (fun i j => d (ι₂ i) (ι₂ j)) σ₂ =
        ∑ k : Fin M₂, d (y k.castSucc) (y k.succ) + d (y (Fin.last M₂)) (y 0) :=
      rotated_cost d ι₂ σ₂ c₂
    rw [hS] at hwalk
    rw [h1, h2, ← hxl, ← hy0]
    have ht1 := hd.2.2 (y (Fin.last M₂)) (y 0) (x 0)
    have ht2 := hd.2.2 (y 0) (x (Fin.last M₁)) (x 0)
    have hs := hd.2.1 (y 0) (x (Fin.last M₁))
    linarith
  -- take infima
  have step : ∀ σ₂ : Equiv.Perm (Fin (M₂ + 1)),
      MetricTSP.tspOpt d - MetricTSP.tourCost (fun i j => d (ι₂ i) (ι₂ j)) σ₂ - 2 * d (ι₁ a) (ι₂ b) ≤
        MetricTSP.tspOpt (fun i j => d (ι₁ i) (ι₁ j)) := by
    intro σ₂
    unfold MetricTSP.tspOpt
    refine le_csInf ⟨_, Equiv.refl _, rfl⟩ ?_
    rintro t ⟨σ₁, rfl⟩
    have := key σ₁ σ₂
    unfold MetricTSP.tspOpt at this
    linarith
  have : MetricTSP.tspOpt d - MetricTSP.tspOpt (fun i j => d (ι₁ i) (ι₁ j)) - 2 * d (ι₁ a) (ι₂ b) ≤
      MetricTSP.tspOpt (fun i j => d (ι₂ i) (ι₂ j)) := by
    conv_rhs => unfold MetricTSP.tspOpt
    refine le_csInf ⟨_, Equiv.refl _, rfl⟩ ?_
    rintro t ⟨σ₂, rfl⟩
    have := step σ₂
    linarith
  linarith
