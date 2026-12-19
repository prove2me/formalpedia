-- Prove2me | solution 1 for AutobidInapprox.signal_opt_le_revenue_capped_surplus_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:41:03.688256+00:00
-- url     : https://prove2.me/submissions/388ea1ee-9cab-46cf-9d49-bfa79cfcabfd

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M γ : ℝ) (hM : 1 ≤ M) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    ∃ (I : Instance (Fin 1) (Fin 1)) (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      I.M = M ∧ I.Valid ∧ I.GammaSignals γ ∧ I.IsEquilibrium m x ∧ (∀ j, ∑ i, x i j = 1) ∧
      I.welfare x = 1 ∧ I.revenue m x = γ ∧ I.optAllocWelfare = 1 ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 1 - γ ∧
      I.optAllocWelfare =
        (2 - γ) * I.revenue m x + (1 - γ) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  let I : Instance (Fin 1) (Fin 1) :=
    { val := fun _ _ => 1, M := M, reserve := fun _ => 0, signal := fun _ _ => γ }
  let m : Fin 1 → ℝ := fun _ => M
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  have hho : ∀ i j, I.highestOther m i j = 0 := by
    intro i j
    unfold Instance.highestOther
    refine le_antisymm ((Finset.fold_max_le _).2 ⟨le_rfl, fun i' hi' => ?_⟩)
      ((Finset.le_fold_max 0).2 (Or.inl le_rfl))
    exfalso
    exact @Finset.ne_of_mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _ hi'
      (Subsingleton.elim _ _)
  have heff : ∀ i j, I.effReserve i j = γ := fun i j => by
    simp [Instance.effReserve, I, hγ0]
  have hprice : ∀ i j, I.price m i j = γ := fun i j => by
    unfold Instance.price; rw [heff, hho]; exact max_eq_left hγ0
  have hW : I.welfare x = 1 := by simp [Instance.welfare, x, I]
  have hR : I.revenue m x = γ := by simp [Instance.revenue, hprice, x]
  have hO : I.optAllocWelfare = 1 := by
    have hall : ∀ y : Fin 1 → Fin 1 → ℝ, IsAllocation y → I.welfare y = 1 := by
      intro y hy
      have := hy.2 0
      simp [Instance.welfare, I] at this ⊢
      exact this
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, ⟨x, ⟨fun i j => by simp [x], fun j => by simp [x]⟩, rfl⟩⟩
      · rintro w ⟨y, hy, rfl⟩; exact (hall y hy).le
    · apply le_csSup
      · exact ⟨1, by rintro w ⟨y, hy, rfl⟩; exact (hall y hy).le⟩
      · exact ⟨x, ⟨fun i j => by simp [x], fun j => by simp [x]⟩, hW.symm⟩
  have hcs : ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) = 1 - γ := by
    simp [hprice, x, m, I]
  refine ⟨I, m, x, rfl, ⟨fun _ _ => zero_le_one, hM, fun _ => le_rfl, fun _ _ => hγ0⟩,
    fun i j => ⟨by simp [I], by simp [I, hγ1]⟩, ⟨fun i => ⟨hM, le_rfl⟩,
    fun i j => ⟨by simp [x], by simp [x]⟩, fun i j _ => ⟨fun i' => ?_, ?_⟩,
    fun j => ⟨by simp [x], fun h => by simp [x] at h⟩, fun i => ?_, fun i hi => absurd rfl hi⟩,
    fun j => by simp [x], hW, hR, hO, hcs, by rw [hO, hR, hcs]; ring⟩
  · rw [Subsingleton.elim i' i]
  · rw [heff]; simp [Instance.bid, m, I]; linarith
  · simp [hprice, x, I, hγ1]
