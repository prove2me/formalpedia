-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.rc_greedy_fiber_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:45:48.564611+00:00
-- url     : https://prove2.me/submissions/f531380f-3371-4253-b8b8-2d1d60888e3b

import Definitions.hex_08.hex_b0.Def_MLAMaxDelay_RandomizedTimer_Potential

open MLAMaxDelay.RandomizedTimer

namespace RC_MSF

lemma tw_meas (b : ℕ → ℝ → Bool) (hb : ∀ q, MeasurableSet {θ | b q θ = true}) :
    ∀ l : List ℕ, Measurable (fun θ => (l.takeWhile (fun q => b q θ)).length) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    have : (fun θ => ((a :: l).takeWhile (fun q => b q θ)).length) =
        fun θ => if b a θ = true then (l.takeWhile (fun q => b q θ)).length + 1 else 0 := by
      funext θ
      by_cases h : b a θ = true
      · rw [List.takeWhile_cons_of_pos (p := fun q => b q θ) h]; simp [h]
      · rw [List.takeWhile_cons_of_neg (p := fun q => b q θ) h]; simp [h]
    rw [this]
    exact Measurable.ite (hb a) (ih.add_const 1) measurable_const

variable {V : Type} [Fintype V] [DecidableEq V]

lemma conn_meas (T : WeightedTree V) (I : Input V) (i j : ℕ) :
    MeasurableSet {θ : ℝ | Connected T I θ i j} := by
  have : {θ : ℝ | Connected T I θ i j} =
      ⋂ r ∈ Finset.Ioo i j, {θ : ℝ | epochTime I r - epochTime I i ≤ intervalH T I θ i r} := by
    ext θ; simp [Connected]
  rw [this]
  refine Finset.measurableSet_biInter _ (fun r _ => ?_)
  apply measurableSet_le measurable_const
  unfold intervalH
  fun_prop

noncomputable def blen (T : WeightedTree V) (I : Input V) (θ : ℝ) (i j : ℕ) : ℕ := by
  classical
  exact ((List.range (j-i)).takeWhile (fun q => decide (Connected T I θ i (i+q+1)))).length

lemma greedyFrom_succ (T : WeightedTree V) (I : Input V) (θ : ℝ) (j fuel i : ℕ) :
    greedyFrom T I θ j (fuel+1) i =
      if i < j then (i, i + blen T I θ i j) :: greedyFrom T I θ j fuel (i + blen T I θ i j)
      else [] := by
  classical
  simp only [greedyFrom, blen]

lemma blen_meas (T : WeightedTree V) (I : Input V) (i j : ℕ) :
    Measurable (fun θ => blen T I θ i j) := by
  classical
  unfold blen
  refine tw_meas (fun q θ => decide (Connected T I θ i (i+q+1))) (fun q => ?_) _
  simpa using conn_meas T I i (i+q+1)

lemma fiber_meas (T : WeightedTree V) (I : Input V) (j : ℕ) :
    ∀ fuel i (P : List EpochBlock), MeasurableSet {θ : ℝ | greedyFrom T I θ j fuel i = P} := by
  intro fuel
  induction fuel with
  | zero => intro i P; simp only [greedyFrom]; exact MeasurableSet.const _
  | succ fuel ih =>
    intro i P
    simp only [greedyFrom_succ]
    by_cases hij : i < j
    · simp only [hij, if_true]
      have : {θ : ℝ | (i, i + blen T I θ i j) :: greedyFrom T I θ j fuel (i + blen T I θ i j) = P}
          = ⋃ L : ℕ, ({θ | blen T I θ i j = L} ∩
              {θ | (i, i + L) :: greedyFrom T I θ j fuel (i + L) = P}) := by
        ext θ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro h; exact ⟨_, rfl, h⟩
        · rintro ⟨L, hL, h⟩; rw [hL]; exact h
      rw [this]
      refine MeasurableSet.iUnion (fun L => ?_)
      refine ((blen_meas T I i j) (measurableSet_singleton L)).inter ?_
      rcases P with _ | ⟨b, rest⟩
      · simp
      · have : {θ : ℝ | (i, i + L) :: greedyFrom T I θ j fuel (i + L) = b :: rest} =
            {_θ : ℝ | (i, i + L) = b} ∩ {θ | greedyFrom T I θ j fuel (i + L) = rest} := by
          ext θ; simp
        rw [this]
        exact (MeasurableSet.const _).inter (ih _ _)
    · simp only [hij, if_false]; exact MeasurableSet.const _

end RC_MSF

open RC_MSF in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (P : List EpochBlock) :
    MeasurableSet {θ : ℝ | greedyPartition T I θ = P} :=
  fiber_meas T I _ _ _ P
