-- Prove2me | solution 1 for HybridXorLift.eq_4_9
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:54:47.075027+00:00
-- url     : https://prove2.me/submissions/c1980fdf-dfb6-4b92-8b7d-f2d6c375f224

import Mathlib
import Definitions.hex_b0.hex_0b.Def_HybridXorLift_revealed
import Definitions.hex_bb.hex_9f.Def_HybridXorLift_ParallelHybridAlg_cost
import Definitions.hex_d4.hex_8e.Def_HybridXorLift_ParallelHybridAlg_histories
import Definitions.hex_ab.hex_fe.Def_HybridXorLift_ParallelHybridAlg_SlotsAtMost

namespace HybridXorLift
namespace E49

variable {n r : ℕ} {α : Type}

lemma start_norm {k w : ℕ} (S : ParallelSub (Fin n × Fin r) k w) :
    ∑ a : Fin k → (Fin n × Fin r) × Bool, ∑ v : Fin w, ‖S.start (a, v)‖ ^ 2 = 1 := by
  have h := S.start_unit
  have h2 : ‖S.start‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h2
  exact h2

lemma sum_queryWeight {k w : ℕ} (S : ParallelSub (Fin n × Fin r) k w) :
    ∑ i : Fin n, S.queryWeight i ≤ k := by
  unfold ParallelSub.queryWeight
  rw [Finset.sum_comm]
  have key : ∀ a : Fin k → (Fin n × Fin r) × Bool,
      ∑ i : Fin n, (∑ v : Fin w, ‖S.start (a, v)‖ ^ 2) *
        ((Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 = i).card : ℝ) ≤
      (∑ v : Fin w, ‖S.start (a, v)‖ ^ 2) * k := by
    intro a
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun v _ => sq_nonneg _)
    have hc : ∑ i : Fin n, (Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 = i).card =
        (Finset.univ.filter fun l => (a l).2 = true).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun l => (a l).1.1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 1; ext l; simp
    have hle : (Finset.univ.filter fun l => (a l).2 = true).card ≤ k := by
      calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := by simp
    calc ∑ i : Fin n, ((Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 = i).card : ℝ)
        = ((∑ i : Fin n, (Finset.univ.filter fun l => (a l).2 = true ∧ (a l).1.1 = i).card : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ k := by rw [hc]; exact_mod_cast hle
  calc _ ≤ ∑ a : Fin k → (Fin n × Fin r) × Bool, (∑ v : Fin w, ‖S.start (a, v)‖ ^ 2) * k :=
        Finset.sum_le_sum fun a _ => key a
    _ = k := by rw [← Finset.sum_mul, start_norm, one_mul]

/-- total query weight along a list -/
noncomputable def F (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r))) : ℝ :=
  ∑ t ∈ Finset.range h.length, ∑ i : Fin n, queryWeightAt A (h.take t) i

lemma qW_nil_round {k w : ℕ} (S : ParallelSub (Fin n × Fin r) k w)
    (next : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ParallelHybridAlg (Fin n × Fin r) α)
    (i : Fin n) : queryWeightAt (.round k w S next) [] i = S.queryWeight i := by
  unfold queryWeightAt; rfl

lemma qW_nil_halt (a : α) (i : Fin n) :
    queryWeightAt (.halt a : ParallelHybridAlg (Fin n × Fin r) α) [] i = 0 := by
  unfold queryWeightAt; rfl

lemma qW_cons_halt (a : α) (u : Step (Fin n × Fin r)) (l : List (Step (Fin n × Fin r)))
    (i : Fin n) : queryWeightAt (.halt a : ParallelHybridAlg (Fin n × Fin r) α) (u :: l) i = 0 := by
  unfold queryWeightAt; rfl

lemma qW_cons_round {k w : ℕ} (S : ParallelSub (Fin n × Fin r) k w)
    (next : (Fin k → (Fin n × Fin r) × Bool) × Fin w → ParallelHybridAlg (Fin n × Fin r) α)
    (u : Step (Fin n × Fin r)) (l : List (Step (Fin n × Fin r))) (i : Fin n) :
    queryWeightAt (.round k w S next) (u :: l) i =
      match decodeStep k w u with
      | some y => queryWeightAt (next y) l i
      | none => 0 := by
  unfold queryWeightAt
  simp only [ParallelHybridAlg.nodeAt]
  cases decodeStep k w u with
  | none => rfl
  | some y => rfl

lemma F_cons (A : ParallelHybridAlg (Fin n × Fin r) α) (u : Step (Fin n × Fin r))
    (l : List (Step (Fin n × Fin r))) :
    F A (u :: l) = ∑ i : Fin n, queryWeightAt A [] i +
      ∑ t ∈ Finset.range l.length, ∑ i : Fin n, queryWeightAt A (u :: l.take t) i := by
  unfold F
  rw [List.length_cons, Finset.sum_range_succ', add_comm]
  rfl

lemma F_le (A : ParallelHybridAlg (Fin n × Fin r) α) :
    ∀ h : List (Step (Fin n × Fin r)), F A h ≤ A.cost := by
  induction A with
  | halt a =>
    intro h
    cases h with
    | nil => simp [F]
    | cons u l =>
      rw [F_cons]
      simp [qW_nil_halt, qW_cons_halt, ParallelHybridAlg.cost]
  | round k w S next ih =>
    intro h
    cases h with
    | nil => unfold F; simp
    | cons u l =>
      rw [F_cons]
      simp only [qW_nil_round, qW_cons_round]
      have h0 := sum_queryWeight S
      have hrest : ∑ t ∈ Finset.range l.length, ∑ i : Fin n,
          (match decodeStep k w u with
            | some y => queryWeightAt (next y) (l.take t) i
            | none => 0) ≤
          ((Finset.univ.sup fun y => (next y).cost : ℕ) : ℝ) := by
        cases hd : decodeStep k w u with
        | none => simp
        | some y =>
          simp only
          calc _ = F (next y) l := rfl
            _ ≤ (next y).cost := ih y l
            _ ≤ _ := by exact_mod_cast Finset.le_sup (f := fun y => (next y).cost) (Finset.mem_univ y)
      simp only [ParallelHybridAlg.cost]
      push_cast
      linarith

end E49

theorem eq_4_9' {n r : ℕ} {α : Type} (hr : 1 ≤ r)
    (A : ParallelHybridAlg (Fin n × Fin r) α) (h : List (Step (Fin n × Fin r))) :
    (revealed A h).card ≤ 100 * A.cost / r := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hsum : ∑ i : Fin n, cumWeight A h i ≤ A.cost := by
    unfold cumWeight
    rw [Finset.sum_comm]
    exact E49.F_le A h
  have hnn : ∀ i, 0 ≤ cumWeight A h i := by
    intro i
    unfold cumWeight
    apply Finset.sum_nonneg
    intro t _
    unfold queryWeightAt
    split
    · unfold ParallelSub.queryWeight
      exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (Finset.sum_nonneg fun v _ => sq_nonneg _) (Nat.cast_nonneg _)
    · exact le_refl 0
  have hrev : ((revealed A h).card : ℝ) * ((r : ℝ) / 100) ≤ ∑ i : Fin n, cumWeight A h i := by
    calc ((revealed A h).card : ℝ) * ((r : ℝ) / 100) = ∑ i ∈ revealed A h, (r : ℝ) / 100 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ revealed A h, cumWeight A h i := by
          apply Finset.sum_le_sum
          intro i hi
          unfold revealed at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi
      _ ≤ ∑ i : Fin n, cumWeight A h i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnn i)
  have : ((revealed A h).card : ℝ) * r ≤ 100 * A.cost := by nlinarith
  exact_mod_cast this

end HybridXorLift

open HybridXorLift in
theorem solution {n r : ℕ} {α : Type} (hn : 1 ≤ n) (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q)
    (A : ParallelHybridAlg (Fin n × Fin r) α) (hA : A.SlotsAtMost q)
    (h : List (Step (Fin n × Fin r))) (hh : h ∈ A.histories) :
    (revealed A h).card ≤ 100 * A.cost / r := by
  have _ := hn; have _ := hq; have _ := hA; have _ := hh
  exact eq_4_9' hr A h
