-- Prove2me | solution 1 for OverlapRouting.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:54:31.237652+00:00
-- url     : https://prove2.me/submissions/ebb85cdf-7632-4db9-ac88-2e0dfa199230

import Mathlib
import Definitions.hex_74.hex_13.Def_OverlapRouting_vrpOpt
import Definitions.hex_02.hex_29.Def_OverlapRouting_DemandLaw
import Definitions.hex_90.hex_83.Def_OverlapRouting_costAO
import Definitions.hex_0b.hex_97.Def_OverlapRouting_ZAO

namespace OverlapRouting.L6

open OverlapRouting

lemma expect_cast (D : DemandLaw) {n n' : ℕ} (h : n = n') (G : (ℕ → ℕ) → ℝ) :
    D.expect n (fun d => G (extendDemand d)) = D.expect n' (fun d => G (extendDemand d)) := by
  subst h; rfl

lemma expect_split (D : DemandLaw) (a b : ℕ) (F : (Fin (a + b) → Fin (D.u + 1)) → ℝ) :
    D.expect (a + b) F =
      D.expect a (fun x => D.expect b (fun y => F (Fin.append x y))) := by
  unfold DemandLaw.expect
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.appendEquiv_apply, DemandLaw.prob, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right]
  rw [mul_assoc]; rfl

lemma expect_const (D : DemandLaw) (b : ℕ) (c : ℝ) : D.expect b (fun _ => c) = c := by
  unfold DemandLaw.expect DemandLaw.prob
  rw [← Finset.sum_mul, ← Fintype.prod_sum]
  simp [D.sum_eq_one]

lemma ext_append_left {u a b : ℕ} (x : Fin a → Fin (u + 1)) (y : Fin b → Fin (u + 1)) (i : ℕ)
    (hi : i < a) : extendDemand (Fin.append x y) i = extendDemand x i := by
  unfold extendDemand
  rw [dif_pos (by omega), dif_pos hi]
  have : (⟨i, by omega⟩ : Fin (a + b)) = Fin.castAdd b ⟨i, hi⟩ := rfl
  rw [this, Fin.append_left]

lemma ext_append_right {u a b : ℕ} (x : Fin a → Fin (u + 1)) (y : Fin b → Fin (u + 1)) (i : ℕ)
    (hi : i < b) : extendDemand (Fin.append x y) (a + i) = (y ⟨i, hi⟩ : ℕ) := by
  unfold extendDemand
  rw [dif_pos (by omega)]
  have : (⟨a + i, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨i, hi⟩ := rfl
  rw [this, Fin.append_right]

lemma excess_local (N' Q : ℕ) (k : ℕ) (dem dem' : ℕ → ℕ) (h : ∀ i < k * N', dem i = dem' i) :
    excess N' Q dem k = excess N' Q dem' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ih (fun i hi => h i (by nlinarith))
    have hg : groupDemand N' dem (k + 1) = groupDemand N' dem' (k + 1) := by
      unfold groupDemand primaryRoute
      refine Finset.sum_congr rfl fun i hi => h i ?_
      simp only [Finset.mem_Ico] at hi; exact hi.2
    simp only [excess, hk, hg]

lemma trips_local (N' Q : ℕ) (j : ℕ) (dem dem' : ℕ → ℕ) (h : ∀ i < j * N', dem i = dem' i) :
    trips N' Q dem j = trips N' Q dem' j := by
  have he := excess_local N' Q (j - 1) dem dem' (fun i hi => h i (by
    have : (j - 1) * N' ≤ j * N' := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega))
  have hg : groupDemand N' dem j = groupDemand N' dem' j := by
    unfold groupDemand primaryRoute
    refine Finset.sum_congr rfl fun i hi => h i ?_
    simp only [Finset.mem_Ico] at hi; exact hi.2
  simp only [trips, workload, he, hg]

lemma groupDemand_append (N' : ℕ) {u : ℕ} (k : ℕ) (x : Fin (k * N') → Fin (u + 1))
    (y : Fin N' → Fin (u + 1)) :
    groupDemand N' (extendDemand (Fin.append x y)) (k + 1) = ∑ i, ((y i : Fin (u + 1)) : ℕ) := by
  unfold groupDemand primaryRoute
  rw [show (k + 1) * N' = k * N' + N' by ring, Nat.add_sub_cancel,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ext_append_right x y i i.2

lemma excess_append (N' Q : ℕ) {u : ℕ} (k : ℕ) (x : Fin (k * N') → Fin (u + 1))
    (y : Fin N' → Fin (u + 1)) :
    excess N' Q (extendDemand (Fin.append x y)) k = excess N' Q (extendDemand x) k :=
  excess_local N' Q k _ _ fun i hi => ext_append_left x y i hi

def gsum {u N' : ℕ} (y : Fin N' → Fin (u + 1)) : ℕ := ∑ i, ((y i : Fin (u + 1)) : ℕ)

lemma expect_mono (D : DemandLaw) (n : ℕ) (f g : (Fin n → Fin (D.u + 1)) → ℝ) (h : ∀ x, f x ≤ g x) :
    D.expect n f ≤ D.expect n g := by
  unfold DemandLaw.expect
  refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (h d) ?_
  unfold DemandLaw.prob
  exact Finset.prod_nonneg fun i _ => D.nonneg _

lemma ceilDiv_sub_le (a e Q : ℕ) : (a - e) ⌈/⌉ Q ≤ a ⌈/⌉ Q := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
  exact Nat.div_le_div_right (by omega)

lemma reduce (N' Q : ℕ) (D : DemandLaw) (M k : ℕ) (hjM : k + 1 ≤ M) :
    expTrips N' Q D M (k + 1) =
      D.expect (k * N') (fun x => (fun e : ℕ => D.expect N' (fun y => (((gsum y - e) ⌈/⌉ Q : ℕ) : ℝ)))
        (excess N' Q (extendDemand x) k)) := by
  unfold expTrips
  rw [expect_cast D (show N' * M = (k + 1) * N' + (M - (k + 1)) * N' by
      rw [← add_mul, Nat.add_sub_cancel' hjM, mul_comm]) (fun dem => (trips N' Q dem (k + 1) : ℝ)),
    expect_split]
  have hl : ∀ (x : Fin ((k + 1) * N') → Fin (D.u + 1)) (y : Fin ((M - (k + 1)) * N') → Fin (D.u + 1)),
      (trips N' Q (extendDemand (Fin.append x y)) (k + 1) : ℝ) =
        trips N' Q (extendDemand x) (k + 1) := fun x y => by
    rw [trips_local N' Q (k + 1) _ _ fun i hi => ext_append_left x y i hi]
  simp only [hl, expect_const]
  rw [expect_cast D (show (k + 1) * N' = k * N' + N' by ring)
      (fun dem => (trips N' Q dem (k + 1) : ℝ)), expect_split]
  have : ∀ x : Fin (k * N') → Fin (D.u + 1),
      D.expect N' (fun y => (trips N' Q (extendDemand (Fin.append x y)) (k + 1) : ℝ)) =
      (fun e : ℕ => D.expect N' (fun y => (((gsum y - e) ⌈/⌉ Q : ℕ) : ℝ)))
        (excess N' Q (extendDemand x) k) := by
    intro x
    simp only [trips, workload, Nat.add_sub_cancel, excess_append, groupDemand_append]; rfl
  simp only [this]

end OverlapRouting.L6

open OverlapRouting OverlapRouting.L6 in
theorem solution (N' Q : ℕ) (hN' : 1 ≤ N') (hQ : 1 ≤ Q) (D : DemandLaw) (M j : ℕ) (hj : 1 ≤ j)
    (hjM : j ≤ M) :
    expTrips N' Q D M j ≤ expTrips N' Q D M 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [reduce N' Q D M k hjM, reduce N' Q D M 0 (by omega)]
  simp only [excess]
  rw [expect_const]
  calc _ ≤ D.expect (k * N') (fun _ => D.expect N' (fun y => (((gsum y - 0) ⌈/⌉ Q : ℕ) : ℝ))) :=
        expect_mono D _ _ _ fun x => expect_mono D _ _ _ fun y => by
          exact_mod_cast ceilDiv_sub_le _ _ _
    _ = _ := expect_const D _ _
