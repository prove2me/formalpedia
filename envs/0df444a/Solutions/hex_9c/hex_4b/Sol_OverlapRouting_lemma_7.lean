-- Prove2me | solution 1 for OverlapRouting.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:30:49.970868+00:00
-- url     : https://prove2.me/submissions/d5cf0ccc-6cd0-4c29-82af-253787ba614d

import Mathlib
import Definitions.hex_02.hex_29.Def_OverlapRouting_DemandLaw
import Definitions.hex_90.hex_83.Def_OverlapRouting_costAO
import Definitions.hex_0b.hex_97.Def_OverlapRouting_ZAO
import Definitions.hex_19.hex_89.Def_OverlapRouting_tripMatrix

open Matrix

namespace OverlapRouting.L7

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

/-- Sum of the group demand `∑ yᵢ` of `N'` customers. -/
def gsum {u N' : ℕ} (y : Fin N' → Fin (u + 1)) : ℕ := ∑ i, ((y i : Fin (u + 1)) : ℕ)

lemma gsum_le {u N' : ℕ} (y : Fin N' → Fin (u + 1)) : gsum y ≤ N' * u := by
  unfold gsum
  calc ∑ i, ((y i : Fin (u + 1)) : ℕ) ≤ ∑ _i : Fin N', u :=
        Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (y i).2
    _ = N' * u := by simp

lemma fiber (N' : ℕ) (D : DemandLaw) (S : Finset ℕ) (hS : ∀ y : Fin N' → Fin (D.u + 1), gsum y ∈ S)
    (G : ℕ → ℝ) :
    ∑ d ∈ S, groupPmf N' D d * G d = D.expect N' (fun y => G (gsum y)) := by
  unfold groupPmf DemandLaw.expect
  have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := gsum)
    (fun y _ => hS y) (fun y => D.prob y * G (gsum y))
  rw [← this]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_filter] at hy
  rw [← hy.2]

lemma ceil_lt (Q w : ℕ) (hQ : 1 ≤ Q) : Q * (w ⌈/⌉ Q) - w < Q + 1 := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have h1 := Nat.div_add_mod (w + Q - 1) Q
  have h2 := Nat.mod_lt (w + Q - 1) (show 0 < Q by omega)
  omega

lemma sum_delta (Q c : ℕ) (hc : c < Q + 1) (φ : ℕ → ℝ) :
    ∑ n : Fin (Q + 1), (if c = (n : ℕ) then (1 : ℝ) else 0) * φ n = φ c := by
  rw [Fin.sum_univ_eq_sum_range (fun n => (if c = n then (1 : ℝ) else 0) * φ n)]
  simp [Finset.mem_range, hc]

lemma transition (N' Q : ℕ) (hQ : 1 ≤ Q) (D : DemandLaw) (m : Fin (Q + 1)) (φ : ℕ → ℝ) :
    ∑ n, tripMatrix N' Q D m n * φ n =
      D.expect N' (fun y => φ (Q * ((gsum y - m) ⌈/⌉ Q) - (gsum y - m))) := by
  have hdisj : Disjoint (Finset.range ((m : ℕ) + 1)) (Finset.Ioc (m : ℕ) (N' * D.u)) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
  rw [← fiber N' D (Finset.range ((m : ℕ) + 1) ∪ Finset.Ioc (m : ℕ) (N' * D.u)) (fun y => by
    have := gsum_le y
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega)
    (fun d => φ (Q * ((d - m) ⌈/⌉ Q) - (d - m))),
    Finset.sum_union hdisj]
  unfold tripMatrix
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_range] at hd
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    have := sum_delta Q 0 (by omega) φ
    simp only [eq_comm (a := 0)] at this
    rw [this]
    have : d - (m : ℕ) = 0 := by omega
    rw [this]; simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [sum_delta Q _ (by rw [mul_comm]; exact ceil_lt Q _ hQ) φ, mul_comm]

lemma law (N' Q : ℕ) (hQ : 1 ≤ Q) (D : DemandLaw) (k : ℕ) (φ : ℕ → ℝ) :
    D.expect (k * N') (fun d => φ (excess N' Q (extendDemand d) k)) =
      ∑ m : Fin (Q + 1), (startVector Q ᵥ* (tripMatrix N' Q D ^ k)) m * φ m := by
  induction k generalizing φ with
  | zero =>
    rw [expect_cast D (zero_mul N') (fun dem => φ (excess N' Q dem 0))]
    simp [DemandLaw.expect, DemandLaw.prob, excess, startVector, Pi.single_apply]
  | succ k ih =>
    rw [expect_cast D (show (k + 1) * N' = k * N' + N' by ring)
      (fun dem => φ (excess N' Q dem (k + 1))), expect_split]
    have : ∀ x : Fin (k * N') → Fin (D.u + 1),
        D.expect N' (fun y => φ (excess N' Q (extendDemand (Fin.append x y)) (k + 1))) =
        (fun e : ℕ => D.expect N' (fun y => φ (Q * ((gsum y - e) ⌈/⌉ Q) - (gsum y - e))))
          (excess N' Q (extendDemand x) k) := by
      intro x
      simp only [excess, excess_append, groupDemand_append]; rfl
    simp only [this]
    have h := ih (fun e => D.expect N' (fun y => φ (Q * ((gsum y - e) ⌈/⌉ Q) - (gsum y - e))))
    rw [h, pow_succ, ← Matrix.vecMul_vecMul]
    generalize startVector Q ᵥ* tripMatrix N' Q D ^ k = v
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← transition N' Q hQ D m φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring

end OverlapRouting.L7

open OverlapRouting OverlapRouting.L7 in
theorem solution (N' Q : ℕ) (hN' : 1 ≤ N') (hQ : 1 ≤ Q) (D : DemandLaw) (M j : ℕ) (hj : 1 ≤ j)
    (hjM : j ≤ M) :
    expTrips N' Q D M j =
      (startVector Q ᵥ* (tripMatrix N' Q D ^ (j - 1))) ⬝ᵥ tripReward N' Q D := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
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
  rw [law N' Q hQ D k (fun e => D.expect N' (fun y => (((gsum y - e) ⌈/⌉ Q : ℕ) : ℝ))),
    Nat.add_sub_cancel, dotProduct]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  unfold tripReward
  exact (fiber N' D _ (fun y => Finset.mem_range.mpr (Nat.lt_succ_of_le (gsum_le y)))
    (fun d => (((d - m) ⌈/⌉ Q : ℕ) : ℝ))).symm
