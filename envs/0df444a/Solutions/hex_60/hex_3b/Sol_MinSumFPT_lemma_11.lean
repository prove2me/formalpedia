-- Prove2me | solution 1 for MinSumFPT.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:02:33.629129+00:00
-- url     : https://prove2.me/submissions/ab86dd5b-a145-4bf4-9673-d08f32335032

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_d2.hex_07.Def_MinSumFPT_labCost
import Definitions.hex_17.hex_3e.Def_MinSumFPT_IsCovered
import Definitions.hex_9d.hex_55.Def_MinSumFPT_wSum
import Definitions.hex_0a.hex_03.Def_MinSumFPT_Delta
import Theorems.hex_50.hex_29.Thm_MinSumFPT_core_bound


namespace MinSumFPT.IsoAux
open Finset

/-- dual lower bound: for a potential `v` with `v j - v i ≤ d i j`, every flow representing `z`
costs at least `⟨v, z⟩`. -/
lemma transNorm_ge_dot {n : ℕ} (d : Fin n → Fin n → ℝ) (v : Fin n → ℝ)
    (hv : ∀ i j, v j - v i ≤ d i j) (z : Fin n → ℝ)
    (hne : ∃ F : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ F i j) ∧
      z = ∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) :
    ∑ x, v x * z x ≤ PerturbedWF.transNorm d z := by
  unfold PerturbedWF.transNorm
  apply le_csInf
  · obtain ⟨F, hF0, hz⟩ := hne
    exact ⟨_, F, hF0, hz, rfl⟩
  · rintro c ⟨F, hF0, rfl, rfl⟩
    have key : ∑ x, v x * ((∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) :
          Fin n → ℝ) x)
        = ∑ i, ∑ j, F i j * (v j - v i) := by
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [key]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm (d i j)]
    exact mul_le_mul_of_nonneg_left (hv i j) (hF0 i j)

lemma transNorm_le_flow {n : ℕ} (d : Fin n → Fin n → ℝ) (hd0 : ∀ i j, 0 ≤ d i j)
    (z : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (hF0 : ∀ i j, 0 ≤ F i j)
    (hz : z = ∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) :
    PerturbedWF.transNorm d z ≤ ∑ i, ∑ j, d i j * F i j := by
  unfold PerturbedWF.transNorm
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨G, hG0, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hd0 i j) (hG0 i j)
  · exact ⟨F, hF0, hz, rfl⟩

/-- the star flow `y ↦ x` with masses `π y`. -/
lemma star_repr {n : ℕ} (x : Fin n) (π : Fin n → ℝ) (hπ1 : ∑ y, π y = 1) :
    unitVec x - π = ∑ i, ∑ j, (if j = x then π i else 0) •
      (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) := by
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, unitVec]
  have : ∀ i, ∑ j, (if j = x then π i else 0) *
      ((Pi.single j (1:ℝ) : Fin n → ℝ) t - (Pi.single i (1:ℝ) : Fin n → ℝ) t)
      = π i * ((Pi.single x (1:ℝ) : Fin n → ℝ) t - (Pi.single i (1:ℝ) : Fin n → ℝ) t) := by
    intro i
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
  congr 1
  simp [Pi.single_apply]

theorem transNorm_star {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (x : Fin n) (π : Fin n → ℝ) (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) :
    PerturbedWF.transNorm d (unitVec x - π) = ∑ y, π y * d x y := by
  obtain ⟨hdd, hd0, hds, hdt⟩ := hd
  have hrep := star_repr x π hπ1
  apply le_antisymm
  · refine (transNorm_le_flow d hd0 _ _ (fun i j => ?_) hrep).trans (le_of_eq ?_)
    · split_ifs <;> simp [hπ0]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single x]
      · simp [hds i x, mul_comm]
      · intro b _ hb; simp [hb]
      · simp
  · have h := transNorm_ge_dot d (fun t => - d x t) (fun i j => ?_) (unitVec x - π)
      ⟨_, fun i j => ?_, hrep⟩
    · refine le_of_eq_of_le ?_ h
      simp only [Pi.sub_apply, unitVec, mul_sub, Finset.sum_sub_distrib]
      have : ∑ t, -d x t * (Pi.single x (1:ℝ) : Fin n → ℝ) t = 0 := by
        rw [Finset.sum_eq_single x] <;> simp_all
      rw [this]
      simp [mul_comm]
    · have := hdt x i j
      have := hdt x j i
      linarith [hds i j]
    · split_ifs <;> simp [hπ0]

theorem transNorm_pair {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (x y : Fin n) : PerturbedWF.transNorm d (unitVec x - unitVec y) = d x y := by
  have h := transNorm_star d hd x (unitVec y) (fun t => by
    simp only [unitVec, Pi.single_apply]; split_ifs <;> norm_num) (by simp [unitVec])
  rw [h, Finset.sum_eq_single y]
  · simp [unitVec, hd.2.2.1 x y]
  · intro b _ hb; simp [unitVec, hb]
  · simp

lemma centroid_nonneg {n : ℕ} (C : Finset (Fin n)) (y : Fin n) : 0 ≤ centroid C y := by
  unfold centroid; split_ifs <;> positivity

lemma centroid_sum {n : ℕ} (C : Finset (Fin n)) (hC : C.Nonempty) : ∑ y, centroid C y = 1 := by
  unfold centroid
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  field_simp

theorem transNorm_centroid {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (C : Finset (Fin n)) (hC : C.Nonempty) (x : Fin n) :
    PerturbedWF.transNorm d (unitVec x - centroid C) = (1 / (C.card : ℝ)) * ∑ y ∈ C, d x y := by
  rw [transNorm_star d hd x _ (centroid_nonneg C) (centroid_sum C hC), Finset.mul_sum]
  unfold centroid
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp

end MinSumFPT.IsoAux



open scoped Classical

namespace MinSumFPT.L1011
open MinSumFPT

variable {n : ℕ} (d : Fin n → Fin n → ℝ)

lemma cost_nonneg (hd : MinSumClust.IsPseudometric d) (C : Finset (Fin n)) :
    0 ≤ MinSumClust.cost d C :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hd.2.1 x y

lemma labCost_nonneg {k : ℕ} (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k) :
    0 ≤ labCost d σ :=
  Finset.sum_nonneg fun i _ => cost_nonneg d hd _

lemma approx_iff (hd : MinSumClust.IsPseudometric d) (Λ : ℝ) (k : ℕ) (ε α : ℝ)
    (C : Finset (Fin n)) (p : Fin n) :
    IsApproxCenter d Λ k ε α C p ↔
      (C.card:ℝ) * ∑ x ∈ C, d x p ≤ ε / (4 * α) * (Λ / k) + α * MinSumClust.cost d C := by
  unfold IsApproxCenter; simp only [IsoAux.transNorm_pair d hd]

lemma delta_eq (hd : MinSumClust.IsPseudometric d) (C : Finset (Fin n)) (hC : C.Nonempty) :
    Delta d C = MinSumClust.cost d C / (C.card:ℝ) ^ 2 := by
  have hc : (C.card:ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  unfold Delta
  simp only [IsoAux.transNorm_centroid d hd C hC, ← Finset.mul_sum]
  unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1
  field_simp

/-- membership in `core₂(C)` in plain sums: `|C| ⋅ ∑_{y∈C} d(y,q) ≤ 2 cost(C)`. -/
lemma core_spec (hd : MinSumClust.IsPseudometric d) (C : Finset (Fin n)) (hC : C.Nonempty)
    (q : Fin n) (hq : q ∈ core d 2 C) :
    q ∈ C ∧ (C.card:ℝ) * ∑ y ∈ C, d y q ≤ 2 * MinSumClust.cost d C := by
  unfold core at hq; rw [Finset.mem_filter] at hq
  refine ⟨hq.1, ?_⟩
  have h := hq.2
  rw [IsoAux.transNorm_centroid d hd C hC, delta_eq d hd C hC] at h
  have hc : (0:ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hsym : ∑ y ∈ C, d y q = ∑ y ∈ C, d q y := Finset.sum_congr rfl fun y _ => hd.2.2.1 y q
  rw [hsym]
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (C.card:ℝ) ^ 2)
  have e1 : (C.card:ℝ) ^ 2 * (1 / (C.card:ℝ) * ∑ y ∈ C, d q y) = C.card * ∑ y ∈ C, d q y := by
    field_simp
  have e2 : (C.card:ℝ) ^ 2 * (2 * (MinSumClust.cost d C / (C.card:ℝ) ^ 2)) =
      2 * MinSumClust.cost d C := by field_simp
  linarith

section W
variable (M : Finset (Fin n)) (hM : M.Nonempty)

lemma w_le (q m : Fin n) (hm : m ∈ M) : distToSet d M hM q ≤ d q m := Finset.inf'_le _ hm

lemma w_attain (q : Fin n) : ∃ m ∈ M, distToSet d M hM q = d q m := by
  obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_inf' hM (d q); exact ⟨m, hm, h⟩

lemma w_nonneg (hd : MinSumClust.IsPseudometric d) (q : Fin n) : 0 ≤ distToSet d M hM q := by
  obtain ⟨m, _, h⟩ := w_attain d M hM q; rw [h]; exact hd.2.1 q m

lemma w_tri (hd : MinSumClust.IsPseudometric d) (p q : Fin n) :
    distToSet d M hM p ≤ d p q + distToSet d M hM q := by
  obtain ⟨m, hm, h⟩ := w_attain d M hM q
  rw [h]; exact (w_le d M hM p m hm).trans (hd.2.2.2 p q m)

lemma wSum_nonneg (hd : MinSumClust.IsPseudometric d) (S : Finset (Fin n)) : 0 ≤ wSum d M hM S :=
  Finset.sum_nonneg fun q _ => w_nonneg d M hM hd q

lemma wSum_mono (hd : MinSumClust.IsPseudometric d) {S T : Finset (Fin n)} (h : S ⊆ T) :
    wSum d M hM S ≤ wSum d M hM T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun q _ _ => w_nonneg d M hM hd q

/-- If `C` is not `(ε,5)`-covered by `M`, every core point has `3 cost(C) < |C|² ⋅ d(q, m_q)`. -/
lemma not_cov_core (hd : MinSumClust.IsPseudometric d) {k : ℕ} (Λ ε : ℝ) (hΛ : 0 ≤ Λ)
    (hε : 0 < ε) (C : Finset (Fin n)) (hC : C.Nonempty)
    (hj : ¬ IsCovered d Λ k ε 5 M C) (q : Fin n) (hq : q ∈ core d 2 C) :
    3 * MinSumClust.cost d C < (C.card:ℝ) ^ 2 * distToSet d M hM q := by
  obtain ⟨_, hqs⟩ := core_spec d hd C hC q hq
  obtain ⟨m, hm, hw⟩ := w_attain d M hM q
  have hnot : ¬ IsApproxCenter d Λ k ε 5 C m := fun h => hj ⟨m, hm, h⟩
  rw [approx_iff d hd] at hnot; push Not at hnot
  have h0 : 0 ≤ ε / (4 * 5) * (Λ / k) := by positivity
  have htri := Finset.sum_le_sum (s := C) (fun x _ => hd.2.2.2 x q m)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at htri
  have hc : (0:ℝ) ≤ C.card := by positivity
  have h3 := mul_le_mul_of_nonneg_left htri hc
  have e : (C.card:ℝ) * (∑ x ∈ C, d x q + C.card * d q m) =
      C.card * ∑ x ∈ C, d x q + (C.card:ℝ) ^ 2 * d q m := by ring
  rw [hw]; linarith

end W

/-- Package of the facts about a non-covered cluster used in Lemmas 10 and 11. -/
lemma key_facts (hd : MinSumClust.IsPseudometric d) {k : ℕ} (Λ ε : ℝ) (hΛ : 0 ≤ Λ)
    (hε : 0 < ε) (M : Finset (Fin n)) (hM : M.Nonempty) (C : Finset (Fin n)) (hC : C.Nonempty)
    (hj : ¬ IsCovered d Λ k ε 5 M C) :
    let a : ℝ := C.card
    let W := wSum d M hM (core d 2 C)
    (core d 2 C).Nonempty ∧ a < 2 * (core d 2 C).card ∧
    MinSumClust.cost d C ≤ a * W ∧
    (∀ q ∈ core d 2 C, 0 < distToSet d M hM q) ∧
    ∃ q0 ∈ core d 2 C, ∃ m0 ∈ M,
      ((core d 2 C).card : ℝ) * distToSet d M hM q0 ≤ W ∧
      a * wSum d M hM C ≤ 2 * MinSumClust.cost d C + 2 * a * W ∧
      a * ∑ x ∈ C, d x m0 ≤ 2 * MinSumClust.cost d C + 2 * a * W := by
  intro a W
  set K := core d 2 C with hK
  have ha : (0:ℝ) < a := by simp only [a]; exact_mod_cast hC.card_pos
  have hcb := MinSumFPT.core_bound d hd 2 (by norm_num) C hC
  rw [← hK] at hcb
  have hKa : a < 2 * K.card := by
    have : (1 - (2:ℝ)⁻¹) * a = a / 2 := by ring
    linarith
  have hKne : K.Nonempty := by
    rw [← Finset.card_pos]; by_contra h; push Not at h
    have : K.card = 0 := by omega
    rw [this] at hKa; simp at hKa; linarith
  have hcost0 := cost_nonneg d hd C
  have hwpos : ∀ q ∈ K, 0 < distToSet d M hM q := by
    intro q hq
    have := not_cov_core d M hM hd Λ ε hΛ hε C hC hj q hq
    by_contra h; push Not at h
    have : (C.card:ℝ) ^ 2 * distToSet d M hM q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  -- cost ≤ a W
  have hcostW : MinSumClust.cost d C ≤ a * W := by
    have hsum : ∑ q ∈ K, 3 * MinSumClust.cost d C ≤ ∑ q ∈ K, a ^ 2 * distToSet d M hM q :=
      Finset.sum_le_sum fun q hq => (not_cov_core d M hM hd Λ ε hΛ hε C hC hj q hq).le
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hW : ∑ q ∈ K, distToSet d M hM q = W := rfl
    rw [hW] at hsum
    -- K.card * 3 cost ≤ a² W, a < 2 K.card
    have h1 : a * (3 * MinSumClust.cost d C) ≤ 2 * (a ^ 2 * W) := by
      have := mul_le_mul_of_nonneg_right hKa.le (by positivity : (0:ℝ) ≤ 3 * MinSumClust.cost d C)
      nlinarith
    have h2 : a * (3 * MinSumClust.cost d C) ≤ a * (2 * (a * W)) := by nlinarith
    have h3 := le_of_mul_le_mul_left h2 ha
    linarith
  -- q0 minimizing w over K
  obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image K (fun q => distToSet d M hM q) hKne
  obtain ⟨m0, hm0, hw0⟩ := w_attain d M hM q0
  have hq0W : (K.card : ℝ) * distToSet d M hM q0 ≤ W := by
    have := Finset.sum_le_sum (s := K) (fun q hq => hmin q hq)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hw0nn := w_nonneg d M hM hd q0
  have haq0 : a * distToSet d M hM q0 ≤ 2 * W := by
    have := mul_le_mul_of_nonneg_right hKa.le hw0nn
    linarith
  obtain ⟨_, hq0s⟩ := core_spec d hd C hC q0 hq0
  refine ⟨hKne, hKa, hcostW, hwpos, q0, hq0, m0, hm0, hq0W, ?_, ?_⟩
  · have h := Finset.sum_le_sum (s := C) (fun p _ => w_tri d M hM hd p q0)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
    have h2 := mul_le_mul_of_nonneg_left h ha.le
    have e : a * (∑ x ∈ C, d x q0 + C.card * distToSet d M hM q0) =
        a * ∑ x ∈ C, d x q0 + a * (a * distToSet d M hM q0) := by ring
    have h4 : a * (a * distToSet d M hM q0) ≤ a * (2 * W) := mul_le_mul_of_nonneg_left haq0 ha.le
    unfold wSum
    linarith
  · have htri := Finset.sum_le_sum (s := C) (fun x _ => hd.2.2.2 x q0 m0)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hw0] at htri
    have h2 := mul_le_mul_of_nonneg_left htri ha.le
    have e : a * (∑ x ∈ C, d x q0 + C.card * distToSet d M hM q0) =
        a * ∑ x ∈ C, d x q0 + a * (a * distToSet d M hM q0) := by ring
    have h4 : a * (a * distToSet d M hM q0) ≤ a * (2 * W) := mul_le_mul_of_nonneg_left haq0 ha.le
    linarith

end MinSumFPT.L1011


namespace MinSumFPT.L1011
open MinSumFPT

/-- Lemma 10 (ζ = 1/600), reusable form. -/
theorem lemma10 {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (σ : Fin n → Fin k)
    (hsort : ∀ i j : Fin k, i ≤ j → (clusterOf σ j).card ≤ (clusterOf σ i).card)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (Λ : ℝ) (hΛ : labCost d σ ≤ Λ)
    (M : Finset (Fin n)) (hM : M.Nonempty) (j : Fin k)
    (hj : ¬ IsCovered d Λ k ε 5 M (clusterOf σ j))
    (hmin : ∀ j' : Fin k, j' < j → IsCovered d Λ k ε 5 M (clusterOf σ j'))
    (i : ℕ) (hi : core d 2 (clusterOf σ j) ⊆ levelSet d M hM i) :
    ε * (1 / 600) / k *
        wSum d M hM (Finset.univ.filter (fun x => σ x ≤ j) ∩ levelSet d M hM i) ≤
      wSum d M hM (core d 2 (clusterOf σ j) ∩ Finset.univ.filter (fun x => σ x ≤ j) ∩
        levelSet d M hM i) := by
  set C := clusterOf σ j with hCdef
  have hΛ0 : 0 ≤ Λ := (labCost_nonneg d hd σ).trans hΛ
  have hk : (0:ℝ) < k := by have := j.pos; exact_mod_cast this
  -- C nonempty
  have hC : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0
    apply hj
    obtain ⟨m, hm⟩ := hM
    refine ⟨m, hm, ?_⟩
    rw [approx_iff d hd, h0]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    have : MinSumClust.cost d ∅ = 0 := by simp [MinSumClust.cost, MinSumClust.distSet]
    rw [this]; positivity
  obtain ⟨hKne, hKa, hcostW, -, q0, hq0, m0, hm0, -, hwC, hcov⟩ :=
    key_facts d hd Λ ε hΛ0 hε0 M hM C hC hj
  set a : ℝ := (C.card : ℝ) with ha_def
  set K := core d 2 C with hK
  set W := wSum d M hM K with hW
  have ha : (0:ℝ) < a := by simp only [a]; exact_mod_cast hC.card_pos
  -- RHS equals W
  have hKS : K ∩ Finset.univ.filter (fun x => σ x ≤ j) ∩ levelSet d M hM i = K := by
    ext x
    constructor
    · intro hx; exact (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
    · intro hx
      refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx, ?_⟩, hi hx⟩
      have := (core_spec d hd C hC x hx).1
      simp only [C, clusterOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [this]
  rw [hKS]
  -- decomposition of the left set
  set T := Finset.univ.filter (fun h : Fin k => h < j) with hT
  have hS : wSum d M hM (Finset.univ.filter (fun x => σ x ≤ j)) =
      ∑ h ∈ T, wSum d M hM (clusterOf σ h) + wSum d M hM C := by
    have hdisj : Disjoint (Finset.univ.filter (fun x => σ x < j)) C := by
      rw [Finset.disjoint_left]; intro x hx hxC
      simp only [C, clusterOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx hxC
      rw [hxC] at hx; exact lt_irrefl _ hx
    have hunion : Finset.univ.filter (fun x => σ x ≤ j) =
        Finset.univ.filter (fun x => σ x < j) ∪ C := by
      ext x; simp only [C, clusterOf, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]; exact le_iff_lt_or_eq
    rw [hunion]; unfold wSum; rw [Finset.sum_union hdisj]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x => σ x < j)) (t := T)
      (g := σ) (fun x hx => by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx)]
    refine Finset.sum_congr rfl fun h hh => ?_
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    congr 1; ext x
    simp only [clusterOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · intro h2; exact ⟨h2 ▸ hh, h2⟩
  -- bound for each covered earlier cluster
  have hprev : ∀ h ∈ T, a * wSum d M hM (clusterOf σ h) ≤
      ε / (4 * 5) * (Λ / k) + 5 * MinSumClust.cost d (clusterOf σ h) := by
    intro h hh
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    obtain ⟨m, hm, hcov'⟩ := hmin h hh
    rw [approx_iff d hd] at hcov'
    have hsz : a ≤ (clusterOf σ h).card := by simp only [a, C]; exact_mod_cast hsort h j hh.le
    have hw : wSum d M hM (clusterOf σ h) ≤ ∑ x ∈ clusterOf σ h, d x m :=
      Finset.sum_le_sum fun x _ => w_le d M hM x m hm
    have h1 : a * wSum d M hM (clusterOf σ h) ≤ (clusterOf σ h).card * wSum d M hM (clusterOf σ h) :=
      mul_le_mul_of_nonneg_right hsz (wSum_nonneg d M hM hd _)
    have h2 := mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ (clusterOf σ h).card)
    linarith
  have hX : a * ∑ h ∈ T, wSum d M hM (clusterOf σ h) ≤
      ε / 20 * Λ + 5 * ∑ h ∈ T, MinSumClust.cost d (clusterOf σ h) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hprev).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hTc : (T.card : ℝ) ≤ k := by
      have := Finset.card_le_univ T; simp only [Fintype.card_fin] at this; exact_mod_cast this
    have : (T.card : ℝ) * (ε / (4 * 5) * (Λ / k)) ≤ ε / 20 * Λ := by
      have e : (k:ℝ) * (ε / (4 * 5) * (Λ / k)) = ε / 20 * Λ := by field_simp; ring
      rw [← e]; exact mul_le_mul_of_nonneg_right hTc (by positivity)
    linarith
  -- costs ≤ Λ
  have hcosts : ∑ h ∈ T, MinSumClust.cost d (clusterOf σ h) + MinSumClust.cost d C ≤ Λ := by
    have hjT : j ∉ T := by simp [T]
    have : ∑ h ∈ insert j T, MinSumClust.cost d (clusterOf σ h) ≤ labCost d σ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun h _ _ => cost_nonneg d hd _
    rw [Finset.sum_insert hjT] at this
    linarith
  have hT0 : 0 ≤ ∑ h ∈ T, MinSumClust.cost d (clusterOf σ h) :=
    Finset.sum_nonneg fun h _ => cost_nonneg d hd _
  have hcost0 := cost_nonneg d hd C
  -- conclude by contradiction
  by_contra hneg
  push Not at hneg
  set β := ε * (1 / 600) / k with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 / 600 := by
    rw [hβ, div_le_iff₀ hk]
    have : (1:ℝ) ≤ k := by have := j.pos; exact_mod_cast this
    nlinarith
  have hLS := wSum_mono d M hM hd (Finset.inter_subset_left (s₁ := Finset.univ.filter (fun x => σ x ≤ j))
    (s₂ := levelSet d M hM i))
  rw [hS] at hLS
  -- a W < β (a X + a w(C))
  set X := ∑ h ∈ T, wSum d M hM (clusterOf σ h) with hXdef
  have h1 : W < β * (X + wSum d M hM C) := lt_of_lt_of_le hneg (mul_le_mul_of_nonneg_left hLS hβ0)
  have h2 : a * W < β * (a * X + a * wSum d M hM C) := by
    have := mul_lt_mul_of_pos_left h1 ha; nlinarith
  have h3 : β * (a * X + a * wSum d M hM C) ≤
      β * (ε / 20 * Λ + 5 * ∑ h ∈ T, MinSumClust.cost d (clusterOf σ h) +
        (2 * MinSumClust.cost d C + 2 * a * W)) := by
    apply mul_le_mul_of_nonneg_left _ hβ0; linarith
  have hεΛ : β * (ε / 20 * Λ) ≤ β * (Λ / 20) := by
    apply mul_le_mul_of_nonneg_left _ hβ0; nlinarith
  have hW0 : 0 ≤ a * W := by have := wSum_nonneg d M hM hd K; positivity
  have hQ : β * (2 * a * W) ≤ 2 / 600 * (a * W) := by nlinarith
  have hP : β * (5 * (∑ h ∈ T, MinSumClust.cost d (clusterOf σ h) + MinSumClust.cost d C)) ≤ β * (5 * Λ) := by
    apply mul_le_mul_of_nonneg_left _ hβ0; linarith
  have hexp : β * (ε / 20 * Λ + 5 * ∑ h ∈ T, MinSumClust.cost d (clusterOf σ h) +
        (2 * MinSumClust.cost d C + 2 * a * W)) ≤
      β * (ε / 20 * Λ) + β * (5 * (∑ h ∈ T, MinSumClust.cost d (clusterOf σ h) +
        MinSumClust.cost d C)) + β * (2 * a * W) := by
    have : 2 * MinSumClust.cost d C ≤ 5 * MinSumClust.cost d C := by linarith
    nlinarith
  have hR : β * Λ = ε * Λ / (600 * k) := by rw [hβ]; field_simp
  have hmain : a * W ≤ 6 * (ε * Λ / (600 * k)) := by nlinarith
  have hcov' : ¬ IsApproxCenter d Λ k ε 5 C m0 := fun h => hj ⟨m0, hm0, h⟩
  rw [approx_iff d hd] at hcov'
  apply hcov'
  have e30 : ε / (4 * 5) * (Λ / k) = 30 * (ε * Λ / (600 * k)) := by field_simp; ring
  have hR0 : 0 ≤ ε * Λ / (600 * k) := by positivity
  linarith

end MinSumFPT.L1011


namespace MinSumFPT.L1011
open MinSumFPT

lemma cover_bound_core {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (M : Finset (Fin n)) (hM : M.Nonempty) (C : Finset (Fin n)) (hC : C.Nonempty)
    (q : Fin n) (hq : q ∈ core d 2 C) :
    ∃ m ∈ M, (C.card:ℝ) * ∑ x ∈ C, d x m ≤
      2 * MinSumClust.cost d C + (C.card:ℝ) ^ 2 * distToSet d M hM q := by
  obtain ⟨_, hqs⟩ := core_spec d hd C hC q hq
  obtain ⟨m, hm, hw⟩ := w_attain d M hM q
  refine ⟨m, hm, ?_⟩
  have htri := Finset.sum_le_sum (s := C) (fun x _ => hd.2.2.2 x q m)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hw] at htri
  have h2 := mul_le_mul_of_nonneg_left htri (by positivity : (0:ℝ) ≤ C.card)
  have e : (C.card:ℝ) * (∑ x ∈ C, d x q + C.card * distToSet d M hM q) =
      C.card * ∑ x ∈ C, d x q + (C.card:ℝ) ^ 2 * distToSet d M hM q := by ring
  linarith

lemma mem_levelSet {n : ℕ} (d : Fin n → Fin n → ℝ) (M : Finset (Fin n)) (hM : M.Nonempty)
    (i : ℕ) (q : Fin n) :
    q ∈ levelSet d M hM i ↔ distToSet d M hM q ≤ (1 / 2 : ℝ) ^ i * ∑ p, distToSet d M hM p := by
  unfold levelSet Gamma; simp

/-- arithmetic for Lemma 11: `20 k n⁴ x < ε` when `x (nk/ε)^10 < 1`, `n ≥ 2`. -/
lemma arith11 (n k ε x : ℝ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1) (hx : 0 ≤ x)
    (h : x * (n * k / ε) ^ 10 < 1) : 20 * k * n ^ 4 * x ≤ ε := by
  have hnk : (n * k / ε) ^ 10 = (n * k) ^ 10 / ε ^ 10 := by rw [div_pow]
  rw [hnk, mul_div_assoc', div_lt_one (by positivity)] at h
  have hε10 : ε ^ 10 ≤ ε := by
    calc ε ^ 10 ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1.le (by norm_num)
      _ = ε := pow_one ε
  have hbig : 20 * k * n ^ 4 ≤ (n * k) ^ 10 := by
    have hn6 : (64:ℝ) ≤ n ^ 6 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn 6; norm_num at this; linarith
    have hk9 : (1:ℝ) ≤ k ^ 9 := one_le_pow₀ hk
    have : (n * k) ^ 10 = n ^ 4 * k * (n ^ 6 * k ^ 9) := by ring
    rw [this]
    have h1 : 0 ≤ n ^ 4 * k := by positivity
    have h2 : (64:ℝ) ≤ n ^ 6 * k ^ 9 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 h1
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hbig hx]

theorem lemma11 {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (σ : Fin n → Fin k)
    (hsort : ∀ i j : Fin k, i ≤ j → (clusterOf σ j).card ≤ (clusterOf σ i).card)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (Λ : ℝ) (hΛ : labCost d σ ≤ Λ)
    (M : Finset (Fin n)) (hM : M.Nonempty) (j : Fin k)
    (hj : ¬ IsCovered d Λ k ε 5 M (clusterOf σ j))
    (hmin : ∀ j' : Fin k, j' < j → IsCovered d Λ k ε 5 M (clusterOf σ j'))
    (c : ℝ) (hc : c ≤ (n : ℝ) ^ 2) (hsum : ∑ p, distToSet d M hM p ≤ c * Λ) :
    ∃ i : ℕ, (i : ℝ) ≤ 10 * Real.logb 2 (n * k / ε) ∧
      ε * (1 / 600) / (2 * k) * wSum d M hM (levelSet d M hM i) ≤
        wSum d M hM (core d 2 (clusterOf σ j) ∩ levelSet d M hM i) := by
  set C := clusterOf σ j with hCdef
  have hΛ0 : 0 ≤ Λ := (labCost_nonneg d hd σ).trans hΛ
  have hk1 : (1:ℝ) ≤ k := by have := j.pos; exact_mod_cast this
  have hk : (0:ℝ) < k := by linarith
  have hC : C.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0
    apply hj
    obtain ⟨m, hm⟩ := hM
    refine ⟨m, hm, ?_⟩
    rw [approx_iff d hd, h0]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    have : MinSumClust.cost d ∅ = 0 := by simp [MinSumClust.cost, MinSumClust.distSet]
    rw [this]; positivity
  obtain ⟨hKne, hKa, hcostW, hwpos, -⟩ := key_facts d hd Λ ε hΛ0 hε0 M hM C hC hj
  set a : ℝ := (C.card : ℝ) with ha_def
  set K := core d 2 C with hK
  set W := wSum d M hM K with hW
  have ha : (0:ℝ) < a := by simp only [a]; exact_mod_cast hC.card_pos
  set T := ∑ p, distToSet d M hM p with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun p _ => w_nonneg d M hM hd p
  have hcost0 := cost_nonneg d hd C
  -- n ≥ 2
  have hn2 : 2 ≤ n := by
    obtain ⟨q, hq⟩ := hKne
    by_contra hlt; push Not at hlt
    obtain ⟨m, hm, hw⟩ := w_attain d M hM q
    have : m = q := by
      apply Fin.ext; have := m.isLt; have := q.isLt; omega
    have h0 := hwpos q hq
    rw [hw, this, hd.1 q] at h0
    exact lt_irrefl _ h0
  have hn2r : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have han : a ≤ n := by
    simp only [a]
    have := Finset.card_le_univ C; simp only [Fintype.card_fin] at this; exact_mod_cast this
  -- Claim B: K ⊆ L_i forces i ≤ B
  have claimB : ∀ i : ℕ, K ⊆ levelSet d M hM i → (i:ℝ) ≤ 10 * Real.logb 2 (n * k / ε) := by
    intro i hi
    by_contra hlt; push Not at hlt
    obtain ⟨q, hq⟩ := hKne
    obtain ⟨m, hm, hcb⟩ := cover_bound_core d hd M hM C hC q hq
    have hwq := (mem_levelSet d M hM i q).mp (hi hq)
    set x : ℝ := (1/2:ℝ) ^ i with hx
    have hx0 : 0 ≤ x := by positivity
    have hpos : 0 < (n:ℝ) * k / ε := by positivity
    have hlog : Real.logb 2 (n * k / ε) < (i:ℝ) / 10 := by linarith
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos] at hlog
    have h10 : ((n:ℝ) * k / ε) ^ 10 < 2 ^ i := by
      have := pow_lt_pow_left₀ hlog hpos.le (by norm_num : (10:ℕ) ≠ 0)
      rw [← Real.rpow_natCast ((2:ℝ) ^ ((i:ℝ) / 10)), ← Real.rpow_mul (by norm_num)] at this
      have e : (i:ℝ) / 10 * ((10:ℕ):ℝ) = (i:ℕ) := by push_cast; ring
      rw [e, Real.rpow_natCast] at this; exact this
    have hxlt : x * ((n:ℝ) * k / ε) ^ 10 < 1 := by
      have h2i : x * 2 ^ i = 1 := by rw [hx, ← mul_pow]; norm_num
      calc x * ((n:ℝ) * k / ε) ^ 10 < x * 2 ^ i := by
            apply mul_lt_mul_of_pos_left h10; positivity
        _ = 1 := h2i
    have harith := arith11 n k ε x hn2r hk1 hε0 hε1 hx0 hxlt
    -- a² w(q) ≤ n⁴ x Λ ≤ ε Λ /(20 k)
    have hTc : T ≤ (n:ℝ) ^ 2 * Λ := hsum.trans (mul_le_mul_of_nonneg_right hc hΛ0)
    have hw1 : distToSet d M hM q ≤ x * ((n:ℝ) ^ 2 * Λ) :=
      hwq.trans (mul_le_mul_of_nonneg_left hTc hx0)
    have ha2 : a ^ 2 ≤ (n:ℝ) ^ 2 := pow_le_pow_left₀ ha.le han 2
    have hw0 := w_nonneg d M hM hd q
    have h3 : a ^ 2 * distToSet d M hM q ≤ (n:ℝ) ^ 2 * (x * ((n:ℝ) ^ 2 * Λ)) :=
      mul_le_mul ha2 hw1 hw0 (by positivity)
    have h4 : (n:ℝ) ^ 2 * (x * ((n:ℝ) ^ 2 * Λ)) * (20 * k) ≤ ε * Λ := by
      have := mul_le_mul_of_nonneg_right harith hΛ0
      nlinarith
    have hcov : ¬ IsApproxCenter d Λ k ε 5 C m := fun h => hj ⟨m, hm, h⟩
    rw [approx_iff d hd] at hcov
    apply hcov
    have e : ε / (4 * 5) * (Λ / k) = ε * Λ / (20 * k) := by field_simp; ring
    rw [e]
    have h5 : (n:ℝ) ^ 2 * (x * ((n:ℝ) ^ 2 * Λ)) ≤ ε * Λ / (20 * k) := by
      rw [le_div_iff₀ (by positivity)]; exact h4
    linarith
  -- Claim A
  have claimA : K ⊆ levelSet d M hM 0 := by
    intro q _
    rw [mem_levelSet]; simp only [pow_zero, one_mul]
    exact Finset.single_le_sum (fun p _ => w_nonneg d M hM hd p) (Finset.mem_univ q)
  have hex : ∃ i : ℕ, ¬ K ⊆ levelSet d M hM (i + 1) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (10 * Real.logb 2 (n * k / ε))
    refine ⟨N, fun h => ?_⟩
    have := claimB (N + 1) h; push_cast at this; linarith
  set i0 := Nat.find hex with hi0
  have hnot : ¬ K ⊆ levelSet d M hM (i0 + 1) := Nat.find_spec hex
  have hin : K ⊆ levelSet d M hM i0 := by
    rcases Nat.eq_zero_or_pos i0 with h0 | hpos
    · rw [h0]; exact claimA
    · obtain ⟨m', hm'⟩ : ∃ m', i0 = m' + 1 := ⟨i0 - 1, by omega⟩
      have := Nat.find_min hex (show m' < i0 by omega)
      push Not at this
      rw [hm']; exact this
  refine ⟨i0, claimB i0 hin, ?_⟩
  set L := levelSet d M hM i0 with hL
  have hKL : K ∩ L = K := Finset.inter_eq_left.mpr hin
  rw [hKL]
  -- p* with w(p*) > Γ_{i0}/2
  obtain ⟨ps, hpsK, hpsL⟩ : ∃ ps ∈ K, ps ∉ levelSet d M hM (i0 + 1) := by
    by_contra h; push Not at h; exact hnot h
  rw [mem_levelSet] at hpsL; push Not at hpsL
  have hGam : ∀ q ∈ L, distToSet d M hM q ≤ 2 * distToSet d M hM ps := by
    intro q hq
    rw [hL, mem_levelSet] at hq
    have : (1/2:ℝ) ^ (i0 + 1) * T = (1/2) * ((1/2:ℝ) ^ i0 * T) := by ring
    rw [this] at hpsL; linarith
  -- a w(p*) ≤ 6 W
  have hps6 : a * distToSet d M hM ps ≤ 6 * W := by
    have h1 := Finset.sum_le_sum (s := K) (fun q _ => w_tri d M hM hd ps q)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    -- ∑_{q∈K} d ps q ≤ ∑_{q∈C} d q ps ≤ 2 cost / a ≤ 2 W
    have hsub : ∑ q ∈ K, d ps q ≤ ∑ q ∈ C, d q ps := by
      have hKC : K ⊆ C := fun x hx => (core_spec d hd C hC x hx).1
      calc ∑ q ∈ K, d ps q = ∑ q ∈ K, d q ps := Finset.sum_congr rfl fun q _ => hd.2.2.1 ps q
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hKC fun q _ _ => hd.2.1 q ps
    have hcs := (core_spec d hd C hC ps hpsK).2
    have h2 : a * ∑ q ∈ C, d q ps ≤ a * (2 * W) := by linarith
    have h3 := le_of_mul_le_mul_left h2 ha
    have hwps := w_nonneg d M hM hd ps
    have h4 : (K.card:ℝ) * distToSet d M hM ps ≤ 3 * W := by
      have : (∑ q ∈ K, distToSet d M hM q) = W := rfl
      linarith
    have := mul_le_mul_of_nonneg_right hKa.le hwps
    linarith
  -- split L into σ ≤ j and σ > j
  have hsplit : wSum d M hM L = wSum d M hM (Finset.univ.filter (fun x => σ x ≤ j) ∩ L) +
      wSum d M hM (Finset.univ.filter (fun x => ¬ σ x ≤ j) ∩ L) := by
    unfold wSum
    rw [← Finset.sum_union]
    · congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; exact absurd h1.1 (not_le.mpr h2.1)
  -- lower part via Lemma 10
  have h10 := lemma10 d hd σ hsort ε hε0 hε1 Λ hΛ M hM j hj hmin i0 hin
  have hKS : K ∩ Finset.univ.filter (fun x => σ x ≤ j) ∩ L = K := by
    ext x
    constructor
    · intro hx; exact (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
    · intro hx
      refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hx, ?_⟩, hin hx⟩
      have := (core_spec d hd C hC x hx).1
      simp only [C, clusterOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [this]
  rw [hKS] at h10
  -- upper part: card ≤ k a, each weight ≤ 2 w(p*)
  set U := Finset.univ.filter (fun x => ¬ σ x ≤ j) with hU
  have hUcard : (U.card : ℝ) ≤ k * a := by
    set t := Finset.univ.filter (fun h : Fin k => ¬ h ≤ j)
    have hcard := Finset.card_eq_sum_card_fiberwise (s := U) (t := t) (f := σ)
      (fun x hx => by simp [U, t] at hx ⊢; exact hx)
    have hle : ∀ h ∈ t, (U.filter (fun x => σ x = h)).card ≤ C.card := by
      intro h hh
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hh
      have : U.filter (fun x => σ x = h) ⊆ clusterOf σ h := by
        intro x hx; simp [clusterOf] at hx ⊢; exact hx.2
      exact (Finset.card_le_card this).trans (hsort j h (le_of_lt (not_le.mp hh)))
    have h1 : U.card ≤ t.card * C.card := by
      rw [hcard]; exact (Finset.sum_le_sum hle).trans (by rw [Finset.sum_const, smul_eq_mul])
    have h2 : t.card ≤ k := by have := Finset.card_le_univ t; simpa using this
    have h3 : (U.card:ℝ) ≤ (t.card:ℝ) * C.card := by exact_mod_cast h1
    have h4 : (t.card:ℝ) ≤ k := by exact_mod_cast h2
    simp only [a]; nlinarith [(by positivity : (0:ℝ) ≤ C.card)]
  have hupper : wSum d M hM (U ∩ L) ≤ k * a * (2 * distToSet d M hM ps) := by
    have h1 : wSum d M hM (U ∩ L) ≤ ∑ q ∈ U ∩ L, 2 * distToSet d M hM ps :=
      Finset.sum_le_sum fun q hq => hGam q (Finset.mem_inter.mp hq).2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2' : (U ∩ L).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : ((U ∩ L).card : ℝ) ≤ k * a := le_trans (by exact_mod_cast h2') hUcard
    have hw := w_nonneg d M hM hd ps
    nlinarith
  have hupper' : wSum d M hM (U ∩ L) ≤ 12 * k * W := by
    have : k * a * (2 * distToSet d M hM ps) = 2 * k * (a * distToSet d M hM ps) := by ring
    rw [this] at hupper
    nlinarith
  have hW0 : 0 ≤ W := wSum_nonneg d M hM hd K
  have hlow : 0 ≤ wSum d M hM (Finset.univ.filter (fun x => σ x ≤ j) ∩ L) := wSum_nonneg d M hM hd _
  -- assemble
  rw [hsplit]
  have e1 : ε * (1 / 600) / (2 * k) * (wSum d M hM (Finset.univ.filter (fun x => σ x ≤ j) ∩ L) +
      wSum d M hM (U ∩ L)) = (1/2) * (ε * (1 / 600) / k *
        wSum d M hM (Finset.univ.filter (fun x => σ x ≤ j) ∩ L)) +
      ε / (1200 * k) * wSum d M hM (U ∩ L) := by field_simp; ring
  rw [e1]
  have h6 : ε / (1200 * k) * wSum d M hM (U ∩ L) ≤ ε / (1200 * k) * (12 * k * W) :=
    mul_le_mul_of_nonneg_left hupper' (by positivity)
  have h7 : ε / (1200 * k) * (12 * k * W) = ε / 100 * W := by field_simp; ring
  nlinarith

end MinSumFPT.L1011


open MinSumFPT in
theorem solution {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (σ : Fin n → Fin k)
    (hsort : ∀ i j : Fin k, i ≤ j → (clusterOf σ j).card ≤ (clusterOf σ i).card)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (Λ : ℝ) (hΛ : labCost d σ ≤ Λ)
    (M : Finset (Fin n)) (hM : M.Nonempty) (j : Fin k)
    (hj : ¬ IsCovered d Λ k ε 5 M (clusterOf σ j))
    (hmin : ∀ j' : Fin k, j' < j → IsCovered d Λ k ε 5 M (clusterOf σ j'))
    (c : ℝ) (hc : c ≤ (n : ℝ) ^ 2) (hsum : ∑ p, distToSet d M hM p ≤ c * Λ) :
    ∃ i : ℕ, (i : ℝ) ≤ 10 * Real.logb 2 (n * k / ε) ∧
      ε * (1 / 600) / (2 * k) * wSum d M hM (levelSet d M hM i) ≤
        wSum d M hM (core d 2 (clusterOf σ j) ∩ levelSet d M hM i) :=
  MinSumFPT.L1011.lemma11 d hd σ hsort ε hε0 hε1 Λ hΛ M hM j hj hmin c hc hsum

