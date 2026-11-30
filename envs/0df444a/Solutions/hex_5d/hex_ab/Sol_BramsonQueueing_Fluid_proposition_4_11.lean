-- Prove2me | solution 1 for BramsonQueueing.Fluid.proposition_4_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:28.94179+00:00
-- url     : https://prove2.me/submissions/b1dcb6fc-0ec5-408c-8b4f-40d20c77cc34

import Definitions.hex_d3.hex_fd.Def_BramsonQueueing_Fluid_FluidModel

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace BQ3_P11
open BramsonQueueing.Fluid

variable {K J : ℕ}

lemma pow_nonneg' (d : NetworkData K J) (n : ℕ) (k l : Fin K) :
    0 ≤ (d.routing.transpose ^ n) k l := by
  induction n generalizing k l with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (ih _ _)
      (by rw [Matrix.transpose_apply]; exact d.routing_nonneg _ _)

lemma Q_nonneg (d : NetworkData K J) (k l : Fin K) : 0 ≤ routingPotential d k l :=
  tsum_nonneg fun n => pow_nonneg' d n k l

lemma Q_eq (d : NetworkData K J) (k l : Fin K) :
    routingPotential d k l = (1 : Matrix (Fin K) (Fin K) ℝ) k l +
      ∑' n : ℕ, (d.routing.transpose ^ (n+1)) k l := by
  unfold routingPotential
  rw [(d.routing_open k l).tsum_eq_zero_add, pow_zero]

lemma Q_diag (d : NetworkData K J) (k : Fin K) : 1 ≤ routingPotential d k k := by
  rw [Q_eq, Matrix.one_apply_eq]
  have : 0 ≤ ∑' n : ℕ, (d.routing.transpose ^ (n+1)) k k :=
    tsum_nonneg fun n : ℕ => pow_nonneg' d (n+1) k k
  linarith

lemma Q_mul (d : NetworkData K J) (k l : Fin K) :
    ∑ m, routingPotential d k m * d.routing l m =
      routingPotential d k l - (1 : Matrix (Fin K) (Fin K) ℝ) k l := by
  have h1 : ∀ m, routingPotential d k m * d.routing l m =
      ∑' n : ℕ, (d.routing.transpose ^ n) k m * d.routing.transpose m l := by
    intro m; unfold routingPotential; rw [tsum_mul_right]; rfl
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum (fun m _ => (d.routing_open k m).mul_right _)]
  have h2 : ∀ n : ℕ, ∑ m, (d.routing.transpose ^ n) k m * d.routing.transpose m l =
      (d.routing.transpose ^ (n+1)) k l := by
    intro n; rw [pow_succ, Matrix.mul_apply]
  simp_rw [h2]
  rw [Q_eq]; ring

lemma Q_inv (d : NetworkData K J) (v : Fin K → ℝ) (k : Fin K) :
    ∑ l, routingPotential d k l * (v l - ∑ m, d.routing m l * v m) = v k := by
  have : ∑ l, routingPotential d k l * (∑ m, d.routing m l * v m) =
      ∑ m, (routingPotential d k m - (1 : Matrix (Fin K) (Fin K) ℝ) k m) * v m := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Q_mul d k m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e : ∀ l, routingPotential d k l * (v l - ∑ m, d.routing m l * v m) =
      routingPotential d k l * v l - routingPotential d k l * (∑ m, d.routing m l * v m) :=
    fun l => mul_sub _ _ _
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_sub_distrib, this]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  simp [Matrix.one_apply]

lemma key (d : NetworkData K J) (q : SixPath K J) (hq : BasicFluid d q) (t : ℝ≥0) (k : Fin K) :
    ∑ l, routingPotential d k l * (q.Z t l - q.Z 0 l) = totalArrival d k * t - q.D t k := by
  obtain ⟨_, hA, hZ, _, _, _, _⟩ := hq
  have e : ∀ l, routingPotential d k l * (q.Z t l - q.Z 0 l) =
      routingPotential d k l * d.alpha l * t -
        routingPotential d k l * (q.D t l - ∑ m, d.routing m l * q.D t m) := by
    intro l; rw [hZ t l, hA t l]; ring
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_sub_distrib, Q_inv, ← Finset.sum_mul]
  rfl

noncomputable def G (d : NetworkData K J) (j : Fin J) (z : Fin K → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => d.station k = j),
    d.meanService k * ∑ l, routingPotential d k l * z l

lemma G_sub (d : NetworkData K J) (j : Fin J) (z w : Fin K → ℝ) :
    G d j z - G d j w = ∑ k ∈ Finset.univ.filter (fun k => d.station k = j),
      d.meanService k * ∑ l, routingPotential d k l * (z l - w l) := by
  unfold G
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma star (d : NetworkData K J) (q : SixPath K J) (hq : BasicFluid d q) (t : ℝ≥0) (j : Fin J) :
    G d j (q.Z t) - G d j (q.Z 0) = (traffic d j - 1) * t + q.Y t j := by
  rw [G_sub]
  simp_rw [key d q hq t]
  have hT := hq.2.2.2.2.1 t j
  have hTD := hq.2.2.2.2.2.2
  unfold traffic
  have e : ∀ k, d.meanService k * (totalArrival d k * t - q.D t k) =
      (d.meanService k * totalArrival d k) * t - q.T t k := by
    intro k; rw [hTD t k]; ring
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

lemma G_zero (d : NetworkData K J) (j : Fin J) : G d j 0 = 0 := by simp [G]

lemma G_nonneg (d : NetworkData K J) (j : Fin J) (z : Fin K → ℝ) (hz : ∀ k, 0 ≤ z k) :
    0 ≤ G d j z :=
  Finset.sum_nonneg fun k _ => mul_nonneg (d.meanService_pos k).le
    (Finset.sum_nonneg fun l _ => mul_nonneg (Q_nonneg d k l) (hz l))

noncomputable def Cst (d : NetworkData K J) : ℝ :=
  ∑ k, ∑ l, d.meanService k * routingPotential d k l

lemma Cst_nonneg (d : NetworkData K J) : 0 ≤ Cst d :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (d.meanService_pos k).le (Q_nonneg d k l)

lemma Cst_pos (d : NetworkData K J) : 0 < Cst d := by
  let k0 : Fin K := ⟨0, d.classes_pos⟩
  have h1 : d.meanService k0 * routingPotential d k0 k0 ≤ ∑ l, d.meanService k0 * routingPotential d k0 l :=
    Finset.single_le_sum (f := fun l => d.meanService k0 * routingPotential d k0 l)
      (fun l _ => mul_nonneg (d.meanService_pos k0).le (Q_nonneg d k0 l)) (Finset.mem_univ k0)
  have h2 : ∑ l, d.meanService k0 * routingPotential d k0 l ≤ Cst d :=
    Finset.single_le_sum (f := fun k => ∑ l, d.meanService k * routingPotential d k l)
      (fun k _ => Finset.sum_nonneg fun l _ => mul_nonneg (d.meanService_pos k).le (Q_nonneg d k l))
      (Finset.mem_univ k0)
  have h3 : 0 < d.meanService k0 * routingPotential d k0 k0 :=
    mul_pos (d.meanService_pos k0) (lt_of_lt_of_le one_pos (Q_diag d k0))
  linarith

lemma mass_eq (z : Fin K → ℝ) (hz : ∀ k, 0 ≤ z k) : mass z = ∑ k, z k := by
  unfold mass; exact Finset.sum_congr rfl fun k _ => abs_of_nonneg (hz k)

lemma G_le (d : NetworkData K J) (j : Fin J) (z : Fin K → ℝ) (hz : ∀ k, 0 ≤ z k) :
    G d j z ≤ Cst d * mass z := by
  rw [mass_eq z hz]
  unfold G Cst
  have hs : ∀ k, 0 ≤ d.meanService k * ∑ l, routingPotential d k l * z l := fun k =>
    mul_nonneg (d.meanService_pos k).le
      (Finset.sum_nonneg fun l _ => mul_nonneg (Q_nonneg d k l) (hz l))
  calc _ ≤ ∑ k, d.meanService k * ∑ l, routingPotential d k l * z l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hs k)
    _ ≤ ∑ k, ∑ l, d.meanService k * routingPotential d k l * ∑ i, z i := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := z) (fun i _ => hz i) (Finset.mem_univ l))
          (mul_nonneg (d.meanService_pos k).le (Q_nonneg d k l))
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]

lemma G_ge (d : NetworkData K J) (z : Fin K → ℝ) (hz : ∀ k, 0 ≤ z k) (k : Fin K) :
    d.meanService k * z k ≤ G d (d.station k) z := by
  unfold G
  have hs : ∀ k', 0 ≤ d.meanService k' * ∑ l, routingPotential d k' l * z l := fun k' =>
    mul_nonneg (d.meanService_pos k').le
      (Finset.sum_nonneg fun l _ => mul_nonneg (Q_nonneg d k' l) (hz l))
  have h1 := Finset.single_le_sum (f := fun k' => d.meanService k' * ∑ l, routingPotential d k' l * z l)
    (s := Finset.univ.filter (fun k' => d.station k' = d.station k)) (a := k) (fun k' _ => hs k')
    (by simp)
  have h2 : z k ≤ ∑ l, routingPotential d k l * z l := by
    calc z k ≤ routingPotential d k k * z k := le_mul_of_one_le_left (hz k) (Q_diag d k)
      _ ≤ _ := Finset.single_le_sum (f := fun l => routingPotential d k l * z l)
          (fun l _ => mul_nonneg (Q_nonneg d k l) (hz l)) (Finset.mem_univ k)
  exact le_trans (mul_le_mul_of_nonneg_left h2 (d.meanService_pos k).le) h1

lemma Z_nonneg {d : NetworkData K J} {q : SixPath K J} (hq : BasicFluid d q) (t : ℝ≥0) :
    ∀ k, 0 ≤ q.Z t k := fun k => (hq.1.1 t k).2.2.2

lemma clause_b (d : NetworkData K J) (model : FluidModel d) :
    ∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, 0 < T ∧
      ∀ q, model.Solution q → mass (q.Z 0) ≤ B → ∀ t ≥ T, ∀ j,
        1 - traffic d j - ε ≤ q.Y t j / (t : ℝ) := by
  intro B hB ε hε
  refine ⟨Real.toNNReal (Cst d * B / ε + 1), by
    rw [Real.toNNReal_pos]; have := Cst_nonneg d; positivity, ?_⟩
  intro q hq hm t ht j
  have hT : Cst d * B / ε + 1 ≤ (t : ℝ) := by
    have := (Real.toNNReal_le_iff_le_coe).1 ht; exact this
  have hCB : 0 ≤ Cst d * B := mul_nonneg (Cst_nonneg d) hB
  have htpos : 0 < (t : ℝ) := by have : 0 ≤ Cst d * B / ε := by positivity
                                 linarith
  have hs := star d q hq.1 t j
  have h1 := G_nonneg d j (q.Z t) (Z_nonneg hq.1 t)
  have h2 := G_le d j (q.Z 0) (Z_nonneg hq.1 0)
  have h3 : Cst d * mass (q.Z 0) ≤ Cst d * B := mul_le_mul_of_nonneg_left hm (Cst_nonneg d)
  have h4 : Cst d * B ≤ ε * t := by
    have : Cst d * B / ε * ε = Cst d * B := div_mul_cancel₀ _ hε.ne'
    nlinarith
  rw [le_div_iff₀ htpos]
  nlinarith

lemma clause_c (d : NetworkData K J) (model : FluidModel d) :
    ∀ q, model.Solution q → q.Z 0 = 0 → ∀ (t : ℝ≥0) j,
      (1 - traffic d j) * (t : ℝ) ≤ q.Y t j := by
  intro q hq h0 t j
  have hs := star d q hq.1 t j
  have h1 := G_nonneg d j (q.Z t) (Z_nonneg hq.1 t)
  rw [h0, G_zero] at hs
  linarith

lemma sum_le_single_of_nonpos {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) (i : ι) (hi : i ∈ s)
    (h : ∀ j ∈ s, f j ≤ 0) : ∑ j ∈ s, f j ≤ f i := by
  rw [← Finset.add_sum_erase s f hi]
  have : ∑ j ∈ s.erase i, f j ≤ 0 :=
    Finset.sum_nonpos fun j hj => h j (Finset.mem_of_mem_erase hj)
  linarith

lemma clause_d (d : NetworkData K J) (model : FluidModel d) :
    (∃ q, model.Solution q ∧ ∃ t, ∀ k, q.Z t k < q.Z 0 k) → Subcritical d := by
  rintro ⟨q, hq, t, ht⟩ j
  obtain ⟨k, hk⟩ := d.station_surjective j
  have hs := star d q hq.1 t j
  rw [G_sub] at hs
  have hneg : ∀ k', d.meanService k' * ∑ l, routingPotential d k' l * (q.Z t l - q.Z 0 l) ≤
      d.meanService k' * (q.Z t k' - q.Z 0 k') := by
    intro k'
    refine mul_le_mul_of_nonneg_left ?_ (d.meanService_pos k').le
    calc ∑ l, routingPotential d k' l * (q.Z t l - q.Z 0 l)
        ≤ routingPotential d k' k' * (q.Z t k' - q.Z 0 k') :=
          sum_le_single_of_nonpos _ _ k' (Finset.mem_univ _) (fun l _ =>
            mul_nonpos_of_nonneg_of_nonpos (Q_nonneg d k' l) (sub_nonpos.2 (ht l).le))
      _ ≤ q.Z t k' - q.Z 0 k' := by
          have := Q_diag d k'; have := ht k'; nlinarith
  have hle := sum_le_single_of_nonpos (Finset.univ.filter (fun k => d.station k = j))
    (fun k' => d.meanService k' * ∑ l, routingPotential d k' l * (q.Z t l - q.Z 0 l)) k
    (by simp [hk]) (fun k' _ => le_trans (hneg k')
      (mul_nonpos_of_nonneg_of_nonpos (d.meanService_pos k').le (sub_nonpos.2 (ht k').le)))
  have hk' : d.meanService k * (q.Z t k - q.Z 0 k) < 0 :=
    mul_neg_of_pos_of_neg (d.meanService_pos k) (sub_neg.2 (ht k))
  have hY : 0 ≤ q.Y t j := (hq.1.1.2.1 t j).2
  have := hneg k
  have ht0 : (0 : ℝ) ≤ t := t.2
  by_contra hc
  push Not at hc
  have : 0 ≤ (traffic d j - 1) * t := mul_nonneg (by linarith) ht0
  linarith

lemma clause_e (d : NetworkData K J) (model : FluidModel d) :
    (∃ j, 1 < traffic d j) → ∃ ε : ℝ, 0 < ε ∧ ∀ q, model.Solution q →
      ∀ t : ℝ≥0, ε * (t : ℝ) ≤ mass (q.Z t) := by
  rintro ⟨j, hj⟩
  have hC := Cst_pos d
  refine ⟨(traffic d j - 1) / Cst d, div_pos (by linarith) hC, fun q hq t => ?_⟩
  have hs := star d q hq.1 t j
  have h1 := G_nonneg d j (q.Z 0) (Z_nonneg hq.1 0)
  have h2 := G_le d j (q.Z t) (Z_nonneg hq.1 t)
  have hY : 0 ≤ q.Y t j := (hq.1.1.2.1 t j).2
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  nlinarith

section stab
variable {d : NetworkData K J} {q : SixPath K J}

lemma T_inc (hq : BasicFluid d q) (k : Fin K) (s t : ℝ≥0) (hst : s ≤ t) :
    0 ≤ q.T t k - q.T s k ∧ q.T t k - q.T s k ≤ (t : ℝ) - s := by
  have hmono : ∀ k', q.T s k' ≤ q.T t k' := fun k' => (hq.1.2.2.1 k').2.2 hst
  refine ⟨sub_nonneg.2 (hmono k), ?_⟩
  set j := d.station k
  have e1 := hq.2.2.2.2.1 t j
  have e2 := hq.2.2.2.2.1 s j
  have hY : q.Y s j ≤ q.Y t j := hq.1.2.2.2 j hst
  have h1 : q.T t k - q.T s k ≤ ∑ k' ∈ Finset.univ.filter (fun k' => d.station k' = j),
      (q.T t k' - q.T s k') :=
    Finset.single_le_sum (f := fun k' => q.T t k' - q.T s k') (fun k' _ => sub_nonneg.2 (hmono k'))
      (by simp [j])
  rw [Finset.sum_sub_distrib] at h1
  linarith

lemma Y_inc (hq : BasicFluid d q) (j : Fin J) (s t : ℝ≥0) (hst : s ≤ t) :
    q.Y t j - q.Y s j ≤ (t : ℝ) - s := by
  have e1 := hq.2.2.2.2.1 t j
  have e2 := hq.2.2.2.2.1 s j
  have : ∑ k ∈ Finset.univ.filter (fun k => d.station k = j), q.T s k ≤
      ∑ k ∈ Finset.univ.filter (fun k => d.station k = j), q.T t k :=
    Finset.sum_le_sum fun k _ => (hq.1.2.2.1 k).2.2 hst
  linarith

lemma T_cont (hq : BasicFluid d q) (k : Fin K) : Continuous fun t => q.T t k := by
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨ε, hε, fun a hab => ?_⟩
  rw [Real.dist_eq]; rw [NNReal.dist_eq] at hab
  rcases le_total a b with h | h
  · have := T_inc hq k a b h
    rw [abs_sub_comm, abs_of_nonneg this.1]
    rw [abs_sub_comm, abs_of_nonneg (by have : (a:ℝ) ≤ b := h; linarith)] at hab
    linarith
  · have := T_inc hq k b a h
    rw [abs_of_nonneg this.1]
    rw [abs_of_nonneg (by have : (b:ℝ) ≤ a := h; linarith)] at hab
    linarith

lemma D_cont (hq : BasicFluid d q) (k : Fin K) : Continuous fun t => q.D t k := by
  have : (fun t => q.D t k) = fun t => q.T t k / d.meanService k := by
    funext t; rw [hq.2.2.2.2.2.2 t k]; field_simp [(d.meanService_pos k).ne']
  rw [this]; exact (T_cont hq k).div_const _

lemma Z_cont (hq : BasicFluid d q) (k : Fin K) : Continuous fun t => q.Z t k := by
  have : (fun t => q.Z t k) = fun t : ℝ≥0 => q.Z 0 k + (d.alpha k * (t : ℝ) +
      ∑ l, d.routing l k * q.D t l) - q.D t k := by
    funext t; rw [hq.2.2.1 t k, hq.2.1 t k]
  rw [this]
  exact (continuous_const.add ((continuous_const.mul NNReal.continuous_coe).add
    (continuous_finsetSum _ fun l _ => continuous_const.mul (D_cont hq l)))).sub (D_cont hq k)

lemma W_eq (hq : BasicFluid d q) (t : ℝ≥0) (j : Fin J) :
    q.W t j = ∑ k ∈ Finset.univ.filter (fun k => d.station k = j), d.meanService k * q.Z t k := by
  rw [hq.2.2.2.1 t j, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hq.2.2.1 t k, hq.2.2.2.2.2.2 t k]; ring

noncomputable def Phi (d : NetworkData K J) (z : Fin K → ℝ) : ℝ := ∑ j, G d j z

lemma Phi_cont (hq : BasicFluid d q) : Continuous fun t => Phi d (q.Z t) := by
  unfold Phi G
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    continuous_const.mul (continuous_finsetSum _ fun l _ => continuous_const.mul (Z_cont hq l))

lemma Phi_pos (z : Fin K → ℝ) (hz : ∀ k, 0 ≤ z k) (hne : z ≠ 0) : 0 < Phi d z := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  have hzk : 0 < z k := lt_of_le_of_ne (hz k) (Ne.symm hk)
  have h1 := G_ge d z hz k
  have h2 : G d (d.station k) z ≤ Phi d z :=
    Finset.single_le_sum (f := fun j => G d j z) (fun j _ => G_nonneg d j z hz) (Finset.mem_univ _)
  have := mul_pos (d.meanService_pos k) hzk
  linarith

lemma Phi_le (z : Fin K → ℝ) (hz : ∀ k, 0 ≤ z k) : Phi d z ≤ J * Cst d * mass z := by
  unfold Phi
  calc ∑ j, G d j z ≤ ∑ _j : Fin J, Cst d * mass z := Finset.sum_le_sum fun j _ => G_le d j z hz
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

lemma Phi_diff (hq : BasicFluid d q) (x y : ℝ≥0) :
    Phi d (q.Z y) - Phi d (q.Z x) =
      ∑ j, ((traffic d j - 1) * ((y : ℝ) - x) + (q.Y y j - q.Y x j)) := by
  unfold Phi
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := star d q hq y j
  have h2 := star d q hq x j
  linarith

lemma local_dec (hq : BasicFluid d q) (x : ℝ≥0) (hx : q.Z x ≠ 0) :
    ∃ u ∈ Ioi x, ∀ y ∈ Ioo x u, Phi d (q.Z y) + (1 - ∑ j, traffic d j) * y ≤
      Phi d (q.Z x) + (1 - ∑ j, traffic d j) * x := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  have hzk : 0 < q.Z x k := lt_of_le_of_ne (Z_nonneg hq x k) (Ne.symm hk)
  set j0 := d.station k
  have hWc : Continuous fun t => q.W t j0 := by
    have : (fun t => q.W t j0) = fun t => ∑ k ∈ Finset.univ.filter (fun k => d.station k = j0),
        d.meanService k * q.Z t k := funext fun t => W_eq hq t j0
    rw [this]; exact continuous_finsetSum _ fun k _ => continuous_const.mul (Z_cont hq k)
  have hWx : 0 < q.W x j0 := by
    rw [W_eq hq x j0]
    have := Finset.single_le_sum (f := fun k' => d.meanService k' * q.Z x k')
      (s := Finset.univ.filter (fun k' => d.station k' = j0))
      (fun k' _ => mul_nonneg (d.meanService_pos k').le (Z_nonneg hq x k')) (a := k) (by simp [j0])
    have := mul_pos (d.meanService_pos k) hzk
    linarith
  have hV : {t | 0 < q.W t j0} ∈ 𝓝[>] x :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hWc).mem_nhds hWx)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV
  refine ⟨u, hu, fun y hy => ?_⟩
  have hxy : x ≤ y := hy.1.le
  have hflat : q.Y y j0 ≤ q.Y x j0 := by
    by_contra hc
    push Not at hc
    obtain ⟨w, hw, hw0⟩ := hq.2.2.2.2.2.1 j0 x y hxy hc
    have : 0 < q.W w j0 := by
      rcases eq_or_lt_of_le hw.1 with h | h
      · rw [← h]; exact hWx
      · exact hsub ⟨h, lt_of_le_of_lt hw.2 hy.2⟩
    linarith
  have hd := Phi_diff hq x y
  rw [Finset.sum_add_distrib] at hd
  have hY : ∑ j, (q.Y y j - q.Y x j) ≤ ∑ _j : Fin J, ((y : ℝ) - x) - ((y : ℝ) - x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ (fun _ => (y : ℝ) - x) (Finset.mem_univ j0)]
    have : ∑ j ∈ Finset.univ.erase j0, (q.Y y j - q.Y x j) ≤
        ∑ j ∈ Finset.univ.erase j0, ((y : ℝ) - x) :=
      Finset.sum_le_sum fun j _ => Y_inc hq j x y hxy
    linarith
  have hc : ∑ _j : Fin J, ((y : ℝ) - x) = J * ((y : ℝ) - x) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ht : ∑ j, (traffic d j - 1) * ((y : ℝ) - x) =
      (∑ j, traffic d j) * ((y : ℝ) - x) - J * ((y : ℝ) - x) := by
    simp_rw [sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hc]
  linarith

lemma interval_dec (hq : BasicFluid d q) (a b : ℝ≥0) (hab : a ≤ b)
    (h : ∀ x ∈ Ico a b, q.Z x ≠ 0) :
    Phi d (q.Z b) + (1 - ∑ j, traffic d j) * b ≤ Phi d (q.Z a) + (1 - ∑ j, traffic d j) * a := by
  set f : ℝ≥0 → ℝ := fun t => Phi d (q.Z t) + (1 - ∑ j, traffic d j) * t with hf
  have hfc : Continuous f :=
    (Phi_cont hq).add (continuous_const.mul NNReal.continuous_coe)
  have key := IsClosed.Icc_subset_of_forall_mem_nhdsWithin (a := a) (b := b) (s := {t | f t ≤ f a})
    ((isClosed_le hfc continuous_const).inter isClosed_Icc) (by simp)
    (fun x hx => by
      obtain ⟨u, hu, hloc⟩ := local_dec hq x (h x hx.2)
      filter_upwards [Ioo_mem_nhdsGT hu] with y hy
      exact le_trans (hloc y hy) hx.1)
  exact key ⟨hab, le_rfl⟩

lemma clause_a (model : FluidModel d) (hρ : (∑ j, traffic d j) < 1) : model.Stable := by
  set ε := 1 - ∑ j, traffic d j with hε
  have hεpos : 0 < ε := by linarith
  have hJ : (0 : ℝ) < J := by exact_mod_cast d.stations_pos
  have hC := Cst_pos d
  refine ⟨J * Cst d / ε, by positivity, fun q hq t ht => ?_⟩
  have hq1 := hq.1
  have hmass0 : 0 ≤ mass (q.Z 0) := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hP0 := Phi_le (d := d) (q.Z 0) (Z_nonneg hq1 0)
  have hNm : J * Cst d * mass (q.Z 0) ≤ ε * t := by
    have : J * Cst d / ε * ε = J * Cst d := div_mul_cancel₀ _ hεpos.ne'
    nlinarith
  by_contra hne
  have hPt := Phi_pos (d := d) (q.Z t) (Z_nonneg hq1 t) hne
  by_cases hS : ∃ u ≤ t, q.Z u = 0
  · set S0 := {u : ℝ≥0 | u ≤ t ∧ q.Z u = 0}
    have hcl : IsClosed S0 :=
      (isClosed_le continuous_id continuous_const).inter
        (isClosed_eq (continuous_pi fun k => Z_cont hq1 k) continuous_const)
    have hbdd : BddAbove S0 := ⟨t, fun u hu => hu.1⟩
    obtain ⟨u0, hu0⟩ := hS
    have hne' : S0.Nonempty := ⟨u0, hu0⟩
    have hs : sSup S0 ∈ S0 := hcl.csSup_mem hne' hbdd
    set s := sSup S0
    have hst : s < t := lt_of_le_of_ne hs.1 (fun h => hne (h ▸ hs.2))
    set f : ℝ≥0 → ℝ := fun t => Phi d (q.Z t) + ε * t with hf
    have hfc : Continuous f :=
      (Phi_cont hq1).add (continuous_const.mul NNReal.continuous_coe)
    have hev : ∀ᶠ s' in 𝓝[>] s, f t ≤ f s' := by
      filter_upwards [Ioo_mem_nhdsGT hst] with s' hs'
      exact interval_dec hq1 s' t hs'.2.le (fun x hx h0 => by
        have : x ≤ s := le_csSup hbdd ⟨le_trans hx.2.le le_rfl, h0⟩
        exact absurd (lt_of_lt_of_le hs'.1 hx.1) (not_lt.2 this))
    have hlim : Tendsto f (𝓝[>] s) (𝓝 (f s)) :=
      hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hfs := ge_of_tendsto hlim hev
    simp only [hf] at hfs
    rw [hs.2] at hfs
    have h0 : Phi d (0 : Fin K → ℝ) = 0 := by simp [Phi, G_zero]
    rw [h0] at hfs
    have : (s : ℝ) < t := hst
    nlinarith
  · push Not at hS
    have := interval_dec hq1 0 t bot_le (fun x hx => hS x hx.2.le)
    simp only [NNReal.coe_zero, mul_zero, add_zero] at this
    linarith

end stab

end BQ3_P11

theorem solution {K J : ℕ} (d : BramsonQueueing.Fluid.NetworkData K J)
    (model : BramsonQueueing.Fluid.FluidModel d) :
    ((∑ j, BramsonQueueing.Fluid.traffic d j) < 1 → model.Stable) ∧
    (∀ B : ℝ, 0 ≤ B → ∀ ε : ℝ, 0 < ε → ∃ T : ℝ≥0, 0 < T ∧
      ∀ q, model.Solution q → BramsonQueueing.Fluid.mass (q.Z 0) ≤ B → ∀ t ≥ T, ∀ j,
        1 - BramsonQueueing.Fluid.traffic d j - ε ≤ q.Y t j / (t : ℝ)) ∧
    (∀ q, model.Solution q → q.Z 0 = 0 → ∀ (t : ℝ≥0) j,
      (1 - BramsonQueueing.Fluid.traffic d j) * (t : ℝ) ≤ q.Y t j) ∧
    ((∃ q, model.Solution q ∧ ∃ t, ∀ k, q.Z t k < q.Z 0 k) → BramsonQueueing.Fluid.Subcritical d) ∧
    ((∃ j, 1 < BramsonQueueing.Fluid.traffic d j) → ∃ ε : ℝ, 0 < ε ∧ ∀ q, model.Solution q →
      ∀ t : ℝ≥0, ε * (t : ℝ) ≤ BramsonQueueing.Fluid.mass (q.Z t)) :=
  ⟨BQ3_P11.clause_a model, BQ3_P11.clause_b d model, BQ3_P11.clause_c d model,
    BQ3_P11.clause_d d model, BQ3_P11.clause_e d model⟩
