-- Prove2me | solution 1 for PerishableInventory.fixed_target_optimal_cases
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:46.825252+00:00
-- url     : https://prove2.me/submissions/31a0a06a-ca61-4550-bdf6-01fbaeec5e11

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! `fixed_target_optimal_cases`. A fixed target `s` with `W(s) = 0` and `g(s) = B` costs `B`,
the lower bound of `newsvendor_lower_bound`, so it is optimal. This covers `w = 0` (target `z*`),
`z* = 0` (target `0`, all window surpluses are `≤ 0`) and `E(z* - Z)⁺ = 0` (then every window
sum is a.s. at least `z*`, since all windows have the law of the first). For `m = 1`, the
period cost with costs `(h, p, w)` equals the period cost with `(h + w, p, 0)` whenever demand
is nonnegative, so the problem is a newsvendor problem with overage cost `h + w`. -/

/-! ## Demand environments -/

lemma ra_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

lemma ra_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (ra_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

theorem ra_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MeasurableSet[F n] {ω | ∀ i < n, D i ω ∈ A i} ∧
      P {ω | ∀ i < n, D i ω ∈ A i} = ∏ i ∈ Finset.range n, μ (A i) := by
  induction n with
  | zero =>
    have e : {ω : Ω | ∀ i < 0, D i ω ∈ A i} = Set.univ := by
      ext ω; simp
    rw [e]
    exact ⟨MeasurableSet.univ, by simp⟩
  | succ n ih =>
    have hset : {ω | ∀ i < n + 1, D i ω ∈ A i} = D n ⁻¹' A n ∩ {ω | ∀ i < n, D i ω ∈ A i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hω
        exact ⟨hω n (by omega), fun i hi => hω i (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h2 i hi
        · exact h1
    rw [hset]
    refine ⟨(hDF n (hA n)).inter (hFmono (Nat.le_succ n) _ ih.1), ?_⟩
    have hDm : Measurable (D n) := (hDF n).mono (hFle (n + 1)) le_rfl
    have hc : MeasurableSet[MeasurableSpace.comap (D n) inferInstance] (D n ⁻¹' A n) :=
      ⟨A n, hA n, rfl⟩
    rw [(Indep_iff _ _ _).1 (hind n) _ _ hc ih.1, ih.2, Finset.prod_range_succ,
      ← Measure.map_apply hDm (hA n), hlaw n, mul_comm]

theorem ra_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (L : ℕ) :
    P.map (fun ω (i : Fin L) => D i ω) = Measure.pi (fun _ : Fin L => μ) := by
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hV : Measurable (fun ω (i : Fin L) => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs)]
  set A : ℕ → Set ℝ := fun i => if h : i < L then s ⟨i, h⟩ else Set.univ with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hA_def]
    split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : (fun ω (i : Fin L) => D i ω) ⁻¹' Set.univ.pi s = {ω | ∀ i < L, D i ω ∈ A i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω i hi
      rw [dif_pos hi]
      exact hω ⟨i, hi⟩
    · intro hω i
      have := hω i i.isLt
      rwa [dif_pos i.isLt] at this
  rw [hpre, (ra_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

/-- The demands `D_k, ..., D_{k+L-1}` have law `μ^L` in every environment. -/
lemma ra_law_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k L : ℕ) :
    S.P.map (fun ω (j : Fin L) => S.D (k + j) ω) = Measure.pi (fun _ : Fin L => μ) :=
  ra_law_pi S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n)) L

/-- Every window sum has the law of the first one. -/
lemma ra_window_law {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (m k : ℕ)
    (A : Set ℝ) (hA : MeasurableSet A) :
    S.P {ω | ∑ j ∈ Finset.range m, S.D (k + j) ω ∈ A} =
      S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ∈ A} := by
  have hf : Measurable (fun x : Fin m → ℝ => ∑ j, x j) :=
    Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
  have key : ∀ k', S.P {ω | ∑ j ∈ Finset.range m, S.D (k' + j) ω ∈ A} =
      Measure.pi (fun _ : Fin m => μ) ((fun x : Fin m → ℝ => ∑ j, x j) ⁻¹' A) := by
    intro k'
    have hV : Measurable (fun ω (j : Fin m) => S.D (k' + j) ω) :=
      measurable_pi_lambda _ (fun j => ra_D_meas S _)
    rw [← ra_law_block S k' m, Measure.map_apply hV (hf hA)]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Fin.sum_univ_eq_sum_range (fun j => S.D (k' + j) ω) m]
  rw [key k]
  have h0 := key 0
  simp only [zero_add] at h0
  exact h0.symm

/-- `(y - Z)⁺` is integrable when `Z ≥ 0` almost surely. -/
lemma ra_int_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) (y : ℝ) :
    Integrable (fun ω => max 0 (y - Z ω)) P := by
  refine Integrable.of_bound (measurable_const.max (measurable_const.sub hZ)).aestronglyMeasurable
    |y| ?_
  filter_upwards [hZ0] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (by linarith [le_abs_self y])

lemma ra_opt_le_const {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w c : ℝ) :
    optCost μ m h p w ≤ avgCost S m h p w (fun _ _ => c) :=
  iInf₂_le (f := fun (S' : DemandEnv μ) (π : Policy S') => avgCost S' m h p w π.y) S
    ⟨fun _ _ => c, fun _ => measurable_const⟩

/-! ## Packing facts -/

lemma ra_pk_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    0 ≤ packing m n d y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

lemma ra_pk_nonpos (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ)
    (hsur : ∀ i, windowSurplus m d y i ≤ 0) (n : ℕ) : packing m n d y ≤ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact max_le (ih (n - 1) (by omega))
        (by linarith [ih (n - m) (by omega), hsur (n - m)])

/-- A fixed target whose window surpluses are a.s. nonpositive never expires: its cost is `g`. -/
lemma ra_avg_noexp {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hsur : ∀ᵐ ω ∂S.P, ∀ i, σ ≤ ∑ j ∈ Finset.range m, S.D (i + j) ω) :
    avgCost S m h p w (fun _ _ => σ) = ENNReal.ofReal (mismatch μ h p σ) := by
  obtain ⟨W, hT, hC⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S σ hσ
  have h0 : ∀ n : ℕ, (∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P) / n = 0 := by
    intro n
    have : ∫ ω, packing m n (fun k => S.D k ω) (fun _ => σ) ∂S.P = 0 := by
      have e : (fun ω => packing m n (fun k => S.D k ω) (fun _ => σ)) =ᵐ[S.P] fun _ => 0 := by
        filter_upwards [hsur] with ω hω
        refine le_antisymm (ra_pk_nonpos m hm _ _ (fun i => ?_) n) (ra_pk_nonneg m hm _ _ n)
        simp only [windowSurplus]
        linarith [hω i]
      rw [integral_congr_ae e]; simp
    rw [this, zero_div]
  simp only [h0] at hT
  have hW : W = 0 := tendsto_nhds_unique hT tendsto_const_nhds
  rw [hC, hW, mul_zero, add_zero]

/-! ## Shelf life one -/

lemma ra_preInv_one (d y : ℕ → ℝ) (t : ℕ) : preInv 1 d y t = fun _ => 0 := by
  cases t with
  | zero => rfl
  | succ t => funext k; simp [preInv, ageStock]

lemma ra_postInv_one (d y : ℕ → ℝ) (t : ℕ) : postInv 1 d y t 0 = max 0 (y t) := by
  simp [postInv, postOrder, ra_preInv_one]

lemma ra_stock_one (d y : ℕ → ℝ) (t : ℕ) : stockAfterOrder 1 d y t = max 0 (y t) := by
  simp [stockAfterOrder, ra_postInv_one]

lemma ra_expiry_one (d y : ℕ → ℝ) (t : ℕ) (hd : 0 ≤ d t) :
    expiry 1 d y t = max 0 (max 0 (y t) - d t) := by
  simp only [expiry, leftover, zero_add, Finset.sum_range_one, ra_postInv_one]
  exact min_eq_right (max_le (le_max_left _ _) (by linarith [le_max_left 0 (y t)]))

lemma ra_cost_one (h p w : ℝ) (d y : ℕ → ℝ) (t : ℕ) (hd : 0 ≤ d t) :
    periodCost 1 h p w d y t = periodCost 1 (h + w) p 0 d y t := by
  simp only [periodCost, ra_stock_one, ra_expiry_one d y t hd]
  ring

lemma ra_avg_one {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) (h p w : ℝ)
    (y : ℕ → S.Ω → ℝ) :
    avgCost S 1 h p w y = avgCost S 1 (h + w) p 0 y := by
  unfold avgCost
  congr 1
  funext n
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ra_demand_nonneg hμ S] with ω hω
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [ra_cost_one h p w _ _ t (hω t)]

lemma ra_opt_one {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (h p w : ℝ) :
    optCost μ 1 h p w = optCost μ 1 (h + w) p 0 := by
  unfold optCost
  exact iInf_congr (fun S => iInf_congr (fun π => ra_avg_one hμ S h p w π.y))

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) :
    (w = 0 → avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w) ∧
    (nvTarget μ h p = 0 → avgCost S m h p w (fun _ _ => 0) = optCost μ m h p w) ∧
    (w * ∫ ω, max 0 (nvTarget μ h p - ∑ j ∈ Finset.range m, S.D j ω) ∂S.P = 0 →
      avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w) ∧
    (m = 1 → avgCost S m h p w (fun _ _ => nvTarget μ (h + w) p) = optCost μ m h p w ∧
      optCost μ m h p w = ENNReal.ofReal (nvCost μ (h + w) p)) := by
  have hz0 : 0 ≤ nvTarget μ h p := Real.sInf_nonneg (fun y hy => hy.1)
  have hB := newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw
  have key : ∀ c, avgCost S m h p w (fun _ _ => c) = ENNReal.ofReal (nvCost μ h p) →
      avgCost S m h p w (fun _ _ => c) = optCost μ m h p w := by
    intro c hc
    refine le_antisymm ?_ (ra_opt_le_const S m h p w c)
    rw [hc]; exact hB
  have hD := ra_demand_nonneg hμ S
  have hw0case : w = 0 →
      avgCost S m h p w (fun _ _ => nvTarget μ h p) = optCost μ m h p w := by
    intro hw0
    apply key
    obtain ⟨W, -, hC⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S _ hz0
    rw [hC, hw0, zero_mul, add_zero]
    rfl
  refine ⟨hw0case, ?_, ?_, ?_⟩
  · intro hz00
    apply key
    rw [ra_avg_noexp hμ hint m hm h p w hh hp hw S 0 le_rfl ?_]
    · have e : nvCost μ h p = mismatch μ h p 0 := by
        unfold nvCost; rw [hz00]
      rw [e]
    · filter_upwards [hD] with ω hω i
      exact Finset.sum_nonneg (fun j _ => hω (i + j))
  · intro hwE
    rcases mul_eq_zero.1 hwE with hw0 | hE
    · exact hw0case hw0
    · apply key
      have hZm : Measurable (fun ω => ∑ j ∈ Finset.range m, S.D j ω) :=
        Finset.measurable_sum _ (fun j _ => ra_D_meas S j)
      have hZ0 : ∀ᵐ ω ∂S.P, 0 ≤ ∑ j ∈ Finset.range m, S.D j ω := by
        filter_upwards [hD] with ω hω
        exact Finset.sum_nonneg (fun j _ => hω j)
      have hint2 := ra_int_pos S.P _ hZm hZ0 (nvTarget μ h p)
      have hae := (integral_eq_zero_iff_of_nonneg (fun ω => le_max_left _ _) hint2).1 hE
      have hge : ∀ᵐ ω ∂S.P, nvTarget μ h p ≤ ∑ j ∈ Finset.range m, S.D j ω := by
        filter_upwards [hae] with ω hω
        have h1 : max 0 (nvTarget μ h p - ∑ j ∈ Finset.range m, S.D j ω) = 0 := hω
        have h2 := max_eq_left_iff.1 h1
        linarith
      have hP0 : S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ∈ Set.Iio (nvTarget μ h p)} = 0 := by
        rw [ae_iff] at hge
        convert hge using 2
        ext ω
        simp
      have hall : ∀ᵐ ω ∂S.P, ∀ i, nvTarget μ h p ≤ ∑ j ∈ Finset.range m, S.D (i + j) ω := by
        rw [ae_all_iff]
        intro i
        rw [ae_iff]
        have := ra_window_law S m i (Set.Iio (nvTarget μ h p)) measurableSet_Iio
        rw [hP0] at this
        convert this using 2
        ext ω
        simp
      rw [ra_avg_noexp hμ hint m hm h p w hh hp hw S _ hz0 hall]
      rfl
  · intro hm1
    subst hm1
    have hhw : 0 < h + w := by linarith
    have hz'0 : 0 ≤ nvTarget μ (h + w) p := Real.sInf_nonneg (fun y hy => hy.1)
    have hB' := newsvendor_lower_bound μ hμ hint 1 le_rfl (h + w) p 0 hhw hp le_rfl
    obtain ⟨W, -, hC⟩ :=
      base_stock_average_cost μ hμ hint 1 le_rfl (h + w) p 0 hhw hp le_rfl S _ hz'0
    rw [zero_mul, add_zero] at hC
    have hopt1 := ra_opt_one hμ h p w
    have havg := ra_avg_one hμ S h p w (fun _ _ => nvTarget μ (h + w) p)
    have hle := ra_opt_le_const S 1 h p w (nvTarget μ (h + w) p)
    have e1 : avgCost S 1 h p w (fun _ _ => nvTarget μ (h + w) p) =
        ENNReal.ofReal (nvCost μ (h + w) p) := by
      rw [havg, hC]
      rfl
    have e2 : optCost μ 1 h p w = ENNReal.ofReal (nvCost μ (h + w) p) := by
      refine le_antisymm (hle.trans e1.le) ?_
      rw [hopt1]; exact hB'
    exact ⟨e1.trans e2.symm, e2⟩
