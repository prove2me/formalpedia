-- Prove2me | solution 1 for PerishableInventory.fixed_block_guarantee_root
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:51:25.691824+00:00
-- url     : https://prove2.me/submissions/e673fc87-8594-4b31-af06-cb4ceb343606

import Mathlib
import Definitions.hex_72.hex_da.Def_perishable_inventory_calibration
import Theorems.hex_d4.hex_8b.Thm_PerishableInventory_fixed_block_guarantee
import Theorems.hex_5c.hex_c8.Thm_PerishableInventory_time_average_expiry_charge
import Theorems.hex_db.hex_dc.Thm_PerishableInventory_distribution_saving_bound
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Sketch for `fixed_block_guarantee_root` (eq. (8)) that avoids stationary policies and
Lemma 1. The first bound is the first conjunct of the PROVED item `fixed_block_guarantee`. For
the second, fix any environment `S'` and policy `π`, and `n ≥ 1`. The child
`time_average_expiry_charge` (Lemma 2 averaged over the block starts `j < n`) bounds the charge
of the time-averaged stock law `ν_n = n⁻¹ ∑_{u<n} law(Y_u)` by `(L / k) V_n + e_n`, with
`V_n = n⁻¹ ∑_{u<n+L} E E_u` and `e_n = L H(z*) / n`. The child `distribution_saving_bound`
(Steps 2 to 4 of the proof of Theorem 1 for a stock distribution) then gives
`n ((1 - x) Δ + B) ≤ ∑_{u<n} E g(Y_u) + w ∑_{u<n+L} E E_u + w k H(z*)`, and
`E g(Y_u) = E [h (Y_u - D_u)⁺ + p (D_u - Y_u)⁺]` because `D_u` is independent of `𝓕_u`. So the
cost of the first `n + L` periods is at least `n ((1 - x) Δ + B) - w k H(z*)`; dividing by
`n + L` and letting `n → ∞` bounds the average cost, and hence `C*`, from below. -/

/-! ## The one-period cost `g` -/

/-- The integrand of `g` is integrable. -/
lemma fbga_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p s : ℝ) :
    Integrable (fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)) μ := by
  have h1 : Integrable (fun x : ℝ => max 0 (s - x)) μ := by
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have h2 : Integrable (fun x : ℝ => max 0 (x - s)) μ := by
    have := (hint.sub (integrable_const s)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  exact (h1.const_mul h).add (h2.const_mul p)

/-- `|a⁺ - b⁺| ≤ |a - b|`. -/
lemma fbga_max0_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

/-- `g` is Lipschitz with constant `h + p`. -/
lemma fbga_mis_lip (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s t : ℝ) :
    |mismatch μ h p s - mismatch μ h p t| ≤ (h + p) * |s - t| := by
  unfold mismatch
  rw [← integral_sub (fbga_int_mis μ hint h p s) (fbga_int_mis μ hint h p t)]
  have hb : ∀ x : ℝ, |h * max 0 (s - x) + p * max 0 (x - s)
      - (h * max 0 (t - x) + p * max 0 (x - t))| ≤ (h + p) * |s - t| := by
    intro x
    have k1 := fbga_max0_lip (s - x) (t - x)
    have k2 := fbga_max0_lip (x - s) (x - t)
    have e1 : (s - x) - (t - x) = s - t := by ring
    have e2 : (x - s) - (x - t) = -(s - t) := by ring
    rw [e1] at k1
    rw [e2, abs_neg] at k2
    have e3 : h * max 0 (s - x) + p * max 0 (x - s) - (h * max 0 (t - x) + p * max 0 (x - t)) =
        h * (max 0 (s - x) - max 0 (t - x)) + p * (max 0 (x - s) - max 0 (x - t)) := by ring
    rw [e3]
    calc _ ≤ |h * (max 0 (s - x) - max 0 (t - x))| + |p * (max 0 (x - s) - max 0 (x - t))| :=
          abs_add_le _ _
      _ = h * |max 0 (s - x) - max 0 (t - x)| + p * |max 0 (x - s) - max 0 (x - t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hp]
      _ ≤ h * |s - t| + p * |s - t| := by gcongr
      _ = (h + p) * |s - t| := by ring
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := (h + p) * |s - t|)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.norm_eq_abs] at this
  simpa using this
lemma fbga_mis_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) : Continuous (fun s => mismatch μ h p s) :=
  (LipschitzWith.of_dist_le' (K := h + p) (fun s t => by
    simpa only [Real.dist_eq] using fbga_mis_lip μ hint h p hh hp s t)).continuous

/-! ## Packing values -/

theorem fbga_packing_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    0 ≤ packing m n d y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

theorem fbga_packing_zero_nonpos (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (n : ℕ) : packing m n d (fun _ => 0) ≤ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 _ n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 _ n hn]
      refine max_le (ih (n - 1) (by omega)) ?_
      have hW : windowSurplus m d (fun _ => 0) (n - m) ≤ 0 := by
        unfold windowSurplus
        have : 0 ≤ ∑ j ∈ Finset.range m, d (n - m + j) := Finset.sum_nonneg (fun j _ => hd _)
        linarith
      have hP := ih (n - m) (by omega)
      linarith

theorem fbga_packing_lip (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
    |packing m n d (fun _ => s) - packing m n d (fun _ => t)| ≤ n * |s - t| := by
  obtain ⟨h0, h1, -⟩ := packing_recursion m hm d
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · rw [h0 _ n hn, h0 _ n hn, sub_self, abs_zero]; positivity
    · rw [h1 _ n hn, h1 _ n hn]
      have ha := ih (n - 1) (by omega)
      have hb := ih (n - m) (by omega)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hc1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hc2 : ((n - m : ℕ) : ℝ) + 1 ≤ n := by rw [Nat.cast_sub hn]; linarith
      have habs := abs_nonneg (s - t)
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · nlinarith
      · simp only [windowSurplus]
        rw [abs_le] at hb ⊢
        have h3 := neg_abs_le (s - t)
        have h4 := le_abs_self (s - t)
        have h5 : ((n - m : ℕ) : ℝ) * |s - t| + |s - t| ≤ n * |s - t| := by nlinarith
        constructor <;> linarith [hb.1, hb.2]

theorem fbga_packing_meas {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (hD : ∀ k, Measurable (D k)) (s : ℝ) (n : ℕ) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => s)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => s)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => s))
            (packing m (n - m) (fun k => D k ω) (fun _ => s) +
              (s - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      exact (ih _ (by omega)).max ((ih _ (by omega)).add
        (measurable_const.sub (Finset.measurable_sum _ (fun j _ => hD _))))

/-- `u ↦ P_n(u)` is nondecreasing. -/
theorem fbga_packing_mono (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (n : ℕ) :
    Monotone (fun u : ℝ => packing m n d (fun _ => u)) := by
  have hc := ((packing_recursion m hm d).2.2 n).2
  intro x y hxy
  exact hc (fun _ => hxy)

/-- `P_n` only depends on the first `n` demands. -/
theorem fbga_packing_congr (m n : ℕ) (d d' y : ℕ → ℝ) (hd : ∀ k < n, d k = d' k) :
    packing m n d y = packing m n d' y := by
  have hW : ∀ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m d y i = ∑ i ∈ J, windowSurplus m d' y i := by
    intro J hJ
    refine Finset.sum_congr rfl (fun i hi => ?_)
    unfold windowSurplus
    congr 1
    refine Finset.sum_congr rfl (fun j hj => hd _ ?_)
    have h1 := hJ.1 i hi
    have h2 := Finset.mem_range.1 hj
    omega
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, hW J hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (hW J hJ).symm⟩

/-! ## The demand blocks are i.i.d. with law `μ` in both spaces -/

theorem fbga_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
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

theorem fbga_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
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
  rw [hpre, (fbga_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

theorem fbga_E_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (s : ℝ) :
    ∫ ω, packing m L (fun k => D k ω) (fun _ => s) ∂P =
      ∫ x, packing m L (fun k => if h : k < L then x ⟨k, h⟩ else 0) (fun _ => s)
        ∂(Measure.pi (fun _ : Fin L => μ)) := by
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hV : Measurable (fun ω (i : Fin L) => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  have hFm : Measurable (fun x : Fin L → ℝ =>
      packing m L (fun k => if h : k < L then x ⟨k, h⟩ else 0) (fun _ => s)) :=
    fbga_packing_meas m hm (fun k (x : Fin L → ℝ) => if h : k < L then x ⟨k, h⟩ else 0)
      (fun k => by
        by_cases hk : k < L
        · simp only [hk, dite_true]; exact measurable_pi_apply _
        · simp only [hk, dite_false]; exact measurable_const) s L
  rw [← fbga_law_pi P μ F hFmono D hDF hFle hind hlaw L,
    integral_map hV.aemeasurable hFm.aestronglyMeasurable]
  congr 1
  funext ω
  apply fbga_packing_congr
  intro k hk
  rw [dif_pos hk]

theorem fbga_int_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : ℝ → Ω → ℝ)
    (hI : ∀ u, Integrable (F u) P) (hc : ∀ ω, Monotone (fun u => F u ω))
    (k : ℝ) (hk : 0 < k) :
    Monotone (fun u => (∫ ω, F u ω ∂P) / k) := by
  intro x y hxy
  exact div_le_div_of_nonneg_right (integral_mono (hI x) (hI y) (fun ω => hc ω hxy)) hk.le

/-! ## Pathwise FIFO facts for the dynamics from an empty store -/

/-- Every bucket of the pre-order stock is nonnegative. -/
lemma fbga_preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    simp only [preInv, ageStock]
    split_ifs
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih _) (le_max_left _ _)
      · exact ih _
    · exact le_rfl

lemma fbga_postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k := by
  unfold postInv postOrder
  split_ifs
  · exact add_nonneg (fbga_preInv_nonneg m d y t k) (le_max_left _ _)
  · exact fbga_preInv_nonneg m d y t k

lemma fbga_expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t := by
  unfold expiry leftover
  exact le_min (fbga_postInv_nonneg m d y t 0) (le_max_left _ _)

lemma fbga_stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg (fun k _ => fbga_postInv_nonneg m d y t k)

lemma fbga_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

/-- Freezing: if `X ⊥ V`, then `E F(X, V) = E ∫ F(X, v) dP_V(v)`. -/
lemma fbga_freeze {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {V : Ω → β} (hX : Measurable X) (hV : Measurable V)
    (hind : IndepFun X V P) (F : ℝ × β → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable).1 hind
  calc ∫⁻ ω, F (X ω, V ω) ∂P = ∫⁻ z, F z ∂(P.map (fun ω => (X ω, V ω))) :=
        (lintegral_map hF (hX.prodMk hV)).symm
    _ = ∫⁻ z, F z ∂((P.map X).prod (P.map V)) := by rw [hmap]
    _ = ∫⁻ x, ∫⁻ v, F (x, v) ∂(P.map V) ∂(P.map X) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ v, F (X ω, v) ∂(P.map V) ∂P := lintegral_map hF.lintegral_prod_right' hX

/-! ## Measurability of the dynamics under a policy -/

lemma fbga_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma fbga_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma fbga_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (fbga_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (fbga_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

lemma fbga_preInv_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (t : ℕ) :
    Measurable[T.𝓕 t] (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  induction t with
  | zero => simp only [preInv]; exact measurable_const
  | succ t ih =>
    simp only [preInv]
    have h1 : Measurable[T.𝓕 (t + 1)]
        (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) :=
      ih.mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[T.𝓕 (t + 1)] (π.y t) :=
      (π.adapted t).mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    exact (fbga_age_meas m).comp (h1.prodMk (h2.prodMk (T.meas t)))

/-- Stock after ordering in period `i` on environment `T` under policy `π`. -/
noncomputable def fbga_Y {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) (ω : T.Ω) :
    ℝ :=
  stockAfterOrder m (fun k => T.D k ω) (fun k => π.y k ω) i

lemma fbga_Y_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) :
    Measurable[T.𝓕 i] (fbga_Y T π m i) := by
  show Measurable[T.𝓕 i] (fun ω => ∑ k ∈ Finset.range m,
    postOrder m (preInv m (fun k => T.D k ω) (fun k => π.y k ω) i) (π.y i ω) k)
  exact (Finset.measurable_sum _ (fun k _ => fbga_postOrder_meas m k)).comp
    ((fbga_preInv_meas T π m i).prodMk (π.adapted i))


/-! ## More facts on costs, measurability and the block function -/

lemma fbga_mis_nonneg (μ : Measure ℝ) (h p : ℝ) (hh : 0 < h) (hp : 0 < p) (y : ℝ) :
    0 ≤ mismatch μ h p y :=
  integral_nonneg (fun x => add_nonneg (mul_nonneg hh.le (le_max_left _ _))
    (mul_nonneg hp.le (le_max_left _ _)))

lemma fbga_postOrder_fun_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2) :=
  measurable_pi_lambda _ (fun j => fbga_postOrder_meas m j)

lemma fbga_E_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) :
    Measurable (fun ω => expiry m (fun k => T.D k ω) (fun k => π.y k ω) i) := by
  have h1 : Measurable[T.𝓕 i] (fun ω => postInv m (fun k => T.D k ω) (fun k => π.y k ω) i) :=
    (fbga_postOrder_fun_meas m).comp ((fbga_preInv_meas T π m i).prodMk (π.adapted i))
  exact (fbga_leftover_meas 0).comp ((h1.mono (T.𝓕.le i) le_rfl).prodMk (fbga_D_meas T i))

/-- The demands of an environment are almost surely nonnegative. -/
theorem fbga_demand_nonneg (μ : Measure ℝ) (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (fbga_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

/-- `E_S P_L(s) = E_{S'} P_L(s)`: both are integrals against `μ^L`. -/
theorem fbga_E_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m)
    (S S' : DemandEnv μ) (L : ℕ) (s : ℝ) :
    ∫ ω, packing m L (fun k => S.D k ω) (fun _ => s) ∂S.P =
      ∫ ω, packing m L (fun k => S'.D k ω) (fun _ => s) ∂S'.P := by
  have h1 := fbga_E_pi S.P μ (fun n => S.𝓕 n) (fun i j hij => S.𝓕.mono hij) S.D S.meas
    (fun n => S.𝓕.le n) S.indep S.law m hm L s
  have h2 := fbga_E_pi S'.P μ (fun n => S'.𝓕 n) (fun i j hij => S'.𝓕.mono hij) S'.D S'.meas
    (fun n => S'.𝓕.le n) S'.indep S'.law m hm L s
  exact h1.trans h2.symm

lemma fbga_int_packing {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m)
    (S : DemandEnv μ) (L : ℕ) (u : ℝ) :
    Integrable (fun ω => packing m L (fun k => S.D k ω) (fun _ => u)) S.P := by
  refine Integrable.of_bound (fbga_packing_meas m hm (fun k ω => S.D k ω)
    (fun k => fbga_D_meas S k) u L).aestronglyMeasurable (L * |u|)
    ((fbga_demand_nonneg μ hμ S).mono (fun ω hω => ?_))
  have h1 := fbga_packing_nonneg m hm (fun k => S.D k ω) (fun _ => u) L
  have h2 := fbga_packing_zero_nonpos m hm (fun k => S.D k ω) hω L
  have h3 := fbga_packing_lip m hm (fun k => S.D k ω) u 0 L
  rw [sub_zero] at h3
  have h4 := le_abs_self (packing m L (fun k => S.D k ω) (fun _ => u) -
    packing m L (fun k => S.D k ω) (fun _ => 0))
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  linarith

/-- The block function `H(u) = E P_L(u) / k`. -/
noncomputable def fbga_H {μ : Measure ℝ} (m L : ℕ) (S : DemandEnv μ) (u : ℝ) : ℝ :=
  (∫ ω, packing m L (fun k => S.D k ω) (fun _ => u) ∂S.P) / ((L - m + 1 : ℕ) : ℝ)

lemma fbga_H_mono {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m)
    (S : DemandEnv μ) (L : ℕ) : Monotone (fbga_H m L S) :=
  fbga_int_mono S.P (fun u ω => packing m L (fun k => S.D k ω) (fun _ => u))
    (fun u => fbga_int_packing hμ m hm S L u) (fun ω => fbga_packing_mono m hm _ L) _
    (Nat.cast_pos.2 (Nat.succ_pos _))

lemma fbga_H_nonneg {μ : Measure ℝ} (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (L : ℕ) (u : ℝ) :
    0 ≤ fbga_H m L S u :=
  div_nonneg (integral_nonneg (fun ω => fbga_packing_nonneg m hm _ _ L)) (Nat.cast_nonneg _)

/-! ## Freezing the demand of a period, and the cost of a period -/

lemma fbga_freeze_g (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (m : ℕ) (T : DemandEnv μ) (π : Policy T) (i : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (h * max 0 (fbga_Y T π m i ω - T.D i ω)
          + p * max 0 (T.D i ω - fbga_Y T π m i ω)) ∂T.P
      = ∫⁻ ω, ENNReal.ofReal (mismatch μ h p (fbga_Y T π m i ω)) ∂T.P := by
  have hY : Measurable[T.𝓕 i] (fbga_Y T π m i) := fbga_Y_meas T π m i
  have hYm : Measurable (fbga_Y T π m i) := hY.mono (T.𝓕.le i) le_rfl
  have hind : IndepFun (fbga_Y T π m i) (T.D i) T.P := by
    have h1 : Indep (MeasurableSpace.comap (T.D i) inferInstance)
        (MeasurableSpace.comap (fbga_Y T π m i) inferInstance) T.P :=
      indep_of_indep_of_le_right (T.indep i) hY.comap_le
    exact ((IndepFun_iff_Indep _ _ _).2 h1).symm
  have hF : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (h * max 0 (z.1 - z.2) + p * max 0 (z.2 - z.1))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.max
      (measurable_fst.sub measurable_snd))).add (measurable_const.mul (measurable_const.max
      (measurable_snd.sub measurable_fst))))
  have hfr := fbga_freeze hYm (fbga_D_meas T i) hind _ hF
  rw [T.law i] at hfr
  have hinner : ∀ y : ℝ, ∫⁻ v, ENNReal.ofReal (h * max 0 (y - v) + p * max 0 (v - y)) ∂μ
      = ENNReal.ofReal (mismatch μ h p y) := by
    intro y
    unfold mismatch
    rw [ofReal_integral_eq_lintegral_ofReal (fbga_int_mis μ hint h p y)
      (Eventually.of_forall (fun v => add_nonneg (mul_nonneg hh.le (le_max_left _ _))
        (mul_nonneg hp.le (le_max_left _ _))))]
  simp only at hfr
  rw [hfr]
  simp_rw [hinner]

/-- `E g(Y_t)` in `[0, ∞]`. -/
noncomputable def fbga_Gm (μ : Measure ℝ) (h p : ℝ) (T : DemandEnv μ) (π : Policy T) (m t : ℕ) :
    ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (mismatch μ h p (fbga_Y T π m t ω)) ∂T.P

/-- `E E_t` in `[0, ∞]`. -/
noncomputable def fbga_a {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (expiry m (fun k => T.D k ω) (fun k => π.y k ω) t) ∂T.P

/-- `E ∑_{t<N} c_t = ∑_{t<N} (E g(Y_t) + w E E_t)`. -/
lemma fbga_cost_split (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (m : ℕ) (T : DemandEnv μ) (π : Policy T)
    (N : ℕ) :
    ∫⁻ ω, ∑ t ∈ Finset.range N,
        ENNReal.ofReal (periodCost m h p w (fun k => T.D k ω) (fun k => π.y k ω) t) ∂T.P
      = ∑ t ∈ Finset.range N, (fbga_Gm μ h p T π m t + ENNReal.ofReal w * fbga_a T π m t) := by
  have hYm : ∀ t, Measurable (fbga_Y T π m t) := fun t =>
    (fbga_Y_meas T π m t).mono (T.𝓕.le t) le_rfl
  have hmis_m : ∀ t, Measurable (fun ω => h * max 0 (fbga_Y T π m t ω - T.D t ω)
      + p * max 0 (T.D t ω - fbga_Y T π m t ω)) := fun t =>
    (measurable_const.mul (measurable_const.max ((hYm t).sub (fbga_D_meas T t)))).add
      (measurable_const.mul (measurable_const.max ((fbga_D_meas T t).sub (hYm t))))
  have hsplit : ∀ t ω,
      ENNReal.ofReal (periodCost m h p w (fun k => T.D k ω) (fun k => π.y k ω) t) =
        ENNReal.ofReal (h * max 0 (fbga_Y T π m t ω - T.D t ω)
          + p * max 0 (T.D t ω - fbga_Y T π m t ω))
        + ENNReal.ofReal w * ENNReal.ofReal (expiry m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
    intro t ω
    show ENNReal.ofReal (h * max 0 (fbga_Y T π m t ω - T.D t ω)
        + p * max 0 (T.D t ω - fbga_Y T π m t ω)
        + w * expiry m (fun k => T.D k ω) (fun k => π.y k ω) t) = _
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hh.le (le_max_left _ _))
      (mul_nonneg hp.le (le_max_left _ _))) (mul_nonneg hw (fbga_expiry_nonneg m _ _ t)),
      ENNReal.ofReal_mul hw]
  simp_rw [hsplit]
  have hterm_m : ∀ t ∈ Finset.range N, Measurable (fun ω =>
      ENNReal.ofReal (h * max 0 (fbga_Y T π m t ω - T.D t ω)
          + p * max 0 (T.D t ω - fbga_Y T π m t ω))
        + ENNReal.ofReal w * ENNReal.ofReal (expiry m (fun k => T.D k ω) (fun k => π.y k ω) t)) :=
    fun t _ => (ENNReal.measurable_ofReal.comp (hmis_m t)).add
      (measurable_const.mul (ENNReal.measurable_ofReal.comp (fbga_E_meas T π m t)))
  rw [lintegral_finsetSum _ hterm_m]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have hm1 : Measurable (fun ω => ENNReal.ofReal (h * max 0 (fbga_Y T π m t ω - T.D t ω)
      + p * max 0 (T.D t ω - fbga_Y T π m t ω))) := ENNReal.measurable_ofReal.comp (hmis_m t)
  have hm2 : Measurable (fun ω =>
      ENNReal.ofReal (expiry m (fun k => T.D k ω) (fun k => π.y k ω) t)) :=
    ENNReal.measurable_ofReal.comp (fbga_E_meas T π m t)
  rw [lintegral_add_left hm1, lintegral_const_mul _ hm2, fbga_freeze_g μ hint h p hh hp m T π t]
  rfl

/-! ## The time-averaged stock distribution -/

/-- `ν_n = n⁻¹ ∑_{u<n} law(Y_u)`. -/
noncomputable def fbga_nu {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (n : ℕ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ u ∈ Finset.range n, P.map (Y u)

lemma fbga_nu_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ)
    (hY : ∀ u, Measurable (Y u)) (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    fbga_nu P Y n A = (n : ℝ≥0∞)⁻¹ * ∑ u ∈ Finset.range n, P (Y u ⁻¹' A) := by
  unfold fbga_nu
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl (fun u _ => Measure.map_apply (hY u) hA)

lemma fbga_nu_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (hY : ∀ u, Measurable (Y u)) (n : ℕ) (hn : 1 ≤ n) :
    IsProbabilityMeasure (fbga_nu P Y n) := by
  constructor
  rw [fbga_nu_apply P Y hY n Set.univ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n)

lemma fbga_nu_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (hY : ∀ u, Measurable (Y u)) (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ)
    (hf : Measurable f) (hfi : ∀ u ∈ Finset.range n, Integrable (fun ω => f (Y u ω)) P) :
    Integrable f (fbga_nu P Y n) := by
  unfold fbga_nu
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by omega)))
  rw [integrable_finsetSum_measure]
  intro u hu
  exact (integrable_map_measure hf.aestronglyMeasurable (hY u).aemeasurable).2 (hfi u hu)

lemma fbga_nu_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → Ω → ℝ) (hY : ∀ u, Measurable (Y u)) (n : ℕ) (f : ℝ → ℝ)
    (hf : Measurable f) (hfi : ∀ u ∈ Finset.range n, Integrable (fun ω => f (Y u ω)) P) :
    ∫ y, f y ∂(fbga_nu P Y n) = (n : ℝ)⁻¹ * ∑ u ∈ Finset.range n, ∫ ω, f (Y u ω) ∂P := by
  unfold fbga_nu
  rw [integral_smul_measure, integral_finsetSum_measure (fun u hu =>
    (integrable_map_measure hf.aestronglyMeasurable (hY u).aemeasurable).2 (hfi u hu)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl (fun u _ => integral_map (hY u).aemeasurable hf.aestronglyMeasurable)

/-! ## The limit -/

/-- If `n c ≤ u (n + L) + K` for all `n ≥ 1`, then `c ≤ limsup N⁻¹ u N`. -/
lemma fbga_limsup (u : ℕ → ℝ≥0∞) (c K : ℝ) (hK : 0 ≤ K) (L : ℕ)
    (hu : ∀ n : ℕ, 1 ≤ n → (n : ℝ≥0∞) * ENNReal.ofReal c ≤ u (n + L) + ENNReal.ofReal K) :
    ENNReal.ofReal c ≤ limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * u N) atTop := by
  rcases le_or_gt c 0 with hc | hc
  · rw [ENNReal.ofReal_of_nonpos hc]; exact zero_le
  set l : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal ((((N : ℝ) - L) * c - K) / N) with hl
  have hlim : Tendsto l atTop (𝓝 (ENNReal.ofReal c)) := by
    apply ENNReal.tendsto_ofReal
    have h1 : Tendsto (fun N : ℕ => ((L : ℝ) * c + K) / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun N : ℕ => c - ((L : ℝ) * c + K) / N) atTop (𝓝 (c - 0)) :=
      tendsto_const_nhds.sub h1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    field_simp
    ring
  have hle : ∀ᶠ N in atTop, l N ≤ (N : ℝ≥0∞)⁻¹ * u N := by
    filter_upwards [eventually_ge_atTop (L + 1)] with N hN
    have h := hu (N - L) (by omega)
    rw [show N - L + L = N by omega] at h
    have hN0 : (0 : ℝ) < N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      linarith
    have hLN : (L : ℝ) ≤ N := by exact_mod_cast (show L ≤ N by omega)
    have e1 : l N = (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal (((N : ℝ) - L) * c - K) := by
      simp only [hl]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN0,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    rw [e1]
    gcongr
    have e2 : ENNReal.ofReal (((N : ℝ) - L) * c) = ((N - L : ℕ) : ℝ≥0∞) * ENNReal.ofReal c := by
      rw [ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_natCast, Nat.cast_sub (by omega)]
    rw [ENNReal.ofReal_sub _ hK, e2]
    exact tsub_le_iff_right.2 h
  calc ENNReal.ofReal c = limsup l atTop := hlim.limsup_eq.symm
    _ ≤ limsup (fun N : ℕ => (N : ℝ≥0∞)⁻¹ * u N) atTop := limsup_le_limsup hle

/-! ## The bound for one horizon -/

lemma fbga_n_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 < w) (S : DemandEnv μ) (L : ℕ) (hL : m ≤ L) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = ((L - m + 1 : ℕ) : ℝ) / L)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Icc 0 (nvTarget μ h p))
    (hmin : ∀ s ∈ Set.Icc 0 (nvTarget μ h p),
      blockObjective S m L h p w s₀ ≤ blockObjective S m L h p w s)
    (S' : DemandEnv μ) (π : Policy S') (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ≥0∞) * ENNReal.ofReal ((1 - x) * (blockObjective S m L h p w s₀ - nvCost μ h p)
        + nvCost μ h p)
      ≤ ∫⁻ ω, ∑ t ∈ Finset.range (n + L),
          ENNReal.ofReal (periodCost m h p w (fun k => S'.D k ω) (fun k => π.y k ω) t) ∂S'.P
        + ENNReal.ofReal (w * ((L - m + 1 : ℕ) : ℝ) * fbga_H m L S (nvTarget μ h p)) := by
  have hk : (0 : ℝ) < ((L - m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  -- the block function, computed on `S'`
  have hHS' : ∀ u : ℝ, fbga_H m L S u =
      (∫ ω, packing m L (fun k => S'.D k ω) (fun _ => u) ∂S'.P) / ((L - m + 1 : ℕ) : ℝ) := by
    intro u
    unfold fbga_H
    rw [fbga_E_eq μ m hm S S' L u]
  -- the cost split and the case of infinite cost
  rw [fbga_cost_split μ hint h p w hh hp hw.le m S' π (n + L)]
  by_cases hfin : ∑ t ∈ Finset.range (n + L),
      (fbga_Gm μ h p S' π m t + ENNReal.ofReal w * fbga_a S' π m t) = ∞
  · rw [hfin, top_add]; exact le_top
  have hfin' := ENNReal.sum_ne_top.1 hfin
  have hGfin : ∀ t ∈ Finset.range (n + L), fbga_Gm μ h p S' π m t ≠ ∞ := fun t ht =>
    (ENNReal.add_ne_top.1 (hfin' t ht)).1
  have hafin : ∀ t ∈ Finset.range (n + L), fbga_a S' π m t ≠ ∞ := by
    intro t ht hat
    have h1 := (ENNReal.add_ne_top.1 (hfin' t ht)).2
    rw [hat, ENNReal.mul_top (by simp [hw])] at h1
    exact h1 rfl
  -- the stock
  have hYm : ∀ u, Measurable (fbga_Y S' π m u) := fun u =>
    (fbga_Y_meas S' π m u).mono (S'.𝓕.le u) le_rfl
  have hY0 : ∀ u ω, 0 ≤ fbga_Y S' π m u ω := fun u ω => fbga_stock_nonneg m _ _ u
  have hgc : Continuous (fun y => mismatch μ h p y) := fbga_mis_cont μ hint h p hh.le hp.le
  have hgi : ∀ u ∈ Finset.range n,
      Integrable (fun ω => mismatch μ h p (fbga_Y S' π m u ω)) S'.P := by
    intro u hu
    refine ⟨(hgc.measurable.comp (hYm u)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => fbga_mis_nonneg μ h p hh hp _))]
    exact lt_top_iff_ne_top.2 (hGfin u (Finset.mem_range.2
      (by have := Finset.mem_range.1 hu; omega)))
  -- the time-averaged stock distribution
  have hνP : IsProbabilityMeasure (fbga_nu S'.P (fbga_Y S' π m) n) :=
    fbga_nu_prob S'.P _ hYm n hn
  have hν0 : fbga_nu S'.P (fbga_Y S' π m) n (Set.Iio 0) = 0 := by
    rw [fbga_nu_apply S'.P _ hYm n _ measurableSet_Iio]
    have e1 : ∀ u, fbga_Y S' π m u ⁻¹' Set.Iio 0 = ∅ := fun u => by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hY0 u ω
    simp [e1]
  have hgν : Integrable (fun y => mismatch μ h p y) (fbga_nu S'.P (fbga_Y S' π m) n) :=
    fbga_nu_integrable S'.P _ hYm n hn _ hgc.measurable hgi
  have hgνint : ∫ y, mismatch μ h p y ∂(fbga_nu S'.P (fbga_Y S' π m) n) =
      (n : ℝ)⁻¹ * ∑ u ∈ Finset.range n, (fbga_Gm μ h p S' π m u).toReal := by
    rw [fbga_nu_integral S'.P _ hYm n _ hgc.measurable hgi]
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun ω => fbga_mis_nonneg μ h p hh hp _))
      (hgc.measurable.comp (hYm u)).aestronglyMeasurable
  -- `V_n` and `e_n`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ u ∈ Finset.range (n + L), (fbga_a S' π m u).toReal :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact Finset.sum_nonneg (fun u _ => ENNReal.toReal_nonneg)
  have hHz0 := fbga_H_nonneg m hm S L (nvTarget μ h p)
  have hV0 : 0 ≤ A / n := div_nonneg hA0 hn0.le
  have he0 : 0 ≤ (L : ℝ) * fbga_H m L S (nvTarget μ h p) / n :=
    div_nonneg (mul_nonneg hL0.le hHz0) hn0.le
  -- the charge hypothesis, from the time-averaged Lemma 2
  have hcharge : ∀ s r : ℝ, 0 ≤ s → s ≤ r → r ≤ nvTarget μ h p →
      fbga_H m L S s * (fbga_nu S'.P (fbga_Y S' π m) n (Set.Ici r)).toReal +
          derivWithin (fbga_H m L S) (Set.Ici s) s *
            ∫ y, min (max 0 (y - s)) (r - s) ∂(fbga_nu S'.P (fbga_Y S' π m) n)
        ≤ (L : ℝ) / ((L - m + 1 : ℕ) : ℝ) * (A / n) +
          (L : ℝ) * fbga_H m L S (nvTarget μ h p) / n := by
    intro s r hs hsr hrz
    have hT1 : ENNReal.ofReal (fbga_H m L S s * ∑ u ∈ Finset.range n,
          (S'.P {ω | r ≤ fbga_Y S' π m u ω}).toReal +
        derivWithin (fbga_H m L S) (Set.Ici s) s * ∑ u ∈ Finset.range n,
          ∫ ω, min (max 0 (fbga_Y S' π m u ω - s)) (r - s) ∂S'.P)
        ≤ ENNReal.ofReal ((L : ℝ) / ((L - m + 1 : ℕ) : ℝ)) *
            ∑ u ∈ Finset.range (n + L), fbga_a S' π m u
          + ENNReal.ofReal ((L : ℝ) * fbga_H m L S r) :=
      time_average_expiry_charge μ hμ m hm S' π L hL (fbga_H m L S) hHS' n s r hs hsr
    have hsum_fin : ∑ u ∈ Finset.range (n + L), fbga_a S' π m u ≠ ∞ :=
      ENNReal.sum_ne_top.2 hafin
    have hprod_fin : ENNReal.ofReal ((L : ℝ) / ((L - m + 1 : ℕ) : ℝ)) *
        ∑ u ∈ Finset.range (n + L), fbga_a S' π m u ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_fin
    have h1 := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.add_ne_top.2 ⟨hprod_fin, ENNReal.ofReal_ne_top⟩)).1 hT1
    rw [ENNReal.toReal_add hprod_fin ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg hL0.le hk.le),
      ENNReal.toReal_ofReal (mul_nonneg hL0.le (fbga_H_nonneg m hm S L r)),
      ENNReal.toReal_sum hafin, ← hA] at h1
    have hνr : (fbga_nu S'.P (fbga_Y S' π m) n (Set.Ici r)).toReal =
        (n : ℝ)⁻¹ * ∑ u ∈ Finset.range n, (S'.P {ω | r ≤ fbga_Y S' π m u ω}).toReal := by
      rw [fbga_nu_apply S'.P _ hYm n _ measurableSet_Ici, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun u _ => measure_ne_top _ _)]
      rfl
    have hmi : ∀ u ∈ Finset.range n,
        Integrable (fun ω => min (max 0 (fbga_Y S' π m u ω - s)) (r - s)) S'.P := by
      intro u _
      refine Integrable.of_bound ((measurable_const.max ((hYm u).sub measurable_const)).min
        measurable_const).aestronglyMeasurable (r - s) (ae_of_all _ (fun ω => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_left _ _) (by linarith))]
      exact min_le_right _ _
    have hνm : ∫ y, min (max 0 (y - s)) (r - s) ∂(fbga_nu S'.P (fbga_Y S' π m) n) =
        (n : ℝ)⁻¹ * ∑ u ∈ Finset.range n,
          ∫ ω, min (max 0 (fbga_Y S' π m u ω - s)) (r - s) ∂S'.P :=
      fbga_nu_integral S'.P _ hYm n (fun y => min (max 0 (y - s)) (r - s))
        ((measurable_const.max (measurable_id.sub_const s)).min measurable_const) hmi
    rw [hνr, hνm]
    have hHr := fbga_H_mono hμ m hm S L hrz
    have key : fbga_H m L S s * ∑ u ∈ Finset.range n, (S'.P {ω | r ≤ fbga_Y S' π m u ω}).toReal +
        derivWithin (fbga_H m L S) (Set.Ici s) s * ∑ u ∈ Finset.range n,
          ∫ ω, min (max 0 (fbga_Y S' π m u ω - s)) (r - s) ∂S'.P
        ≤ (L : ℝ) / ((L - m + 1 : ℕ) : ℝ) * A + (L : ℝ) * fbga_H m L S (nvTarget μ h p) := by
      have := mul_le_mul_of_nonneg_left hHr hL0.le
      linarith
    calc fbga_H m L S s * ((n : ℝ)⁻¹ * ∑ u ∈ Finset.range n,
            (S'.P {ω | r ≤ fbga_Y S' π m u ω}).toReal) +
          derivWithin (fbga_H m L S) (Set.Ici s) s * ((n : ℝ)⁻¹ * ∑ u ∈ Finset.range n,
            ∫ ω, min (max 0 (fbga_Y S' π m u ω - s)) (r - s) ∂S'.P)
        = (n : ℝ)⁻¹ * (fbga_H m L S s * ∑ u ∈ Finset.range n,
            (S'.P {ω | r ≤ fbga_Y S' π m u ω}).toReal +
          derivWithin (fbga_H m L S) (Set.Ici s) s * ∑ u ∈ Finset.range n,
            ∫ ω, min (max 0 (fbga_Y S' π m u ω - s)) (r - s) ∂S'.P) := by ring
      _ ≤ (n : ℝ)⁻¹ * ((L : ℝ) / ((L - m + 1 : ℕ) : ℝ) * A +
            (L : ℝ) * fbga_H m L S (nvTarget μ h p)) :=
          mul_le_mul_of_nonneg_left key (inv_nonneg.2 hn0.le)
      _ = (L : ℝ) / ((L - m + 1 : ℕ) : ℝ) * (A / n) +
            (L : ℝ) * fbga_H m L S (nvTarget μ h p) / n := by ring
  -- Steps 2 to 4 of the proof of Theorem 1 for `ν_n`
  have hmain := distribution_saving_bound μ hμ hint m hm h p w hh hp hw.le S L hL x hx0 hx1 hψ
    s₀ hs₀ hmin (fbga_H m L S) (fun u => rfl) (fbga_nu S'.P (fbga_Y S' π m) n) hν0 hgν
    (A / n) ((L : ℝ) * fbga_H m L S (nvTarget μ h p) / n) hV0 he0 hcharge
  rw [hgνint] at hmain
  set Sg := ∑ u ∈ Finset.range n, (fbga_Gm μ h p S' π m u).toReal with hSg
  set c := (1 - x) * (blockObjective S m L h p w s₀ - nvCost μ h p) + nvCost μ h p with hc
  set K := w * ((L - m + 1 : ℕ) : ℝ) * fbga_H m L S (nvTarget μ h p) with hK
  have e4 : (n : ℝ)⁻¹ * Sg + w * (A / n) + w * ((L - m + 1 : ℕ) : ℝ) / L *
      ((L : ℝ) * fbga_H m L S (nvTarget μ h p) / n) = (n : ℝ)⁻¹ * (Sg + w * A + K) := by
    rw [hK]
    field_simp
  have h5 : c ≤ (n : ℝ)⁻¹ * (Sg + w * A + K) := by
    rw [hc, ← e4]; linarith
  have h6 : (n : ℝ) * c ≤ Sg + w * A + K := by
    have := mul_le_mul_of_nonneg_left h5 hn0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at this
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg (fun u _ => ENNReal.toReal_nonneg)
  calc (n : ℝ≥0∞) * ENNReal.ofReal c = ENNReal.ofReal ((n : ℝ) * c) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Sg + w * A + K) := ENNReal.ofReal_le_ofReal h6
    _ ≤ ENNReal.ofReal (Sg + w * A) + ENNReal.ofReal K := ENNReal.ofReal_add_le
    _ ≤ ∑ t ∈ Finset.range (n + L), (fbga_Gm μ h p S' π m t + ENNReal.ofReal w * fbga_a S' π m t)
          + ENNReal.ofReal K := by
        gcongr
        rw [ENNReal.ofReal_add hSg0 (mul_nonneg hw.le hA0), hSg,
          ENNReal.ofReal_sum_of_nonneg (fun u _ => ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul hw.le, hA,
          ENNReal.ofReal_sum_of_nonneg (fun u _ => ENNReal.toReal_nonneg),
          Finset.sum_add_distrib, Finset.mul_sum]
        refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl (fun u hu => by
          rw [ENNReal.ofReal_toReal (hafin u hu)])))
        calc ∑ u ∈ Finset.range n, ENNReal.ofReal (fbga_Gm μ h p S' π m u).toReal
            = ∑ u ∈ Finset.range n, fbga_Gm μ h p S' π m u :=
              Finset.sum_congr rfl (fun u hu => ENNReal.ofReal_toReal (hGfin u
                (Finset.mem_range.2 (by have := Finset.mem_range.1 hu; omega))))
          _ ≤ ∑ u ∈ Finset.range (n + L), fbga_Gm μ h p S' π m u :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-! ## Main result -/

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) (L : ℕ) (hL : m ≤ L)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = ((L - m + 1 : ℕ) : ℝ) / L)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Icc 0 (nvTarget μ h p))
    (hmin : ∀ s ∈ Set.Icc 0 (nvTarget μ h p),
      blockObjective S m L h p w s₀ ≤ blockObjective S m L h p w s) :
    avgCost S m h p w (fun _ _ => s₀) - ENNReal.ofReal (nvCost μ h p)
        ≤ ENNReal.ofReal (blockObjective S m L h p w s₀ - nvCost μ h p) ∧
      ENNReal.ofReal (1 - x) * ENNReal.ofReal (blockObjective S m L h p w s₀ - nvCost μ h p)
        ≤ optCost μ m h p w - ENNReal.ofReal (nvCost μ h p) := by
  have h1x : 0 < 1 - x := by linarith
  have hB0 : 0 ≤ nvCost μ h p := fbga_mis_nonneg μ h p hh hp _
  have hz0 : 0 ≤ nvTarget μ h p := Real.sInf_nonneg (fun y hy => hy.1)
  refine ⟨?_, ?_⟩
  · -- first bound: the fixed-block guarantee at s₀
    have hFB := (fixed_block_guarantee μ hμ hint m hm h p w hh hp hw S L hL).1 s₀ hs₀
    rw [ENNReal.ofReal_sub _ hB0]
    exact tsub_le_tsub_right hFB _
  · -- second bound
    by_cases hΔ : blockObjective S m L h p w s₀ - nvCost μ h p ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hΔ, mul_zero]
      exact zero_le
    rw [not_le] at hΔ
    -- a positive block saving forces `w > 0`
    have hwpos : 0 < w := by
      rcases eq_or_lt_of_le hw with h0 | h0
      · exfalso
        have h1 := hmin (nvTarget μ h p) ⟨hz0, le_rfl⟩
        have e1 : ∀ s, blockObjective S m L h p w s = mismatch μ h p s := by
          intro s
          unfold blockObjective
          rw [← h0]
          simp
        rw [e1, e1] at h1
        rw [e1] at hΔ
        have e2 : nvCost μ h p = mismatch μ h p (nvTarget μ h p) := rfl
        linarith
      · exact h0
    -- every environment and policy costs at least `(1 - x) Δ + B`
    have key : ∀ (S' : DemandEnv μ) (π : Policy S'),
        ENNReal.ofReal ((1 - x) * (blockObjective S m L h p w s₀ - nvCost μ h p)
          + nvCost μ h p) ≤ avgCost S' m h p w π.y := by
      intro S' π
      unfold avgCost
      exact fbga_limsup (fun N => ∫⁻ ω, ∑ t ∈ Finset.range N,
          ENNReal.ofReal (periodCost m h p w (fun k => S'.D k ω) (fun k => π.y k ω) t) ∂S'.P)
        _ _ (mul_nonneg (mul_nonneg hwpos.le (Nat.cast_nonneg _))
          (fbga_H_nonneg m hm S L _)) L
        (fun n hn => fbga_n_bound μ hμ hint m hm h p w hh hp hwpos S L hL x hx0 hx1 hψ s₀ hs₀
          hmin S' π n hn)
    have key2 : ENNReal.ofReal (1 - x) *
          ENNReal.ofReal (blockObjective S m L h p w s₀ - nvCost μ h p)
          + ENNReal.ofReal (nvCost μ h p) ≤ optCost μ m h p w := by
      rw [← ENNReal.ofReal_mul h1x.le, ← ENNReal.ofReal_add (mul_nonneg h1x.le hΔ.le) hB0]
      unfold optCost
      exact le_iInf (fun S' => le_iInf (fun π => key S' π))
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top key2
