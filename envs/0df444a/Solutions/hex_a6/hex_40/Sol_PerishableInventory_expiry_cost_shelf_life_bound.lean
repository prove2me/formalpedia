-- Prove2me | solution 1 for PerishableInventory.expiry_cost_shelf_life_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:17.823723+00:00
-- url     : https://prove2.me/submissions/613ec154-ec0b-4145-826d-55da4a8c9a3e

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs
import Theorems.hex_ab.hex_68.Thm_PerishableInventory_one_level_guarantee_root
import Theorems.hex_02.hex_dc.Thm_PerishableInventory_adjusted_target_bound
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_86.hex_b8.Thm_PerishableInventory_demandEnv_nonempty

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

/-! Sketch of Proposition 3. The expiry cost bound C1 ≤ B (1 + w/(m h)) is proved here from the
pathwise bound P_n(z) ≤ (1/m) ∑_{t<n} (z - D_t)⁺; it is combined with Theorem 1 (OPEN item
`one_level_guarantee_root`) and the adjusted-target bound (OPEN item `adjusted_target_bound`). -/

/-- Packing values are nonnegative. -/
theorem ecs_packing_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    0 ≤ packing m n d y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

/-- One window: its surplus is at most the average shortfall of the target in the window. -/
theorem ecs_window_le (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) (k : ℕ) :
    windowSurplus m d (fun _ => s) k
      ≤ (∑ j ∈ Finset.range m, max 0 (s - d (k + j))) / m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  unfold windowSurplus
  have hZ : 0 ≤ ∑ j ∈ Finset.range m, d (k + j) := Finset.sum_nonneg (fun j _ => hd _)
  have h1 : ∑ j ∈ Finset.range m, (s - d (k + j))
      ≤ ∑ j ∈ Finset.range m, max 0 (s - d (k + j)) :=
    Finset.sum_le_sum (fun j _ => le_max_right _ _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [le_div_iff₀ hm0]
  nlinarith [mul_nonneg hZ (sub_nonneg.2 hm1)]

/-- Pathwise bound: P_n(s) ≤ (1/m) ∑_{t<n} (s - d_t)⁺ for nonnegative demands. -/
theorem ecs_pathwise (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t) (s : ℝ) (n : ℕ) :
    packing m n d (fun _ => s) ≤ (∑ t ∈ Finset.range n, max 0 (s - d t)) / m := by
  have hm0 : (0 : ℝ) < m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 _ n hn]
      exact div_nonneg (Finset.sum_nonneg (fun t _ => le_max_left _ _)) hm0.le
    · rw [not_lt] at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + m := ⟨n - m, by omega⟩
      rw [pr.2.1 _ (k + m) (by omega), Nat.add_sub_cancel]
      apply max_le
      · calc packing m (k + m - 1) d (fun _ => s)
            ≤ (∑ t ∈ Finset.range (k + m - 1), max 0 (s - d t)) / m := ih _ (by omega)
          _ ≤ (∑ t ∈ Finset.range (k + m), max 0 (s - d t)) / m := by
            apply div_le_div_of_nonneg_right _ hm0.le
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_subset_range.2 (by omega)) (fun _ _ _ => le_max_left _ _)
      · calc packing m k d (fun _ => s) + windowSurplus m d (fun _ => s) k
            ≤ (∑ t ∈ Finset.range k, max 0 (s - d t)) / m
                + (∑ j ∈ Finset.range m, max 0 (s - d (k + j))) / m :=
              add_le_add (ih k (by omega)) (ecs_window_le m hm d hd s k)
          _ = (∑ t ∈ Finset.range (k + m), max 0 (s - d t)) / m := by
            rw [Finset.sum_range_add, add_div]

/-- The unrestricted optimum is at most the best base-stock cost. -/
theorem ecs_opt_le_menu (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) :
    optCost μ m h p w ≤ menuCost μ m h p w 1 := by
  unfold menuCost optCost
  refine le_iInf fun S => le_iInf fun T => le_iInf fun _ => le_iInf fun π => le_iInf fun _ => ?_
  exact iInf_le_of_le S (iInf_le _ π)

/-- Expiry cost bound at a constant target `s ≥ 0`: C1 ≤ g(s) + w g(s)/(m h). -/
theorem ecs_menu_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (S : DemandEnv μ) (s : ℝ) (hs : 0 ≤ s) :
    menuCost μ m h p w 1
      ≤ ENNReal.ofReal (mismatch μ h p s + w * mismatch μ h p s / (m * h)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmh : (0 : ℝ) < m * h := mul_pos hm0 hh
  -- measurability and nonnegativity of the demands
  have hDmeas : ∀ t, Measurable (S.D t) := fun t => (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl
  have hDnn : ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
    rw [ae_all_iff]
    intro t
    have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
      have := Measure.map_apply (μ := S.P) (hDmeas t) (measurableSet_Iio (a := (0 : ℝ)))
      rw [S.law t, hμ] at this
      exact this.symm
    rw [ae_iff]
    have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
      ext ω; simp
    rw [hset]; exact h1
  -- integrability of the shortfall and the excess
  have hcont : Continuous (fun y : ℝ => max 0 (s - y)) :=
    continuous_const.max (continuous_const.sub continuous_id)
  have hpos : Integrable (fun y : ℝ => max 0 (s - y)) μ := by
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have hneg : Integrable (fun y : ℝ => max 0 (y - s)) μ := by
    have := (hint.sub (integrable_const s)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have hIntD : ∀ t, Integrable (fun ω => max 0 (s - S.D t ω)) S.P := by
    intro t
    have h1 : Integrable (fun y : ℝ => max 0 (s - y)) (S.P.map (S.D t)) := by
      rw [S.law t]; exact hpos
    exact (integrable_map_measure hcont.aestronglyMeasurable (hDmeas t).aemeasurable).1 h1
  have hEq : ∀ t, ∫ ω, max 0 (s - S.D t ω) ∂S.P = ∫ y, max 0 (s - y) ∂μ := by
    intro t
    have h1 := integral_map (μ := S.P) (hDmeas t).aemeasurable
      (hcont.aestronglyMeasurable (μ := S.P.map (S.D t)))
    rw [S.law t] at h1
    exact h1.symm
  have hA0 : 0 ≤ ∫ y, max 0 (s - y) ∂μ := integral_nonneg (fun y => le_max_left _ _)
  -- h E (s - D)⁺ ≤ g(s)
  have hAB : h * ∫ y, max 0 (s - y) ∂μ ≤ mismatch μ h p s := by
    unfold mismatch
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall (fun y => mul_nonneg hh.le (le_max_left _ _))
    · exact (hpos.const_mul h).add (hneg.const_mul p)
    · exact Eventually.of_forall
        (fun y => le_add_of_nonneg_right (mul_nonneg hp.le (le_max_left _ _)))
  -- the base-stock cost at s, and the expiry rate W ≤ E (s - D)⁺ / m
  obtain ⟨W, hT, hC⟩ := base_stock_average_cost μ hμ hint m hm h p w hh hp hw S s hs
  have hbound : ∀ n : ℕ, (∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P) / n
      ≤ (∫ y, max 0 (s - y) ∂μ) / m := by
    intro n
    have hle : ∫ ω, packing m n (fun k => S.D k ω) (fun _ => s) ∂S.P
        ≤ ∫ ω, (∑ t ∈ Finset.range n, max 0 (s - S.D t ω)) / m ∂S.P := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall (fun ω => ecs_packing_nonneg m hm _ _ n)
      · exact (integrable_finsetSum _ (fun t _ => hIntD t)).div_const _
      · filter_upwards [hDnn] with ω hω
        exact ecs_pathwise m hm _ hω s n
    have heq : ∫ ω, (∑ t ∈ Finset.range n, max 0 (s - S.D t ω)) / m ∂S.P
        = n * ((∫ y, max 0 (s - y) ∂μ) / m) := by
      rw [integral_div, integral_finsetSum _ (fun t _ => hIntD t),
        Finset.sum_congr rfl (fun t _ => hEq t), Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    rw [heq] at hle
    exact div_le_of_le_mul₀ (Nat.cast_nonneg n) (div_nonneg hA0 hm0.le)
      (by rw [mul_comm]; exact hle)
  have hW : W ≤ (∫ y, max 0 (s - y) ∂μ) / m := le_of_tendsto' hT hbound
  have hWle : w * W ≤ w * mismatch μ h p s / (m * h) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hw
    rw [le_div_iff₀ hmh]
    have hWm : W * m ≤ ∫ y, max 0 (s - y) ∂μ := (le_div_iff₀ hm0).1 hW
    nlinarith [mul_le_mul_of_nonneg_right hWm hh.le]
  -- C1 is at most the cost of the constant target s
  have hC1 : menuCost μ m h p w 1 ≤ avgCost S m h p w (fun _ _ => s) := by
    unfold menuCost
    refine iInf_le_of_le S (iInf_le_of_le {s} (iInf_le_of_le (by simp) ?_))
    exact iInf_le_of_le ⟨fun _ _ => s, fun _ => measurable_const⟩
      (iInf_le_of_le (fun _ _ => by simp) le_rfl)
  rw [hC] at hC1
  exact hC1.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- Real-number core of Proposition 3. -/
theorem ecs_real (x w mh b cs c1 r τ : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hw : 0 ≤ w)
    (hmh : 0 < mh) (hr0 : 0 ≤ r) (hτ : τ = w / mh * min x r)
    (T1 : c1 - cs ≤ x * (c1 - b)) (T2 : c1 - b ≤ 1 / (1 - x) * (cs - b))
    (E1 : c1 ≤ b + w * b / mh) (Adj : c1 - cs ≤ w * b / mh * r) :
    c1 ≤ (1 + x / (1 - x) * τ / (x / (1 - x) + τ)) * cs ∧
      c1 ≤ (mh + w) / (mh + (1 - x) * w) * cs := by
  have h1x : 0 < 1 - x := by linarith
  have T2' : (1 - x) * (c1 - b) ≤ cs - b := by
    have := mul_le_mul_of_nonneg_left T2 h1x.le
    rwa [← mul_assoc, mul_one_div_cancel h1x.ne', one_mul] at this
  have E1' : mh * (c1 - b) ≤ w * b := by
    have : c1 - b ≤ w * b / mh := by linarith
    rw [le_div_iff₀ hmh] at this
    linarith
  have D1 : c1 - cs ≤ w / mh * x * b := by
    have h2 : x * (c1 - b) ≤ x * (w * b / mh) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0.le
    have h3 : x * (w * b / mh) = w / mh * x * b := by ring
    linarith
  have D2 : c1 - cs ≤ w / mh * r * b := by
    have h3 : w * b / mh * r = w / mh * r * b := by ring
    linarith
  have Dτ : c1 - cs ≤ τ * b := by
    rcases min_choice x r with hmin | hmin <;> rw [hτ, hmin] <;> assumption
  have ha0 : 0 < x / (1 - x) := div_pos hx0 h1x
  have hτ0 : 0 ≤ τ := by
    rw [hτ]; exact mul_nonneg (div_nonneg hw hmh.le) (le_min hx0.le hr0)
  have Da : c1 - cs ≤ x / (1 - x) * (cs - b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1x]
    nlinarith
  constructor
  · have hat : 0 < x / (1 - x) + τ := by linarith
    have key : (c1 - cs) * (x / (1 - x) + τ) ≤ x / (1 - x) * τ * cs := by
      nlinarith [mul_le_mul_of_nonneg_left Dτ ha0.le, mul_le_mul_of_nonneg_left Da hτ0]
    have : c1 - cs ≤ x / (1 - x) * τ / (x / (1 - x) + τ) * cs := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hat]; exact key
    nlinarith
  · have hD : 0 < mh + (1 - x) * w := by
      have : 0 ≤ (1 - x) * w := mul_nonneg h1x.le hw
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left T1 hmh.le, mul_le_mul_of_nonneg_left E1' hx0.le,
      mul_le_mul_of_nonneg_left T2' hw]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = 1) (τ : ℝ)
    (hτ : τ = w / (m * h) *
      min x ((p / (p + h)) ^ m * ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m)))) :
    menuCost μ m h p w 1
        ≤ ENNReal.ofReal (1 + x / (1 - x) * τ / (x / (1 - x) + τ)) * optCost μ m h p w ∧
      menuCost μ m h p w 1
        ≤ ENNReal.ofReal ((m * h + w) / (m * h + (1 - x) * w)) * optCost μ m h p w := by
  obtain ⟨S⟩ := demandEnv_nonempty μ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmh : (0 : ℝ) < m * h := mul_pos hm0 hh
  have h1x : 0 < 1 - x := by linarith
  -- the ratio r ≥ 0 and τ ≥ 0
  have hρ0 : 0 ≤ p / (p + h) := div_nonneg hp.le (by linarith)
  have hρ1 : p / (p + h) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hρa : (p / (p + h)) ^ (m - 1) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have hρb : (p / (p + h)) ^ m < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
  have hQ0 : 0 ≤ (1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m) :=
    div_nonneg (by linarith) (by linarith)
  have hr0 : 0 ≤ (p / (p + h)) ^ m * ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m)) :=
    mul_nonneg (pow_nonneg hρ0 _) hQ0
  have hτ0 : 0 ≤ τ := by
    rw [hτ]; exact mul_nonneg (div_nonneg hw hmh.le) (le_min hx0.le hr0)
  -- B ≥ 0 and z* ≥ 0
  have hB0 : 0 ≤ nvCost μ h p :=
    integral_nonneg (fun y => add_nonneg (mul_nonneg hh.le (le_max_left _ _))
      (mul_nonneg hp.le (le_max_left _ _)))
  have hz0 : 0 ≤ nvTarget μ h p := Real.sInf_nonneg (fun y hy => hy.1)
  -- the bounds in ℝ≥0∞
  have hC1K : menuCost μ m h p w 1 ≤ ENNReal.ofReal (nvCost μ h p + w * nvCost μ h p / (m * h)) :=
    ecs_menu_le μ hμ hint m hm h p w hh hp hw S (nvTarget μ h p) hz0
  have hNV := newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw
  have hT := one_level_guarantee_root μ hμ hint m hm h p w hh hp hw x hx0 hx1 hψ
  have hA := adjusted_target_bound μ hμ hint m hm h p w hh hp hw S _ rfl
  have hAdj := hA.1.trans hA.2
  have hOM : optCost μ m h p w ≤ menuCost μ m h p w 1 := ecs_opt_le_menu μ m h p w
  -- the two factors are positive
  have hf1 : 0 < 1 + x / (1 - x) * τ / (x / (1 - x) + τ) := by
    have ha0 : 0 < x / (1 - x) := div_pos hx0 h1x
    have : 0 ≤ x / (1 - x) * τ / (x / (1 - x) + τ) :=
      div_nonneg (mul_nonneg ha0.le hτ0) (by linarith)
    linarith
  have hD : (0 : ℝ) < m * h + (1 - x) * w := by
    have : 0 ≤ (1 - x) * w := mul_nonneg h1x.le hw
    linarith
  have hf2 : 0 < (m * h + w) / (m * h + (1 - x) * w) := div_pos (by linarith) hD
  by_cases hCs : optCost μ m h p w = ⊤
  · rw [hCs, ENNReal.mul_top (ENNReal.ofReal_pos.2 hf1).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hf2).ne']
    exact ⟨le_top, le_top⟩
  have hC1fin : menuCost μ m h p w 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC1K
  -- pass to real numbers
  have T1 : (menuCost μ m h p w 1).toReal - (optCost μ m h p w).toReal
      ≤ x * ((menuCost μ m h p w 1).toReal - nvCost μ h p) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sub_ne_top hC1fin)) hT.1
    rwa [ENNReal.toReal_sub_of_le hOM hC1fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx0.le,
      ENNReal.toReal_sub_of_le (hNV.trans hOM) hC1fin, ENNReal.toReal_ofReal hB0] at h1
  have T2 : (menuCost μ m h p w 1).toReal - nvCost μ h p
      ≤ 1 / (1 - x) * ((optCost μ m h p w).toReal - nvCost μ h p) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sub_ne_top hCs)) hT.2
    rwa [ENNReal.toReal_sub_of_le (hNV.trans hOM) hC1fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one h1x.le), ENNReal.toReal_sub_of_le hNV hCs,
      ENNReal.toReal_ofReal hB0] at h1
  have E1 : (menuCost μ m h p w 1).toReal ≤ nvCost μ h p + w * nvCost μ h p / (m * h) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hC1K
    rwa [ENNReal.toReal_ofReal (add_nonneg hB0 (div_nonneg (mul_nonneg hw hB0) hmh.le))] at h1
  have Adj : (menuCost μ m h p w 1).toReal - (optCost μ m h p w).toReal
      ≤ w * nvCost μ h p / (m * h) * (p / (p + h)) ^ m *
          ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m)) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAdj
    rwa [ENNReal.toReal_sub_of_le hOM hC1fin, ENNReal.toReal_ofReal
      (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hw hB0) hmh.le) (pow_nonneg hρ0 _)) hQ0)]
      at h1
  obtain ⟨R1, R2⟩ := ecs_real x w (m * h) (nvCost μ h p) (optCost μ m h p w).toReal
    (menuCost μ m h p w 1).toReal
    ((p / (p + h)) ^ m * ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m))) τ
    hx0 hx1 hw hmh hr0 hτ T1 T2 E1 (Adj.trans_eq (by ring))
  -- back to ℝ≥0∞
  have back : ∀ f : ℝ, 0 ≤ f →
      (menuCost μ m h p w 1).toReal ≤ f * (optCost μ m h p w).toReal →
      menuCost μ m h p w 1 ≤ ENNReal.ofReal f * optCost μ m h p w := by
    intro f hf hc
    calc menuCost μ m h p w 1 = ENNReal.ofReal (menuCost μ m h p w 1).toReal :=
          (ENNReal.ofReal_toReal hC1fin).symm
      _ ≤ ENNReal.ofReal (f * (optCost μ m h p w).toReal) := ENNReal.ofReal_le_ofReal hc
      _ = ENNReal.ofReal f * ENNReal.ofReal (optCost μ m h p w).toReal := ENNReal.ofReal_mul hf
      _ = ENNReal.ofReal f * optCost μ m h p w := by rw [ENNReal.ofReal_toReal hCs]
  exact ⟨back _ hf1.le R1, back _ hf2.le R2⟩
