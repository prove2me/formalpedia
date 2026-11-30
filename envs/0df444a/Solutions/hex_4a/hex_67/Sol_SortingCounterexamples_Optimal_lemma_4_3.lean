-- Prove2me | solution 1 for SortingCounterexamples.Optimal.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:46:53.309167+00:00
-- url     : https://prove2.me/submissions/c87dc8bd-ab59-4fd6-98ef-6e1e59ec95e8

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn
import Definitions.hex_7d.hex_9c.Def_SortingCounterexamples_Optimal_WeightedUpdate
import Theorems.hex_48.hex_ca.Thm_SortingCounterexamples_Optimal_UB_grunbaum
import Theorems.hex_9e.hex_9b.Thm_SortingCounterexamples_Optimal_lemma_4_2

open MeasureTheory
open SortingCounterexamples.Optimal

theorem F3_gap_cont {n : ℕ} (π : Ranking n) (s : ItemPair n) : Continuous (gap π s) := by
  unfold gap
  apply continuous_finsetSum; intro u _
  apply continuous_finsetSum; intro v _
  split_ifs
  · fun_prop
  · fun_prop

theorem F3_loss_cont {n : ℕ} (γ : ℝ) (π : Ranking n) (s : ItemPair n) : Continuous (loss γ π s) := by
  unfold loss
  exact (continuous_const.add (continuous_const.mul (F3_gap_cont π s))).max continuous_const

theorem F3_weight_props {n : ℕ} (γ : ℝ) (h : Transcript n) :
    ∀ w : (Fin n → ℝ) → ℝ, Continuous w → (∀ x, 0 < w x) →
      Continuous (h.foldl (fun w e => fun x => w x * Real.exp (-loss γ e.1 e.2 x)) w) ∧
      ∀ x, 0 < (h.foldl (fun w e => fun x => w x * Real.exp (-loss γ e.1 e.2 x)) w) x := by
  induction h with
  | nil => intro w hc hp; exact ⟨hc, hp⟩
  | cons e t ih =>
    intro w hc hp
    simp only [List.foldl_cons]
    exact ih _ (hc.mul (Real.continuous_exp.comp (F3_loss_cont γ e.1 e.2).neg))
      (fun x => mul_pos (hp x) (Real.exp_pos _))

theorem F3_weight_cont {n : ℕ} (γ : ℝ) (h : Transcript n) : Continuous (weightAfter γ h) :=
  (F3_weight_props γ h _ continuous_const (fun _ => one_pos)).1

theorem F3_weight_pos {n : ℕ} (γ : ℝ) (h : Transcript n) (x : Fin n → ℝ) : 0 < weightAfter γ h x :=
  (F3_weight_props γ h _ continuous_const (fun _ => one_pos)).2 x

theorem F3_weight_append {n : ℕ} (γ : ℝ) (h : Transcript n) (π : Ranking n) (s : ItemPair n) :
    weightAfter γ (h ++ [(π, s)]) = fun x => weightAfter γ h x * Real.exp (-loss γ π s x) := by
  simp [weightAfter, List.foldl_append]

theorem F3_cube_vol (n : ℕ) : volume (cube n) = 1 := by
  simp [cube, Real.volume_Icc_pi]

theorem F3_intOn {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) : IntegrableOn f (cube n) := by
  unfold cube
  exact hf.integrableOn_Icc

theorem F3_mass_pos {n : ℕ} (γ : ℝ) (h : Transcript n) : 0 < mass (weightAfter γ h) := by
  unfold mass
  rw [integral_pos_iff_support_of_nonneg (fun x => (F3_weight_pos γ h x).le)
    (F3_intOn _ (F3_weight_cont γ h))]
  have : Function.support (weightAfter γ h) = Set.univ :=
    Set.eq_univ_of_forall fun x => (F3_weight_pos γ h x).ne'
  rw [this, Measure.restrict_apply_univ, F3_cube_vol]; norm_num

theorem F3_gap_pair {n : ℕ} (π : Ranking n) (s : ItemPair n) :
    ∃ i j : Fin n, i ∈ s.1 ∧ j ∈ s.1 ∧ π.Before i j ∧ ∀ x, gap π s x = x j - x i := by
  obtain ⟨u, v, huv, hs⟩ := Finset.card_eq_two.1 s.2
  have hne : π.symm u ≠ π.symm v := fun h => huv (π.symm.injective h)
  have key : ∀ i j : Fin n, i ≠ j → s.1 = {i, j} → π.Before i j →
      ∀ x, gap π s x = x j - x i := by
    intro i j hij hs' hb x
    have hnb : ¬ π.Before j i := fun h' => lt_asymm hb h'
    have hii : ¬ π.Before i i := lt_irrefl _
    have hjj : ¬ π.Before j j := lt_irrefl _
    simp only [gap, hs', Finset.sum_pair hij, hb, hnb, hii, hjj, if_true, if_false]
    ring
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨u, v, by simp [hs], by simp [hs], h, key u v huv hs h⟩
  · refine ⟨v, u, by simp [hs], by simp [hs], h, key v u huv.symm (by rw [hs, Finset.pair_comm]) h⟩

/-- indicator of a convex set times a log-concave function, scaled by c > 0, is log-concave on univ -/
theorem F3_indicator_lc {n : ℕ} (w : (Fin n → ℝ) → ℝ) (hw : ConvexOptimization.LogConcaveOn (cube n) w)
    (c : ℝ) (hc : 0 < c) :
    ConvexOptimization.LogConcaveOn Set.univ (fun x => (cube n).indicator w x * c) := by
  have hconv : Convex ℝ (cube n) := convex_Icc 0 1
  refine ⟨fun x _ => mul_nonneg (Set.indicator_nonneg (fun y hy => hw.1 y hy) x) hc.le, ?_⟩
  intro x _ y _ a b ha hb hab
  by_cases hx : x ∈ cube n
  · by_cases hy : y ∈ cube n
    · have hz : a • x + b • y ∈ cube n := hconv hx hy ha hb hab
      simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hz]
      rw [Real.mul_rpow (hw.1 x hx) hc.le, Real.mul_rpow (hw.1 y hy) hc.le]
      have : c ^ a * c ^ b = c := by rw [← Real.rpow_add hc, hab, Real.rpow_one]
      calc w x ^ a * c ^ a * (w y ^ b * c ^ b) = (w x ^ a * w y ^ b) * (c ^ a * c ^ b) := by ring
        _ ≤ w (a • x + b • y) * c := by
          rw [this]; exact mul_le_mul_of_nonneg_right (hw.2 x hx y hy a b ha hb hab) hc.le
    · simp only [Set.indicator_of_notMem hy, zero_mul]
      rcases hb.lt_or_eq with hb' | hb'
      · rw [Real.zero_rpow hb'.ne', mul_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun y hy => hw.1 y hy) _) hc.le
      · subst hb'
        have ha1 : a = 1 := by linarith
        subst ha1
        simp
  · simp only [Set.indicator_of_notMem hx, zero_mul]
    rcases ha.lt_or_eq with ha' | ha'
    · rw [Real.zero_rpow ha'.ne', zero_mul]
      exact mul_nonneg (Set.indicator_nonneg (fun y hy => hw.1 y hy) _) hc.le
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simp

theorem solution :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ γ : ℝ, 0 < γ → ∀ {n : ℕ} (h : Transcript n) (π : Ranking n)
      (s : ItemPair n), SortsCoords (barycenter (weightAfter γ h)) π →
      mass (weightAfter γ (h ++ [(π, s)])) ≤ ρ * mass (weightAfter γ h) := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 := Real.exp_pos (-1)
  refine ⟨1 - (1 - Real.exp (-1)) * Real.exp (-1), by nlinarith, ?_⟩
  intro γ hγ n h π s hsort
  set w := weightAfter γ h with hw_def
  set W := mass w with hW_def
  have hWpos : 0 < W := F3_mass_pos γ h
  obtain ⟨i, j, -, -, hij, hgap⟩ := F3_gap_pair π s
  have hcont : Continuous w := F3_weight_cont γ h
  have hcm : MeasurableSet (cube n) := by unfold cube; exact measurableSet_Icc
  set p : (Fin n → ℝ) → ℝ := fun x => (cube n).indicator w x * W⁻¹ with hp
  have hlc := lemma_4_2 γ hγ h
  have hmeas : Measurable p := (hcont.measurable.indicator hcm).mul_const _
  have hplc := F3_indicator_lc w hlc W⁻¹ (inv_pos.2 hWpos)
  have hmass : ∫ x, p x = 1 := by
    simp only [hp]
    rw [integral_mul_const, integral_indicator hcm]
    change W * W⁻¹ = 1
    exact mul_inv_cancel₀ hWpos.ne'
  have hpx : (fun x => p x • x) = (cube n).indicator (fun x => (w x * W⁻¹) • x) := by
    funext x
    by_cases hx : x ∈ cube n
    · simp [hp, Set.indicator_of_mem hx]
    · simp [hp, Set.indicator_of_notMem hx]
  have hvcont : Continuous (fun x : Fin n → ℝ => (w x * W⁻¹) • x) := by fun_prop
  have hvint : IntegrableOn (fun x : Fin n → ℝ => (w x * W⁻¹) • x) (cube n) := by
    unfold cube; exact hvcont.integrableOn_Icc
  have hint : Integrable (fun x => p x • x) := by
    rw [hpx]; exact hvint.integrable_indicator hcm
  have hbar : (∫ x, p x • x) = barycenter w := by
    rw [hpx, integral_indicator hcm]
    unfold barycenter
    rw [← integral_smul]
    congr 1
    funext x
    rw [smul_smul, mul_comm]
  set a : Fin n → ℝ := fun k => (if k = j then (1:ℝ) else 0) - (if k = i then 1 else 0) with ha
  have hsum : ∀ x : Fin n → ℝ, ∑ k, a k * x k = x j - x i := by
    intro x
    simp [ha, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have hc : (0:ℝ) ≤ ∑ k, a k * (∫ x, p x • x) k := by
    rw [hsum, hbar]
    have := hsort (le_of_lt hij)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    linarith
  have hG := UB.grunbaum p hmeas hplc hmass hint a 0 hc
  set H : Set (Fin n → ℝ) := {x | (0:ℝ) ≤ ∑ k, a k * x k} with hH
  have hHm : MeasurableSet H := (isClosed_le continuous_const (by fun_prop)).measurableSet
  set I := ∫ x in cube n, H.indicator w x with hI
  have hpH : ∫ x in H, p x = I * W⁻¹ := by
    simp only [hp]
    rw [integral_mul_const, setIntegral_indicator hcm, hI, setIntegral_indicator hHm,
      Set.inter_comm]
  rw [hpH] at hG
  have hIge : Real.exp (-1) * W ≤ I := by
    have := mul_le_mul_of_nonneg_right hG hWpos.le
    rwa [mul_assoc, inv_mul_cancel₀ hWpos.ne', mul_one] at this
  have hwint : IntegrableOn w (cube n) := F3_intOn w hcont
  have hpt : ∀ x, w x * Real.exp (-loss γ π s x) ≤ w x - (1 - Real.exp (-1)) * H.indicator w x := by
    intro x
    have hwx := F3_weight_pos γ h x
    by_cases hx : x ∈ H
    · rw [Set.indicator_of_mem hx]
      have hg : 0 ≤ gap π s x := by
        rw [hgap]; have : (0:ℝ) ≤ ∑ k, a k * x k := hx; rw [hsum] at this; linarith
      have hl : 1 ≤ loss γ π s x := by
        unfold loss
        refine le_trans ?_ (le_max_left _ _)
        have : 0 ≤ γ * n * gap π s x := by positivity
        linarith
      have : Real.exp (-loss γ π s x) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      nlinarith
    · rw [Set.indicator_of_notMem hx]
      have hl : 0 ≤ loss γ π s x := le_max_right _ _
      have : Real.exp (-loss γ π s x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
  have hnew : mass (weightAfter γ (h ++ [(π, s)])) ≤ W - (1 - Real.exp (-1)) * I := by
    rw [F3_weight_append]
    unfold mass
    have h1 : IntegrableOn (fun x => w x * Real.exp (-loss γ π s x)) (cube n) :=
      F3_intOn _ (hcont.mul (Real.continuous_exp.comp (F3_loss_cont γ π s).neg))
    have h2 : IntegrableOn (fun x => w x - (1 - Real.exp (-1)) * H.indicator w x) (cube n) :=
      hwint.sub ((hwint.indicator hHm).const_mul _)
    refine le_trans (setIntegral_mono h1 h2 hpt) (le_of_eq ?_)
    rw [integral_sub hwint ((hwint.indicator hHm).const_mul _), integral_const_mul]
    rfl
  have : 0 ≤ 1 - Real.exp (-1) := by linarith
  nlinarith
