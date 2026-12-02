-- Prove2me | solution 1 for TestableSanitization.Robust.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:44:39.271011+00:00
-- url     : https://prove2.me/submissions/1ce50100-70f8-4029-9c46-9d1bd3f8e47e

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory
namespace TestableSanitization.Robust

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    (∀ (n : ℕ) (V : Fin n → Ω → ℝ), 0 < n → (∀ i, Measurable (V i)) → iIndepFun V P →
      (∀ i, ∀ᵐ ω ∂P, 0 ≤ V i ω ∧ V i ω ≤ 1) →
      ∀ t : ℝ, 0 < t →
        P {ω | t < |(∑ i, V i ω) / n - ∫ ω', (∑ i, V i ω') / n ∂P|} ≤
          ENNReal.ofReal (2 * Real.exp (-2 * n * t ^ 2))) ∧
    (∀ (n : ℕ) (V : Fin n → Ω → ℝ) (p : ℝ), 0 < n → (∀ i, Measurable (V i)) → iIndepFun V P →
      (∀ i, ∀ᵐ ω ∂P, V i ω = 0 ∨ V i ω = 1) → (∀ i, ∫ ω, V i ω ∂P = p) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        P {ω | (∑ i, V i ω) / n ≤ (1 - t) * p} ≤ ENNReal.ofReal (Real.exp (-(n * p * t ^ 2 / 2))) ∧
        P {ω | (1 + t) * p ≤ (∑ i, V i ω) / n} ≤
          ENNReal.ofReal (Real.exp (-(n * p * t ^ 2 / (2 + t))))) ∧
    (∀ (n : ℕ) (V : Fin n → Ω → ℝ) (p : ℝ), 0 < n → 0 ≤ p → p ≤ 1 → (∀ i, Measurable (V i)) →
      iIndepFun V P → (∀ i, ∀ᵐ ω ∂P, V i ω = 0 ∨ V i ω = 1) → (∀ i, p ≤ ∫ ω, V i ω ∂P) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        P {ω | (∑ i, V i ω) / n ≤ (1 - t) * p} ≤ ENNReal.ofReal (Real.exp (-(n * p * t ^ 2 / 2)))) ∧
    (∀ (n : ℕ) (V : Fin n → Ω → ℝ) (p : ℝ), 0 < n → 0 ≤ p → p ≤ 1 → (∀ i, Measurable (V i)) →
      iIndepFun V P → (∀ i, ∀ᵐ ω ∂P, V i ω = 0 ∨ V i ω = 1) → (∀ i, ∫ ω, V i ω ∂P ≤ p) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        P {ω | (1 + t) * p ≤ (∑ i, V i ω) / n} ≤
          ENNReal.ofReal (Real.exp (-(n * p * t ^ 2 / (2 + t))))) ∧
    (∀ (Y : Ω → ℝ) (a : ℝ), Measurable Y → (∀ ω, 0 ≤ Y ω) → 0 < a →
      P {ω | a < Y ω} ≤ (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) / ENNReal.ofReal a)  := by
  classical
  have hconv : ∀ (S : Set Ω) (B : ℝ), P.real S ≤ B → P S ≤ ENNReal.ofReal B := by
    intro S B h
    calc P S = ENNReal.ofReal (P.real S) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal h
  have hint01 : ∀ (f : Ω → ℝ), Measurable f → (∀ᵐ ω ∂P, 0 ≤ f ω ∧ f ω ≤ 1) → Integrable f P := by
    intro f hf h
    refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
    filter_upwards [h] with ω hω
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hω.1, hω.2]
  have part1 : ∀ (n : ℕ) (V : Fin n → Ω → ℝ), 0 < n → (∀ i, Measurable (V i)) → iIndepFun V P →
      (∀ i, ∀ᵐ ω ∂P, 0 ≤ V i ω ∧ V i ω ≤ 1) →
      ∀ t : ℝ, 0 < t →
        P {ω | t < |(∑ i, V i ω) / n - ∫ ω', (∑ i, V i ω') / n ∂P|} ≤
          ENNReal.ofReal (2 * Real.exp (-2 * n * t ^ 2)) := by
    intro n V hn hVm hind hV t ht
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hVi : ∀ i, Integrable (V i) P := fun i => hint01 _ (hVm i) (hV i)
    set c₀ : NNReal := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 with hc₀def
    have hc₀ : (c₀ : ℝ) = 1 / 4 := by simp [hc₀def]; norm_num
    have hY : ∀ i, HasSubgaussianMGF (fun ω => V i ω - ∫ ω', V i ω' ∂P) c₀ P := by
      intro i
      exact hasSubgaussianMGF_of_mem_Icc (μ := P) (X := V i) (a := 0) (b := 1) (hVm i).aemeasurable
        ((hV i).mono fun ω h => ⟨h.1, h.2⟩)
    have hYind : iIndepFun (fun i ω => V i ω - ∫ ω', V i ω' ∂P) P :=
      hind.comp (fun i x => x - ∫ ω', V i ω' ∂P) (fun i => measurable_id.sub_const _)
    have hYnind : iIndepFun (fun i ω => -(V i ω - ∫ ω', V i ω' ∂P)) P :=
      hind.comp (fun i x => -(x - ∫ ω', V i ω' ∂P)) (fun i => (measurable_id.sub_const _).neg)
    have hYn : ∀ i, HasSubgaussianMGF (fun ω => -(V i ω - ∫ ω', V i ω' ∂P)) c₀ P := fun i => (hY i).neg
    have e2 : ((∑ i ∈ (Finset.univ : Finset (Fin n)), c₀ : NNReal) : ℝ) = (n : ℝ) * (1 / 4) := by
      rw [NNReal.coe_sum]; simp [hc₀]
    have hexp : Real.exp (-(n * t) ^ 2 / (2 * ((n : ℝ) * (1 / 4)))) = Real.exp (-2 * n * t ^ 2) := by
      congr 1; field_simp; ring
    have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (X := fun i ω => V i ω - ∫ ω', V i ω' ∂P) hYind
      (c := fun _ => c₀) (s := Finset.univ) (fun i _ => hY i) (ε := n * t) (by positivity)
    have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (X := fun i ω => -(V i ω - ∫ ω', V i ω' ∂P)) hYnind
      (c := fun _ => c₀) (s := Finset.univ) (fun i _ => hYn i) (ε := n * t) (by positivity)
    rw [e2, hexp] at h1 h2
    have hmeanS : ∫ ω', (∑ i, V i ω') / n ∂P = (∑ i, ∫ ω', V i ω' ∂P) / n := by
      rw [integral_div, integral_finset_sum _ (fun i _ => hVi i)]
    have hsub : {ω | t < |(∑ i, V i ω) / n - ∫ ω', (∑ i, V i ω') / n ∂P|} ⊆
        {ω | (n : ℝ) * t ≤ ∑ i, (V i ω - ∫ ω', V i ω' ∂P)} ∪
        {ω | (n : ℝ) * t ≤ ∑ i, -(V i ω - ∫ ω', V i ω' ∂P)} := by
      intro ω hω
      have hω' : t < |(∑ i, V i ω) / n - ∫ ω', (∑ i, V i ω') / n ∂P| := hω
      rw [hmeanS] at hω'
      have e : (∑ i, V i ω) / n - (∑ i, ∫ ω', V i ω' ∂P) / n = (∑ i, (V i ω - ∫ ω', V i ω' ∂P)) / n := by
        rw [Finset.sum_sub_distrib]; ring
      rw [e] at hω'
      rcases lt_abs.1 hω' with h | h
      · left
        show (n : ℝ) * t ≤ ∑ i, (V i ω - ∫ ω', V i ω' ∂P)
        rw [lt_div_iff₀ hnR] at h; linarith
      · right
        show (n : ℝ) * t ≤ ∑ i, -(V i ω - ∫ ω', V i ω' ∂P)
        rw [Finset.sum_neg_distrib]
        have h' : (∑ i, (V i ω - ∫ ω', V i ω' ∂P)) / n < -t := by linarith
        rw [div_lt_iff₀ hnR] at h'
        linarith
    calc P {ω | t < |(∑ i, V i ω) / n - ∫ ω', (∑ i, V i ω') / n ∂P|}
        ≤ P ({ω | (n : ℝ) * t ≤ ∑ i, (V i ω - ∫ ω', V i ω' ∂P)} ∪
          {ω | (n : ℝ) * t ≤ ∑ i, -(V i ω - ∫ ω', V i ω' ∂P)}) := measure_mono hsub
      _ ≤ P {ω | (n : ℝ) * t ≤ ∑ i, (V i ω - ∫ ω', V i ω' ∂P)} + P {ω | (n : ℝ) * t ≤ ∑ i, -(V i ω - ∫ ω', V i ω' ∂P)} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-2 * n * t ^ 2)) + ENNReal.ofReal (Real.exp (-2 * n * t ^ 2)) :=
          add_le_add (hconv _ _ h1) (hconv _ _ h2)
      _ = ENNReal.ofReal (2 * Real.exp (-2 * n * t ^ 2)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
          congr 1; ring
  have part5 : ∀ (Y : Ω → ℝ) (a : ℝ), Measurable Y → (∀ ω, 0 ≤ Y ω) → 0 < a →
      P {ω | a < Y ω} ≤ (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) / ENNReal.ofReal a := by
    intro Y a hY hY0 ha
    have hsub : {ω | a < Y ω} ⊆ {ω | ENNReal.ofReal a ≤ ENNReal.ofReal (Y ω)} :=
      fun ω h => ENNReal.ofReal_le_ofReal (le_of_lt h)
    exact (measure_mono hsub).trans (meas_ge_le_lintegral_div (hY.ennreal_ofReal.aemeasurable)
      (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top)
  have calcC : ∀ u : ℝ, 0 ≤ u → 2 * u / (2 + u) ≤ Real.log (1 + u) := by
    intro u hu
    have hmono : MonotoneOn (fun x : ℝ => Real.log (1 + x) - 2 * x / (2 + x)) (Set.Ici 0) := by
      have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => Real.log (1 + x) - 2 * x / (2 + x))
          (1 / (1 + x) - 4 / (2 + x) ^ 2) x := by
        intro x hx
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
        have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
          have := h1.log (by positivity)
          simpa using this
        have h5 : HasDerivAt (fun x : ℝ => 2 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 2
        have h6a : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
          simpa using (hasDerivAt_id' x).const_mul 2
        have h6 := h6a.div h5 (by positivity)
        have hx1 : (1 + x) ≠ 0 := by positivity
        have hx2 : (2 + x) ≠ 0 := by positivity
        exact (h2.sub h6).congr_deriv (by field_simp; ring)
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro x hx
        have hx' : 0 ≤ x := hx
        refine ContinuousAt.continuousWithinAt ?_
        have h7 : ContinuousAt (fun x : ℝ => Real.log (1 + x)) x :=
          (Real.continuousAt_log (by positivity)).comp (continuousAt_const.add continuousAt_id)
        have h8 : ContinuousAt (fun x : ℝ => 2 * x / (2 + x)) x :=
          (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) (by positivity)
        exact h7.sub h8
      · intro x hx
        rw [interior_Ici] at hx
        exact (hderiv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hderiv x hx).deriv]
        have hx' : (0 : ℝ) < x := hx
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg x]
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
    simp at this
    linarith
  have calcL : ∀ u : ℝ, 0 ≤ u → u < 1 → u ^ 2 / 2 ≤ (1 - u) * Real.log (1 - u) + u := by
    intro u hu hu1
    have hmono : MonotoneOn (fun x : ℝ => (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2) (Set.Ico 0 1) := by
      have hderiv : ∀ x : ℝ, x < 1 → HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2)
          (-Real.log (1 - x) - x) x := by
        intro x hx
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id' x).const_sub 1
        have hx1 : (1 - x) ≠ 0 := by linarith
        have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x := by
          have := h1.log hx1
          simpa using this
        have h3 := h1.mul h2
        have h4 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - x) x := by
          have := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2))
          exact this.congr_deriv (by simp)
        have h5 := (h3.add h4)
        have e : (fun x : ℝ => (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2)
            = (fun x : ℝ => (1 - x) * Real.log (1 - x) + (x - x ^ 2 / 2)) := by funext x; ring
        rw [e]
        exact h5.congr_deriv (by field_simp; ring)
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro x hx
        have hx1 : x < 1 := hx.2
        refine ContinuousAt.continuousWithinAt ?_
        exact (hderiv x hx1).continuousAt
      · intro x hx
        rw [interior_Ico] at hx
        exact (hderiv x hx.2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hderiv x hx.2).deriv]
        have := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith [hx.2])
        linarith
    have := hmono (show (0 : ℝ) ∈ Set.Ico 0 1 by simp) (show u ∈ Set.Ico 0 1 from ⟨hu, hu1⟩) hu
    simp at this
    linarith
  have hmgfi : ∀ (V : Ω → ℝ), Measurable V → (∀ᵐ ω ∂P, V ω = 0 ∨ V ω = 1) → ∀ s : ℝ,
      mgf V P s = 1 + (∫ ω, V ω ∂P) * (Real.exp s - 1) := by
    intro V hVm hV s
    have hVi : Integrable V P := hint01 V hVm (hV.mono fun ω h => by rcases h with h | h <;> simp [h])
    unfold mgf
    have e : ∫ ω, Real.exp (s * V ω) ∂P = ∫ ω, (1 + V ω * (Real.exp s - 1)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hV] with ω h
      rcases h with h | h <;> simp [h]
    rw [e, integral_add (integrable_const _) (hVi.mul_const _), integral_const, integral_mul_const]
    simp
  have hVnn : ∀ (V : Ω → ℝ), (∀ᵐ ω ∂P, V ω = 0 ∨ V ω = 1) → ∀ᵐ ω ∂P, 0 ≤ V ω ∧ V ω ≤ 1 :=
    fun V h => h.mono fun ω h => by rcases h with h | h <;> simp [h]
  have LOW : ∀ (n : ℕ) (V : Fin n → Ω → ℝ) (p : ℝ), 0 < n → 0 ≤ p → (∀ i, Measurable (V i)) →
      iIndepFun V P → (∀ i, ∀ᵐ ω ∂P, V i ω = 0 ∨ V i ω = 1) → (∀ i, p ≤ ∫ ω, V i ω ∂P) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      P {ω | (∑ i, V i ω) / n ≤ (1 - t) * p} ≤ ENNReal.ofReal (Real.exp (-(n * p * t ^ 2 / 2))) := by
    intro n V p hn hp0 hVm hind hV hmean t ht ht1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have key : ∀ s : ℝ, 0 ≤ s → P.real {ω | ∑ i, V i ω ≤ (1 - t) * n * p}
        ≤ Real.exp (s * ((1 - t) * n * p) + n * p * (Real.exp (-s) - 1)) := by
      intro s hs
      have hint : Integrable (fun ω => Real.exp ((-s) * ∑ i, V i ω)) P := by
        refine Integrable.of_bound ?_ 1 ?_
        · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
            (Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hVm i).aestronglyMeasurable))
        · filter_upwards [ae_all_iff.2 (fun i => hVnn (V i) (hV i))] with ω h
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          have : 0 ≤ ∑ i, V i ω := Finset.sum_nonneg (fun i _ => (h i).1)
          nlinarith
      have hch := measure_le_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ i, V i ω) ((1 - t) * n * p)
        (t := -s) (by linarith) hint
      have hmg : mgf (fun ω => ∑ i, V i ω) P (-s) ≤ Real.exp (n * p * (Real.exp (-s) - 1)) := by
        have e : (fun ω => ∑ i, V i ω) = ∑ i, V i := by funext ω; simp
        rw [e, hind.mgf_sum hVm Finset.univ]
        calc ∏ i, mgf (V i) P (-s) ≤ ∏ i : Fin n, Real.exp (p * (Real.exp (-s) - 1)) := by
              refine Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => ?_)
              rw [hmgfi (V i) (hVm i) (hV i)]
              have hq := hmean i
              have hneg : Real.exp (-s) - 1 ≤ 0 := by
                have := Real.exp_le_one_iff.2 (show -s ≤ 0 by linarith); linarith
              calc 1 + (∫ ω, V i ω ∂P) * (Real.exp (-s) - 1)
                  ≤ Real.exp ((∫ ω, V i ω ∂P) * (Real.exp (-s) - 1)) := by
                    linarith [Real.add_one_le_exp ((∫ ω, V i ω ∂P) * (Real.exp (-s) - 1))]
                _ ≤ Real.exp (p * (Real.exp (-s) - 1)) := Real.exp_le_exp.2 (by nlinarith)
          _ = Real.exp (n * p * (Real.exp (-s) - 1)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
              congr 1; ring
      calc P.real {ω | ∑ i, V i ω ≤ (1 - t) * n * p}
          ≤ Real.exp (-(-s) * ((1 - t) * n * p)) * mgf (fun ω => ∑ i, V i ω) P (-s) := hch
        _ ≤ Real.exp (-(-s) * ((1 - t) * n * p)) * Real.exp (n * p * (Real.exp (-s) - 1)) :=
            mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le
        _ = Real.exp (s * ((1 - t) * n * p) + n * p * (Real.exp (-s) - 1)) := by
            rw [← Real.exp_add]; congr 1; ring
    have hevent : {ω | (∑ i, V i ω) / n ≤ (1 - t) * p} = {ω | ∑ i, V i ω ≤ (1 - t) * n * p} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [div_le_iff₀ hnR]
      constructor <;> intro h <;> linarith
    rw [hevent]
    apply hconv
    have hnp : 0 ≤ (n : ℝ) * p := by positivity
    rcases ht1.eq_or_lt with h1 | h1
    · subst h1
      refine (key (Real.log 2) (Real.log_nonneg (by norm_num))).trans (Real.exp_le_exp.2 ?_)
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      nlinarith
    · have h1t : 0 < 1 - t := by linarith
      have hs0 : 0 ≤ -Real.log (1 - t) := by
        have := Real.log_nonpos h1t.le (by linarith)
        linarith
      refine (key (-Real.log (1 - t)) hs0).trans (Real.exp_le_exp.2 ?_)
      rw [neg_neg, Real.exp_log h1t]
      have := mul_le_mul_of_nonneg_left (calcL t ht.le h1) hnp
      nlinarith
  have UP : ∀ (n : ℕ) (V : Fin n → Ω → ℝ) (p : ℝ), 0 < n → 0 ≤ p → (∀ i, Measurable (V i)) →
      iIndepFun V P → (∀ i, ∀ᵐ ω ∂P, V i ω = 0 ∨ V i ω = 1) → (∀ i, ∫ ω, V i ω ∂P ≤ p) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
      P {ω | (1 + t) * p ≤ (∑ i, V i ω) / n} ≤ ENNReal.ofReal (Real.exp (-(n * p * t ^ 2 / (2 + t)))) := by
    intro n V p hn hp0 hVm hind hV hmean t ht ht1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have key : ∀ s : ℝ, 0 ≤ s → P.real {ω | (1 + t) * n * p ≤ ∑ i, V i ω}
        ≤ Real.exp (-s * ((1 + t) * n * p) + n * p * (Real.exp s - 1)) := by
      intro s hs
      have hint : Integrable (fun ω => Real.exp (s * ∑ i, V i ω)) P := by
        refine Integrable.of_bound ?_ (Real.exp (s * n)) ?_
        · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
            (Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hVm i).aestronglyMeasurable))
        · filter_upwards [ae_all_iff.2 (fun i => hVnn (V i) (hV i))] with ω h
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.2
          have : ∑ i, V i ω ≤ n := by
            calc ∑ i, V i ω ≤ ∑ i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (h i).2)
              _ = n := by simp
          nlinarith
      have hch := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ i, V i ω) ((1 + t) * n * p)
        (t := s) hs hint
      have hmg : mgf (fun ω => ∑ i, V i ω) P s ≤ Real.exp (n * p * (Real.exp s - 1)) := by
        have e : (fun ω => ∑ i, V i ω) = ∑ i, V i := by funext ω; simp
        rw [e, hind.mgf_sum hVm Finset.univ]
        calc ∏ i, mgf (V i) P s ≤ ∏ i : Fin n, Real.exp (p * (Real.exp s - 1)) := by
              refine Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => ?_)
              rw [hmgfi (V i) (hVm i) (hV i)]
              have hq := hmean i
              have hpos : 0 ≤ Real.exp s - 1 := by
                have := Real.one_le_exp hs; linarith
              calc 1 + (∫ ω, V i ω ∂P) * (Real.exp s - 1)
                  ≤ Real.exp ((∫ ω, V i ω ∂P) * (Real.exp s - 1)) := by
                    linarith [Real.add_one_le_exp ((∫ ω, V i ω ∂P) * (Real.exp s - 1))]
                _ ≤ Real.exp (p * (Real.exp s - 1)) := Real.exp_le_exp.2 (by nlinarith)
          _ = Real.exp (n * p * (Real.exp s - 1)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
              congr 1; ring
      calc P.real {ω | (1 + t) * n * p ≤ ∑ i, V i ω}
          ≤ Real.exp (-s * ((1 + t) * n * p)) * mgf (fun ω => ∑ i, V i ω) P s := hch
        _ ≤ Real.exp (-s * ((1 + t) * n * p)) * Real.exp (n * p * (Real.exp s - 1)) :=
            mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le
        _ = Real.exp (-s * ((1 + t) * n * p) + n * p * (Real.exp s - 1)) := by
            rw [← Real.exp_add]
    have hevent : {ω | (1 + t) * p ≤ (∑ i, V i ω) / n} = {ω | (1 + t) * n * p ≤ ∑ i, V i ω} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      rw [le_div_iff₀ hnR]
      constructor <;> intro h <;> linarith
    rw [hevent]
    apply hconv
    have hnp : 0 ≤ (n : ℝ) * p := by positivity
    have h1t : 0 < 1 + t := by linarith
    have hs0 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    refine (key (Real.log (1 + t)) hs0).trans (Real.exp_le_exp.2 ?_)
    rw [Real.exp_log h1t]
    have hL := calcC t ht.le
    have h2t : (0 : ℝ) < 2 + t := by linarith
    have hL2 : t + t ^ 2 / (2 + t) ≤ (1 + t) * Real.log (1 + t) := by
      have : (1 + t) * (2 * t / (2 + t)) = t + t ^ 2 / (2 + t) := by field_simp; ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hL h1t.le
    have := mul_le_mul_of_nonneg_left hL2 hnp
    have e : (n : ℝ) * p * (t ^ 2 / (2 + t)) = n * p * t ^ 2 / (2 + t) := by ring
    nlinarith
  refine ⟨part1, ?_, ?_, ?_, part5⟩
  · intro n V p hn hVm hind hV hmean t ht ht1
    have hp0 : 0 ≤ p := by
      rw [← hmean ⟨0, hn⟩]
      exact integral_nonneg_of_ae ((hVnn _ (hV _)).mono fun ω h => h.1)
    exact ⟨LOW n V p hn hp0 hVm hind hV (fun i => (hmean i).ge) t ht ht1,
      UP n V p hn hp0 hVm hind hV (fun i => (hmean i).le) t ht ht1⟩
  · intro n V p hn hp0 hp1 hVm hind hV hmean t ht ht1
    exact LOW n V p hn hp0 hVm hind hV hmean t ht ht1
  · intro n V p hn hp0 hp1 hVm hind hV hmean t ht ht1
    exact UP n V p hn hp0 hVm hind hV hmean t ht ht1


end TestableSanitization.Robust

