-- Prove2me | solution 1 for CovariateSAA.theorem_5_er_saa_consistency
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:18:35.807645+00:00
-- url     : https://prove2.me/submissions/dfdf17bb-4edf-4bea-b84b-1323484559c4

import Mathlib
import Definitions.hex_84.hex_65.Def_ResidualsDRO_Wass_Setting
import Definitions.hex_67.hex_fa.Def_CovariateSAA_Assumptions

open CovariateSAA MeasureTheory Filter Topology

lemma proj_nonexp_aux {dy : ℕ} (𝒴 : Set (Vec dy)) (proj : Vec dy → Vec dy)
    (h𝒴 : Convex ℝ 𝒴) (hproj : ResidualsDRO.Wass.IsNearestPointProj 𝒴 proj)
    (v y : Vec dy) (hy : y ∈ 𝒴) : ‖proj v - y‖ ≤ ‖v - y‖ := by
  obtain ⟨hp, hmin⟩ := hproj v
  have hne : Nonempty 𝒴 := ⟨⟨y, hy⟩⟩
  have heq : ‖v - proj v‖ = ⨅ w : 𝒴, ‖v - (w : Vec dy)‖ := by
    apply le_antisymm
    · exact le_ciInf (fun w => hmin w w.2)
    · exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨proj v, hp⟩ : 𝒴)
  have key := (norm_eq_iInf_iff_real_inner_le_zero h𝒴 hp).1 heq y hy
  have h1 : ‖v - y‖ ^ 2 = ‖v - proj v‖ ^ 2 + ‖proj v - y‖ ^ 2
      + 2 * inner ℝ (v - proj v) (proj v - y) := by
    have : v - y = (v - proj v) + (proj v - y) := by abel
    rw [this, norm_add_sq_real]; ring
  have h2 : inner ℝ (v - proj v) (proj v - y) = - inner ℝ (v - proj v) (y - proj v) := by
    rw [← inner_neg_right]; congr 1; abel
  have h3 : ‖proj v - y‖ ^ 2 ≤ ‖v - y‖ ^ 2 := by nlinarith [sq_nonneg ‖v - proj v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h3

theorem lemma1_det {dx dy dz : ℕ} {Ω : Type*} (D : Data dx dy Ω) (c : Vec dz → Vec dy → ℝ)
    (Z : Set (Vec dz)) (𝒴 : Set (Vec dy)) (proj : Vec dy → Vec dy)
    (h𝒴 : Convex ℝ 𝒴) (hproj : ResidualsDRO.Wass.IsNearestPointProj 𝒴 proj)
    (L : Vec dz → ℝ) (hA1 : Assumption1 c Z 𝒴 L)
    (x : Vec dx) (n : ℕ) (ω : Ω) (hFI : ∀ i : Fin n, fiScenario D x ω i ∈ 𝒴) :
    ∀ z ∈ Z, |gER D c proj x n ω z - gFI D c x n ω z| ≤
      sSup (L '' Z) * empMean n (fun i => ‖epsTilde D x n ω i‖) := by
  intro z hz
  obtain ⟨hbdd, hL0, hlip⟩ := hA1
  have hLz : L z ≤ sSup (L '' Z) := le_csSup hbdd ⟨z, hz, rfl⟩
  have hterm : ∀ i : Fin n, |c z (proj (erScenario D x n ω i)) - c z (fiScenario D x ω i)| ≤
      L z * ‖epsTilde D x n ω i‖ := by
    intro i
    have hp := (hproj (erScenario D x n ω i)).1
    calc _ ≤ L z * ‖proj (erScenario D x n ω i) - fiScenario D x ω i‖ := hlip z hz _ (hFI i) _ hp
      _ ≤ L z * ‖epsTilde D x n ω i‖ := by
        apply mul_le_mul_of_nonneg_left _ (hL0 z hz)
        exact proj_nonexp_aux 𝒴 proj h𝒴 hproj _ _ (hFI i)
  unfold gER gFI empMean
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  calc (n:ℝ)⁻¹ * |∑ i, (c z (proj (erScenario D x n ω i)) - c z (fiScenario D x ω i))|
      ≤ (n:ℝ)⁻¹ * ∑ i, L z * ‖epsTilde D x n ω i‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
    _ ≤ (n:ℝ)⁻¹ * ∑ i, sSup (L '' Z) * ‖epsTilde D x n ω i‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right hLz (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring


lemma empMean_cs {n : ℕ} (a b : Fin n → ℝ) :
    empMean n (fun i => a i * b i) ≤
      Real.sqrt (empMean n (fun i => a i ^ 2)) * Real.sqrt (empMean n (fun i => b i ^ 2)) := by
  unfold empMean
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (∑ i, a i * b i) ≤ Real.sqrt ((∑ i, a i ^ 2) * (∑ i, b i ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [Real.sqrt_mul (by positivity)] at h1
  have e : Real.sqrt ((n:ℝ)⁻¹ * ∑ i, a i ^ 2) * Real.sqrt ((n:ℝ)⁻¹ * ∑ i, b i ^ 2)
      = (n:ℝ)⁻¹ * (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have : Real.sqrt (n:ℝ)⁻¹ * Real.sqrt (n:ℝ)⁻¹ = (n:ℝ)⁻¹ := Real.mul_self_sqrt (by positivity)
    calc _ = (Real.sqrt (n:ℝ)⁻¹ * Real.sqrt (n:ℝ)⁻¹) * (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2)) := by ring
      _ = _ := by rw [this]
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma empMean_add {n : ℕ} (a b : Fin n → ℝ) :
    empMean n (fun i => a i + b i) = empMean n a + empMean n b := by
  unfold empMean; rw [Finset.sum_add_distrib]; ring

lemma empMean_const_mul {n : ℕ} (c : ℝ) (a : Fin n → ℝ) :
    empMean n (fun i => c * a i) = c * empMean n a := by
  unfold empMean; rw [← Finset.mul_sum]; ring

lemma empMean_mono {n : ℕ} {a b : Fin n → ℝ} (h : ∀ i, a i ≤ b i) :
    empMean n a ≤ empMean n b := by
  unfold empMean
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

lemma empMean_nonneg {n : ℕ} {a : Fin n → ℝ} (h : ∀ i, 0 ≤ a i) : 0 ≤ empMean n a := by
  unfold empMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => h i)

lemma sqrt_sq_prod {n : ℕ} (s t : Fin n → ℝ) :
    Real.sqrt (empMean n (fun i => (s i * t i) ^ 2)) ≤
      empMean n (fun i => s i ^ 4) ^ ((1:ℝ)/4) * empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4) := by
  have h := empMean_cs (n := n) (fun i => s i ^ 2) (fun i => t i ^ 2)
  have h' : empMean n (fun i => (s i * t i) ^ 2) ≤
      Real.sqrt (empMean n (fun i => s i ^ 4)) * Real.sqrt (empMean n (fun i => t i ^ 4)) := by
    have e1 : (fun i => (s i * t i) ^ 2) = fun i => s i ^ 2 * t i ^ 2 := by funext i; ring
    have e2 : (fun i => s i ^ 4) = fun i => (s i ^ 2) ^ 2 := by funext i; ring
    have e3 : (fun i => t i ^ 4) = fun i => (t i ^ 2) ^ 2 := by funext i; ring
    rw [e1, e2, e3]; exact h
  have e : ∀ x : ℝ, 0 ≤ x → Real.sqrt (Real.sqrt x) = x ^ ((1:ℝ)/4) := by
    intro x hx
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num
  have h0 : 0 ≤ empMean n (fun i => s i ^ 4) := empMean_nonneg fun i => by positivity
  have h0' : 0 ≤ empMean n (fun i => t i ^ 4) := empMean_nonneg fun i => by positivity
  calc _ ≤ Real.sqrt (Real.sqrt (empMean n (fun i => s i ^ 4)) * Real.sqrt (empMean n (fun i => t i ^ 4))) :=
        Real.sqrt_le_sqrt h'
    _ = _ := by rw [Real.sqrt_mul (Real.sqrt_nonneg _), e _ h0, e _ h0']

lemma eps_pointwise {dx dy : ℕ} {Ω : Type*} (D : Data dx dy Ω) (x : Vec dx) (n : ℕ)
    (ω : Ω) (i : Fin n) (hQ : IsUnit (D.Qstar (D.xs i ω))) :
    ‖epsTilde D x n ω i‖ ≤
      ‖D.fhat n ω x - D.fstar x‖ + ‖D.Qhat n ω x - D.Qstar x‖ * ‖D.eps i ω‖ +
      ‖D.Qhat n ω x‖ *
        (‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ *
            ‖D.Qstar (D.xs i ω)‖ * ‖D.eps i ω‖ +
          ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖ *
            ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖) := by
  set Rh := Ring.inverse (D.Qhat n ω (D.xs i ω)) with hRh
  set Rs := Ring.inverse (D.Qstar (D.xs i ω)) with hRs
  set Qi := D.Qstar (D.xs i ω) with hQi
  have hRQ : Rs * Qi = 1 := Ring.inverse_mul_cancel _ hQ
  set e := D.eps i ω
  have h1 : CovariateSAA.residual D n ω i - e = Rh (D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)) +
      (Rh - Rs) (Qi e) := by
    have : e = Rs (Qi e) := by
      have := congrArg (fun T : Vec dy →L[ℝ] Vec dy => T e) hRQ
      simpa using this.symm
    unfold CovariateSAA.residual yobs
    rw [← hRh]
    conv_lhs => rw [this]
    simp only [map_add, map_sub, ContinuousLinearMap.sub_apply]
    have hq : D.Qstar (D.xs i ω) (D.eps i ω) = Qi e := rfl
    rw [hq]
    abel
  have h2 : epsTilde D x n ω i = (D.fhat n ω x - D.fstar x) + (D.Qhat n ω x - D.Qstar x) e +
      D.Qhat n ω x (CovariateSAA.residual D n ω i - e) := by
    unfold epsTilde erScenario fiScenario
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [h2, h1]
  have b1 : ‖(Rh - Rs) (Qi e)‖ ≤ ‖Rh - Rs‖ * ‖Qi‖ * ‖e‖ := by
    calc _ ≤ ‖Rh - Rs‖ * ‖Qi e‖ := (Rh - Rs).le_opNorm _
      _ ≤ ‖Rh - Rs‖ * (‖Qi‖ * ‖e‖) := by gcongr; exact Qi.le_opNorm _
      _ = _ := by ring
  have b2 : ‖Rh (D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω))‖ ≤
      ‖Rh‖ * ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ := Rh.le_opNorm _
  have b3 : ‖(D.Qhat n ω x - D.Qstar x) e‖ ≤ ‖D.Qhat n ω x - D.Qstar x‖ * ‖e‖ :=
    (D.Qhat n ω x - D.Qstar x).le_opNorm _
  have b4 : ‖D.Qhat n ω x (Rh (D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)) + (Rh - Rs) (Qi e))‖ ≤
      ‖D.Qhat n ω x‖ * (‖Rh - Rs‖ * ‖Qi‖ * ‖e‖ + ‖Rh‖ * ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖) := by
    refine (D.Qhat n ω x).le_opNorm _ |>.trans ?_
    gcongr
    exact (norm_add_le _ _).trans (by linarith)
  calc _ ≤ ‖(D.fhat n ω x - D.fstar x) + (D.Qhat n ω x - D.Qstar x) e‖ + _ := norm_add_le _ _
    _ ≤ ‖D.fhat n ω x - D.fstar x‖ + ‖(D.Qhat n ω x - D.Qstar x) e‖ + _ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by gcongr

theorem lemma2_het {dx dy : ℕ} {Ω : Type*} (D : Data dx dy Ω) (x : Vec dx) (n : ℕ)
    (ω : Ω) (hQ : ∀ i : Fin n, IsUnit (D.Qstar (D.xs i ω))) :
    empMean n (fun i => ‖epsTilde D x n ω i‖) ≤
      ‖D.fhat n ω x - D.fstar x‖ +
      ‖D.Qhat n ω x - D.Qstar x‖ * empMean n (fun i => ‖D.eps i ω‖) +
      ‖D.Qhat n ω x‖ *
        Real.sqrt (empMean n (fun i =>
          ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) *
        empMean n (fun i => ‖D.Qstar (D.xs i ω)‖ ^ 4) ^ ((1 : ℝ) / 4) *
        empMean n (fun i => ‖D.eps i ω‖ ^ 4) ^ ((1 : ℝ) / 4) +
      ‖D.Qhat n ω x‖ *
        Real.sqrt (empMean n (fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖ ^ 2)) *
        Real.sqrt (empMean n (fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ ^ 2)) := by
  set r : Fin n → ℝ := fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖
  set s : Fin n → ℝ := fun i => ‖D.Qstar (D.xs i ω)‖
  set t : Fin n → ℝ := fun i => ‖D.eps i ω‖
  set u : Fin n → ℝ := fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖
  set w : Fin n → ℝ := fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖
  have hp := fun i => eps_pointwise D x n ω i (hQ i)
  have step1 : empMean n (fun i => ‖epsTilde D x n ω i‖) ≤
      empMean n (fun i => ‖D.fhat n ω x - D.fstar x‖ + (‖D.Qhat n ω x - D.Qstar x‖ * t i +
        ‖D.Qhat n ω x‖ * (r i * s i * t i + u i * w i))) :=
    empMean_mono fun i => by have := hp i; simp only [r, s, t, u, w]; linarith
  rw [empMean_add, empMean_add, empMean_const_mul, empMean_const_mul, empMean_add] at step1
  have hc : empMean n (fun _ => ‖D.fhat n ω x - D.fstar x‖) ≤ ‖D.fhat n ω x - D.fstar x‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [empMean]
    · unfold empMean; simp; field_simp; rfl
  have cs1 : empMean n (fun i => u i * w i) ≤ Real.sqrt (empMean n (fun i => u i ^ 2)) *
      Real.sqrt (empMean n (fun i => w i ^ 2)) := empMean_cs u w
  have cs2 : empMean n (fun i => r i * s i * t i) ≤ Real.sqrt (empMean n (fun i => r i ^ 2)) *
      (empMean n (fun i => s i ^ 4) ^ ((1:ℝ)/4) * empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4)) := by
    calc _ = empMean n (fun i => r i * (s i * t i)) := by unfold empMean; simp [mul_assoc]
      _ ≤ Real.sqrt (empMean n (fun i => r i ^ 2)) * Real.sqrt (empMean n (fun i => (s i * t i) ^ 2)) :=
          empMean_cs r _
      _ ≤ _ := by gcongr; exact sqrt_sq_prod s t
  have hB := norm_nonneg (D.Qhat n ω x)
  have : ‖D.Qhat n ω x‖ * empMean n (fun i => r i * s i * t i) +
      ‖D.Qhat n ω x‖ * empMean n (fun i => u i * w i) ≤
      ‖D.Qhat n ω x‖ * (Real.sqrt (empMean n (fun i => r i ^ 2)) *
      (empMean n (fun i => s i ^ 4) ^ ((1:ℝ)/4) * empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4))) +
      ‖D.Qhat n ω x‖ * (Real.sqrt (empMean n (fun i => u i ^ 2)) *
      Real.sqrt (empMean n (fun i => w i ^ 2))) := by
    gcongr
  have e1 : ‖D.Qhat n ω x‖ * Real.sqrt (empMean n fun i => r i ^ 2) *
        empMean n (fun i => s i ^ 4) ^ ((1:ℝ)/4) * empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4) =
      ‖D.Qhat n ω x‖ * (Real.sqrt (empMean n (fun i => r i ^ 2)) *
      (empMean n (fun i => s i ^ 4) ^ ((1:ℝ)/4) * empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4))) := by ring
  have e2 : ‖D.Qhat n ω x‖ * Real.sqrt (empMean n fun i => u i ^ 2) *
      Real.sqrt (empMean n fun i => w i ^ 2) = ‖D.Qhat n ω x‖ * (Real.sqrt (empMean n (fun i => u i ^ 2)) *
      Real.sqrt (empMean n (fun i => w i ^ 2))) := by ring
  show _ ≤ _ + _ * empMean n t + _ + _
  rw [e1, e2]
  linarith [hc]

lemma tim_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ} {X : ℕ → Ω → (Fin k → ℝ)}
    {c : Fin k → ℝ} (h : ∀ j, TendstoInMeasure P (fun n ω => X n ω j) atTop (fun _ => c j)) :
    TendstoInMeasure P X atTop (fun _ => c) := by
  have h := fun j => tendstoInMeasure_iff_dist.1 (h j)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hsum : Tendsto (fun n => ∑ j, P {ω | ε ≤ dist (X n ω j) (c j)}) atTop (𝓝 0) := by
    have := tendsto_finset_sum (Finset.univ : Finset (Fin k)) (fun j _ => h j ε hε)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => bot_le) ?_
  intro n
  calc P {ω | ε ≤ dist (X n ω) c} ≤ P (⋃ j, {ω | ε ≤ dist (X n ω j) (c j)}) := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω
        simp only [Set.mem_iUnion, Set.mem_setOf_eq]
        by_contra hcon
        push_neg at hcon
        have : dist (X n ω) c < ε := (dist_pi_lt_iff hε).2 hcon
        linarith
    _ ≤ _ := measure_iUnion_fintype_le _ _

lemma tim_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [PseudoMetricSpace E]
    {X : ℕ → Ω → E} {c : E} (h : TendstoInMeasure P X atTop (fun _ => c))
    {F : E → ℝ} (hF : ContinuousAt F c) :
    TendstoInMeasure P (fun n ω => F (X n ω)) atTop (fun _ => F c) := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.1 hF ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ) (fun n => bot_le) ?_
  intro n
  apply measure_mono
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  by_contra hcon
  push_neg at hcon
  have := hδF hcon
  linarith

lemma tim_dom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : ℕ → Ω → ℝ}
    (hZ : TendstoInMeasure P Z atTop (fun _ => 0)) (hle : ∀ n, ∀ᵐ ω ∂P, |Y n ω| ≤ |Z n ω|) :
    TendstoInMeasure P Y atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hZ ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ ε hε) (fun n => bot_le) ?_
  intro n
  apply measure_mono_ae
  filter_upwards [hle n] with ω hω h
  change ε ≤ dist (Y n ω) 0 at h
  change ε ≤ dist (Z n ω) 0
  simp only [Real.dist_eq, sub_zero] at h ⊢
  linarith

lemma mean_le_fourth {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    empMean n t ≤ empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4) := by
  have one_le : ∀ n : ℕ, empMean n (fun _ : Fin n => (1:ℝ)) ≤ 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [empMean]
    · unfold empMean; simp; field_simp; rfl
  have sq1 : ∀ n : ℕ, Real.sqrt (empMean n (fun _ : Fin n => (1:ℝ) ^ 2)) ≤ 1 := by
    intro n
    have := one_le n
    simp only [one_pow]
    calc _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
      _ = 1 := Real.sqrt_one
  have h1 : empMean n t ≤ Real.sqrt (empMean n (fun i => t i ^ 2)) := by
    have := empMean_cs t (fun _ => (1:ℝ))
    simp only [mul_one] at this
    calc _ ≤ _ := this
      _ ≤ Real.sqrt (empMean n (fun i => t i ^ 2)) * 1 := by
        gcongr; exact sq1 n
      _ = _ := mul_one _
  have h2 : empMean n (fun i => t i ^ 2) ≤ Real.sqrt (empMean n (fun i => t i ^ 4)) := by
    have := empMean_cs (fun i => t i ^ 2) (fun _ => (1:ℝ))
    simp only [mul_one] at this
    have e : (fun i => (t i ^ 2) ^ 2) = fun i => t i ^ 4 := by funext i; ring
    rw [e] at this
    calc _ ≤ _ := this
      _ ≤ Real.sqrt (empMean n (fun i => t i ^ 4)) * 1 := by
        gcongr; exact sq1 n
      _ = _ := mul_one _
  have h0 : 0 ≤ empMean n (fun i => t i ^ 4) := empMean_nonneg fun i => by positivity
  have e : Real.sqrt (Real.sqrt (empMean n (fun i => t i ^ 4))) = empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]; norm_num
  calc _ ≤ _ := h1
    _ ≤ Real.sqrt (Real.sqrt (empMean n (fun i => t i ^ 4))) := Real.sqrt_le_sqrt h2
    _ = _ := e

lemma Ebar_tends {dx dy : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Data dx dy Ω) (x : Vec dx)
    (hQ : ∀ᵐ ω ∂P, ∀ i : ℕ, IsUnit (D.Qstar (D.xs i ω)))
    (hA3 : Assumption3 P D) (hA4 : Assumption4 P D)
    (h5a : TendstoInMeasure P (fun n ω => D.fhat n ω x) atTop (fun _ => D.fstar x))
    (h5b : TendstoInMeasure P
      (fun n ω => empMean n (fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ ^ 2)) atTop
      (fun _ => 0))
    (h5c : TendstoInMeasure P (fun n ω => D.Qhat n ω x) atTop (fun _ => D.Qstar x))
    (h5d : TendstoInMeasure P
      (fun n ω => empMean n (fun i =>
        ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) atTop
      (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => empMean n (fun i => ‖epsTilde D x n ω i‖)) atTop
      (fun _ => 0) := by
  obtain ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩ := hA3
  obtain ⟨m4, hm4⟩ := hA4
  let X : ℕ → Ω → (Fin 8 → ℝ) := fun n ω => ![‖D.fhat n ω x - D.fstar x‖,
    ‖D.Qhat n ω x - D.Qstar x‖,
    empMean n (fun i => ‖D.eps i ω‖ ^ 4), ‖D.Qhat n ω x‖,
    empMean n (fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2),
    empMean n (fun i => ‖D.Qstar (D.xs i ω)‖ ^ 4),
    empMean n (fun i => ‖Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2),
    empMean n (fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ ^ 2)]
  let c : Fin 8 → ℝ := ![0, 0, m4, ‖D.Qstar x‖, 0, m1, m2, 0]
  have hX : TendstoInMeasure P X atTop (fun _ => c) := by
    apply tim_pi
    intro j
    fin_cases j
    · have := tim_comp h5a (F := fun v => ‖v - D.fstar x‖) (by fun_prop)
      simpa [X, c] using this
    · have := tim_comp h5c (F := fun v => ‖v - D.Qstar x‖) (by fun_prop)
      simpa [X, c] using this
    · simpa [X, c] using hm4
    · have := tim_comp h5c (F := fun v => ‖v‖) (by fun_prop)
      simpa [X, c] using this
    · simpa [X, c] using h5d
    · simpa [X, c] using hm1
    · simpa [X, c] using hm2
    · simpa [X, c] using h5b
  let F : (Fin 8 → ℝ) → ℝ := fun v => v 0 + v 1 * v 2 ^ ((1:ℝ)/4) +
    v 3 * Real.sqrt (v 4) * v 5 ^ ((1:ℝ)/4) * v 2 ^ ((1:ℝ)/4) +
    v 3 * Real.sqrt (2 * v 4 + 2 * v 6) * Real.sqrt (v 7)
  have hFc : ContinuousAt F c := by
    have hr : Continuous fun y : ℝ => y ^ ((1:ℝ)/4) := Real.continuous_rpow_const (by norm_num)
    apply Continuous.continuousAt
    have h0 : ∀ j : Fin 8, Continuous fun v : Fin 8 → ℝ => v j := fun j => continuous_apply j
    simp only [F]
    have := h0 0; have := h0 1; have := h0 2; have := h0 3; have := h0 4; have := h0 5
    have := h0 6; have := h0 7
    fun_prop
  have hF0 : F c = 0 := by simp [F, c]
  have hZ := tim_comp hX hFc
  rw [hF0] at hZ
  apply tim_dom hZ
  intro n
  filter_upwards [hQ] with ω hω
  have hl2 := lemma2_het D x n ω (fun i => hω i)
  have hE : 0 ≤ empMean n (fun i => ‖epsTilde D x n ω i‖) := empMean_nonneg fun i => norm_nonneg _
  have hEt : empMean n (fun i => ‖D.eps i ω‖) ≤ empMean n (fun i => ‖D.eps i ω‖ ^ 4) ^ ((1:ℝ)/4) :=
    mean_le_fourth _ (fun i => norm_nonneg _)
  have hr : 0 ≤ empMean n (fun i =>
        ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2) :=
    empMean_nonneg fun i => by positivity
  have hu : empMean n (fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖ ^ 2) ≤
      2 * empMean n (fun i =>
        ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2) +
      2 * empMean n (fun i => ‖Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2) := by
    rw [← empMean_const_mul, ← empMean_const_mul, ← empMean_add]
    apply empMean_mono
    intro i
    have h1 : ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖ ≤
        ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ +
        ‖Ring.inverse (D.Qstar (D.xs i ω))‖ := norm_le_norm_sub_add _ _
    nlinarith [norm_nonneg (Ring.inverse (D.Qhat n ω (D.xs i ω))),
      norm_nonneg (Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))),
      norm_nonneg (Ring.inverse (D.Qstar (D.xs i ω))),
      sq_nonneg (‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ -
        ‖Ring.inverse (D.Qstar (D.xs i ω))‖)]
  have hw : 0 ≤ Real.sqrt (empMean n (fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ ^ 2)) :=
    Real.sqrt_nonneg _
  have hB := norm_nonneg (D.Qhat n ω x)
  have hA := norm_nonneg (D.Qhat n ω x - D.Qstar x)
  have hsu : Real.sqrt (empMean n (fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖ ^ 2)) ≤
      Real.sqrt (2 * empMean n (fun i =>
        ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2) +
        2 * empMean n (fun i => ‖Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) := Real.sqrt_le_sqrt hu
  have hFX : F (X n ω) = ‖D.fhat n ω x - D.fstar x‖ +
      ‖D.Qhat n ω x - D.Qstar x‖ * empMean n (fun i => ‖D.eps i ω‖ ^ 4) ^ ((1:ℝ)/4) +
      ‖D.Qhat n ω x‖ * Real.sqrt (empMean n (fun i =>
        ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) *
        empMean n (fun i => ‖D.Qstar (D.xs i ω)‖ ^ 4) ^ ((1:ℝ)/4) *
        empMean n (fun i => ‖D.eps i ω‖ ^ 4) ^ ((1:ℝ)/4) +
      ‖D.Qhat n ω x‖ * Real.sqrt (2 * empMean n (fun i =>
        ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2) +
        2 * empMean n (fun i => ‖Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) *
        Real.sqrt (empMean n (fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ ^ 2)) := by
    simp [F, X]
  have h4 : 0 ≤ empMean n (fun i => ‖D.Qstar (D.xs i ω)‖ ^ 4) ^ ((1:ℝ)/4) := by
    apply Real.rpow_nonneg; exact empMean_nonneg fun i => by positivity
  have h5 : 0 ≤ empMean n (fun i => ‖D.eps i ω‖ ^ 4) ^ ((1:ℝ)/4) := by
    apply Real.rpow_nonneg; exact empMean_nonneg fun i => by positivity
  have hsr : 0 ≤ Real.sqrt (empMean n (fun i =>
        ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) :=
    Real.sqrt_nonneg _
  have hle : empMean n (fun i => ‖epsTilde D x n ω i‖) ≤ F (X n ω) := by
    rw [hFX]
    refine hl2.trans ?_
    have t1 : ‖D.Qhat n ω x - D.Qstar x‖ * empMean n (fun i => ‖D.eps i ω‖) ≤
        ‖D.Qhat n ω x - D.Qstar x‖ * empMean n (fun i => ‖D.eps i ω‖ ^ 4) ^ ((1:ℝ)/4) :=
      mul_le_mul_of_nonneg_left hEt hA
    have t2 : ‖D.Qhat n ω x‖ *
        Real.sqrt (empMean n (fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖ ^ 2)) *
        Real.sqrt (empMean n (fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ ^ 2)) ≤
        ‖D.Qhat n ω x‖ * Real.sqrt (2 * empMean n (fun i =>
        ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2) +
        2 * empMean n (fun i => ‖Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) *
        Real.sqrt (empMean n (fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ ^ 2)) := by
      gcongr
    linarith
  have hZnn : 0 ≤ F (X n ω) := hE.trans hle
  rw [abs_of_nonneg hE, abs_of_nonneg hZnn]
  exact hle

lemma sup_nonneg_aux {dz : ℕ} (Z : Set (Vec dz)) (L : Vec dz → ℝ) (hZne : Z.Nonempty)
    (hb : BddAbove (L '' Z)) (h0 : ∀ z ∈ Z, 0 ≤ L z) : 0 ≤ sSup (L '' Z) := by
  obtain ⟨z, hz⟩ := hZne
  exact (h0 z hz).trans (le_csSup hb ⟨z, hz, rfl⟩)

theorem prop4_core {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (PX : Measure (Vec dx)) [IsProbabilityMeasure PX]
    (Pε : Measure (Vec dy)) [IsProbabilityMeasure Pε]
    (D : Data dx dy Ω) (c : Vec dz → Vec dy → ℝ) (Z : Set (Vec dz))
    (𝒴 : Set (Vec dy)) (proj : Vec dy → Vec dy) (L : Vec dz → ℝ)
    (hZc : IsCompact Z) (hZne : Z.Nonempty)
    (h𝒴ne : 𝒴.Nonempty) (h𝒴cl : IsClosed 𝒴) (h𝒴cv : Convex ℝ 𝒴)
    (hproj : ResidualsDRO.Wass.IsNearestPointProj 𝒴 proj)
    (hFI : ∀ᵐ x ∂PX, ∀ᵐ ω ∂P, ∀ i : ℕ, fiScenario D x ω i ∈ 𝒴)
    (hQ : ∀ᵐ ω ∂P, ∀ i : ℕ, IsUnit (D.Qstar (D.xs i ω)))
    (hA1 : Assumption1 c Z 𝒴 L) (hA2 : Assumption2 P PX Pε D c Z)
    (hA3 : Assumption3 P D) (hA4 : Assumption4 P D) (hA5 : Assumption5 P PX D) :
    ∀ᵐ x ∂PX,
      UnifTendstoInProb P (fun n ω z => gER D c proj x n ω z) (gTrue D Pε c x) Z := by
  obtain ⟨h5a, h5b, h5c, h5d⟩ := hA5
  filter_upwards [hFI, hA2, h5a, h5c] with x hFIx hA2x h5ax h5cx
  intro κ hκ
  have hE := Ebar_tends P D x hQ hA3 hA4 h5ax h5b h5cx h5d
  set M := sSup (L '' Z) with hM
  have hM0 : 0 ≤ M := sup_nonneg_aux Z L hZne hA1.1 hA1.2.1
  have hε' : 0 < κ / (2 * (M + 1)) := by positivity
  have hE' := tendstoInMeasure_iff_dist.1 hE (κ / (2 * (M + 1))) hε'
  have hG2 := hA2x (κ / 2) (by positivity)
  have hsum := hE'.add hG2
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => bot_le) ?_
  intro n
  calc P {ω | ∃ z ∈ Z, κ < |gER D c proj x n ω z - gTrue D Pε c x z|}
      ≤ P ({ω | κ / (2 * (M + 1)) ≤ dist (empMean n (fun i => ‖epsTilde D x n ω i‖)) 0} ∪
          {ω | ∃ z ∈ Z, κ / 2 < |gFI D c x n ω z - gTrue D Pε c x z|}) := by
        apply measure_mono_ae
        filter_upwards [hFIx] with ω hω hS
        obtain ⟨z, hz, hzκ⟩ := hS
        by_cases hc : κ / 2 < |gFI D c x n ω z - gTrue D Pε c x z|
        · exact Or.inr ⟨z, hz, hc⟩
        · left
          push_neg at hc
          have h1 := lemma1_det D c Z 𝒴 proj h𝒴cv hproj L hA1 x n ω (fun i => hω i) z hz
          have h2 : |gER D c proj x n ω z - gTrue D Pε c x z| ≤
              |gER D c proj x n ω z - gFI D c x n ω z| + |gFI D c x n ω z - gTrue D Pε c x z| := by
            have := abs_add_le (gER D c proj x n ω z - gFI D c x n ω z)
              (gFI D c x n ω z - gTrue D Pε c x z)
            simpa using this
          have hEn : 0 ≤ empMean n (fun i => ‖epsTilde D x n ω i‖) :=
            empMean_nonneg fun i => norm_nonneg _
          have h3 : κ / 2 < M * empMean n (fun i => ‖epsTilde D x n ω i‖) := by linarith
          have h4 : κ / 2 < (M + 1) * empMean n (fun i => ‖epsTilde D x n ω i‖) := by nlinarith
          show κ / (2 * (M + 1)) ≤ dist (empMean n (fun i => ‖epsTilde D x n ω i‖)) 0
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hEn, div_le_iff₀ (by positivity)]
          linarith
    _ ≤ _ := measure_union_le _ _

lemma inf_close {E : Type*} (Z : Set E) (a g : E → ℝ) (zs : E) (hzs : zs ∈ Z) (δ : ℝ)
    (hmin : ∀ w ∈ Z, g zs ≤ g w) (h : ∀ z ∈ Z, |a z - g z| ≤ δ) :
    |sInf (a '' Z) - g zs| ≤ δ := by
  have hbdd : BddBelow (a '' Z) := ⟨g zs - δ, by
    rintro _ ⟨z, hz, rfl⟩
    have := h z hz; have := hmin z hz
    have := (abs_le.1 (h z hz)).1
    linarith⟩
  have h1 : g zs - δ ≤ sInf (a '' Z) := by
    apply le_csInf (⟨a zs, zs, hzs, rfl⟩ : (a '' Z).Nonempty)
    rintro _ ⟨z, hz, rfl⟩
    have := (abs_le.1 (h z hz)).1
    have := hmin z hz
    linarith
  have h2 : sInf (a '' Z) ≤ g zs + δ := by
    have := csInf_le hbdd ⟨zs, hzs, rfl⟩
    have := (abs_le.1 (h zs hzs)).2
    linarith
  rw [abs_le]; constructor <;> linarith

theorem solution {dx dy dz : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (PX : Measure (Vec dx)) [IsProbabilityMeasure PX]
    (Pε : Measure (Vec dy)) [IsProbabilityMeasure Pε]
    (D : Data dx dy Ω) (c : Vec dz → Vec dy → ℝ) (Z : Set (Vec dz))
    (𝒴 : Set (Vec dy)) (proj : Vec dy → Vec dy) (L : Vec dz → ℝ)
    (hZc : IsCompact Z) (hZne : Z.Nonempty)
    (h𝒴ne : 𝒴.Nonempty) (h𝒴cl : IsClosed 𝒴) (h𝒴cv : Convex ℝ 𝒴)
    (hproj : ResidualsDRO.Wass.IsNearestPointProj 𝒴 proj)
    (hint : ∀ z ∈ Z, ∀ᵐ x ∂PX, Integrable (fun e => c z (D.fstar x + D.Qstar x e)) Pε)
    (hlsc : ∀ᵐ x ∂PX, LowerSemicontinuousOn (gTrue D Pε c x) Z)
    (hSER : ∀ᵐ x ∂PX, ∀ n : ℕ, ∀ᵐ ω ∂P, (SER D c proj Z x n ω).Nonempty)
    (hFI : ∀ᵐ x ∂PX, ∀ᵐ ω ∂P, ∀ i : ℕ, fiScenario D x ω i ∈ 𝒴)
    (hQ : ∀ᵐ ω ∂P, ∀ i : ℕ, IsUnit (D.Qstar (D.xs i ω)))
    (hA1 : Assumption1 c Z 𝒴 L) (hA2 : Assumption2 P PX Pε D c Z)
    (hA3 : Assumption3 P D) (hA4 : Assumption4 P D) (hA5 : Assumption5 P PX D) :
    ∀ᵐ x ∂PX,
      TendstoInMeasure P (fun n ω => vER D c proj Z x n ω) atTop
        (fun _ => vStar D Pε c Z x) ∧
      TendstoInMeasure P (fun n ω => deviation (SER D c proj Z x n ω) (SStar D Pε c Z x)) atTop
        (fun _ => 0) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto
        (fun n => P {ω | ∃ z ∈ SER D c proj Z x n ω, vStar D Pε c Z x + δ < gTrue D Pε c x z})
        atTop (𝓝 0) := by
  have hp4 := prop4_core P PX Pε D c Z 𝒴 proj L hZc hZne h𝒴ne h𝒴cl h𝒴cv hproj hFI hQ hA1 hA2 hA3
    hA4 hA5
  filter_upwards [hlsc, hp4] with x hl hU
  obtain ⟨zs, hzs, hzmin'⟩ := LowerSemicontinuousOn.exists_isMinOn hZne hZc hl
  have hzmin : ∀ w ∈ Z, gTrue D Pε c x zs ≤ gTrue D Pε c x w := fun w hw => hzmin' hw
  have hv : vStar D Pε c Z x = gTrue D Pε c x zs := by
    unfold vStar minVal
    apply IsLeast.csInf_eq
    refine ⟨⟨zs, hzs, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hzmin w hw
  have hmono : ∀ (S U : ℕ → Set Ω), (∀ n, S n ⊆ U n) →
      Tendsto (fun n => P (U n)) atTop (𝓝 0) → Tendsto (fun n => P (S n)) atTop (𝓝 0) := by
    intro S U hSU hT
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun n => bot_le)
      (fun n => measure_mono (hSU n))
  refine ⟨?_, ?_, ?_⟩
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine hmono _ _ (fun n ω hω => ?_) (hU (ε / 2) (by positivity))
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at hcon hω
    have := inf_close Z (gER D c proj x n ω) (gTrue D Pε c x) zs hzs (ε / 2) hzmin hcon
    rw [Real.dist_eq, hv] at hω
    unfold vER minVal at hω
    linarith
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    set Sst := SStar D Pε c Z x with hSst
    set K : Set (Vec dz) := Z ∩ {z | ε / 2 ≤ Metric.infDist z Sst} with hK
    have hKc : IsCompact K :=
      hZc.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    have hγ : ∃ γ : ℝ, 0 < γ ∧ ∀ z ∈ K, gTrue D Pε c x zs + γ ≤ gTrue D Pε c x z := by
      by_cases hKne : K.Nonempty
      · obtain ⟨z0, hz0, hz0min'⟩ := LowerSemicontinuousOn.exists_isMinOn hKne hKc
          (hl.mono Set.inter_subset_left)
        have hz0min : ∀ w ∈ K, gTrue D Pε c x z0 ≤ gTrue D Pε c x w := fun w hw => hz0min' hw
        have hlt : gTrue D Pε c x zs < gTrue D Pε c x z0 := by
          rcases (hzmin z0 hz0.1).lt_or_eq with h | h
          · exact h
          · exfalso
            have hmem : z0 ∈ Sst := ⟨hz0.1, fun z' hz' => by rw [← h]; exact (h ▸ hzmin z' hz')⟩
            have := Metric.infDist_zero_of_mem hmem
            have h2 := hz0.2
            simp only [Set.mem_setOf_eq] at h2
            linarith
        exact ⟨gTrue D Pε c x z0 - gTrue D Pε c x zs, by linarith, fun z hz => by
          have := hz0min z hz; linarith⟩
      · exact ⟨1, one_pos, fun z hz => absurd ⟨z, hz⟩ hKne⟩
    obtain ⟨γ, hγpos, hγ⟩ := hγ
    refine hmono _ _ (fun n ω hω => ?_) (hU (γ / 3) (by positivity))
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at hcon hω
    have hdev : deviation (SER D c proj Z x n ω) Sst ≤ ε / 2 := by
      unfold deviation
      apply Real.sSup_le _ (by positivity)
      rintro _ ⟨z, hzS, rfl⟩
      obtain ⟨hzZ, hzmin2⟩ := hzS
      by_contra hlt
      push_neg at hlt
      have hzK : z ∈ K := ⟨hzZ, hlt.le⟩
      have h1 := hγ z hzK
      have h2 := (abs_le.1 (hcon z hzZ)).1
      have h3 := (abs_le.1 (hcon z hzZ)).2
      have h4 := (abs_le.1 (hcon zs hzs)).2
      have h5 := hzmin2 zs hzs
      have h6 := (abs_le.1 (hcon zs hzs)).1
      linarith
    have hdev0 : 0 ≤ deviation (SER D c proj Z x n ω) Sst := by
      unfold deviation
      apply Real.sSup_nonneg
      rintro _ ⟨z, _, rfl⟩
      exact Metric.infDist_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdev0] at hω
    linarith
  · intro δ hδ
    refine hmono _ _ (fun n ω hω => ?_) (hU (δ / 3) (by positivity))
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_lt] at hcon hω
    obtain ⟨z, ⟨hzZ, hzmin2⟩, hz⟩ := hω
    rw [hv] at hz
    have h2 := (abs_le.1 (hcon z hzZ)).1
    have h4 := (abs_le.1 (hcon zs hzs)).2
    have h5 := hzmin2 zs hzs
    linarith
