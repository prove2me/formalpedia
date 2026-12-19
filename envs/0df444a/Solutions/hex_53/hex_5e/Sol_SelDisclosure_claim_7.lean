-- Prove2me | solution 1 for SelDisclosure.claim_7
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:04.592107+00:00
-- url     : https://prove2.me/submissions/84cd86f2-018f-41a0-b888-4f87c719de0f

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
open MeasureTheory ProbabilityTheory Filter Topology

open SelDisclosure

noncomputable section

universe u
open scoped ENNReal

private def g : ℝ → ℝ := (Set.Icc 0 1).indicator (fun x : ℝ => 2 - 2*x)

private theorem gi : Integrable g :=
  (show Continuous (fun x : ℝ => 2 - 2*x) by fun_prop).integrableOn_Icc.integrable_indicator
    measurableSet_Icc

private theorem gt : ∫ x, g x = 1 := by
  unfold g
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_sub (by exact intervalIntegrable_const)
      (by exact (show Continuous (fun x : ℝ => 2*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  norm_num [intervalIntegral.integral_const, integral_id]

private theorem gd : ∀ n : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (leftDerivIter g n) (Set.Iic x) x := by
  suffices h : ∀ n, ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ Set.EqOn (leftDerivIter g n) f (Set.Ioc 0 1) by
    intro n x hx
    obtain ⟨f,hf,he⟩ := h n
    apply ((hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
      _ (he hx)).differentiableWithinAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin] with y hy hy'
    exact he ⟨hy, le_trans hy' hx.2⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun x => 2 - 2*x, by fun_prop, ?_⟩
    intro x hx
    simp [leftDerivIter, g, Set.indicator_of_mem (Set.Ioc_subset_Icc_self hx)]
  | succ n ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨deriv f, (contDiff_succ_iff_deriv.mp (hf.of_le (show ⊤ + 1 ≤ _ from le_top))).2.2, ?_⟩
    intro x hx
    rw [leftDerivIter]
    apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Iic x)
    apply (hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq _ (he hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1), self_mem_nhdsWithin] with y hy hy'
    exact he ⟨hy, le_trans hy' hx.2⟩

private abbrev X := ULift.{u} (Fin 3)
private abbrev T := ℝ × Fin 3
private abbrev M := X.{u} → ℝ

private def model (b : Bool) : Game 3 X.{u} where
  θ := fun j => if j = 0 then 0 else 1
  θ_mono := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *
  prior := fun j => if b then (if j = 2 then 0 else 1/2) else (if j = 1 then 1 else 0)
  prior_nonneg := by intro j; split_ifs <;> norm_num
  prior_sum := by cases b <;> simp +decide [Fin.sum_univ_three]; norm_num
  f := fun j d => if d = ULift.up j then 1 else 0
  f_nonneg := by intro j d; split <;> simp
  f_sum := by intro j; simp
  g := fun _ => g
  g_nonneg := by
    intro j x
    unfold g
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; linarith [hx.2]
    · simp [hx]
  g_support := fun _ _ hx => Set.indicator_of_notMem hx _
  g_integrable := fun _ => gi
  g_total := fun _ => gt

private theorem mainData (b : Bool) : MainTextData (model.{u} b) := by
  refine ⟨g, fun _ => rfl, ?_, by simp [g], gd⟩
  exact (show Continuous (fun x : ℝ => 2 - 2*x) by fun_prop).continuousOn.congr
    (fun _ hx => Set.indicator_of_mem hx _)

private def bright (b : Bool) : Set M.{u} :=
  {m | 0 < m ⟨1⟩ ∨ b = true ∧ 0 < m ⟨2⟩}

private theorem bright_meas (b : Bool) : MeasurableSet (bright.{u} b) := by
  unfold bright
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).union
    ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (measurable_pi_apply _)))

open Classical in
private def belief (b : Bool) (m : M.{u}) (j : Fin 3) : ℝ :=
  if m ∈ bright b then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)

private theorem measurableBelief (b : Bool) (j : Fin 3) : Measurable (fun m : M.{u} => belief b m j) :=
  Measurable.ite (bright_meas _) measurable_const measurable_const

private theorem value (b : Bool) (m : M.{u}) :
    postMean (model.{u} b) (belief b) m = if 0 < m ⟨1⟩ ∨ b = true ∧ 0 < m ⟨2⟩ then 1 else 0 := by
  classical
  by_cases h : 0 < m ⟨1⟩ ∨ b = true ∧ 0 < m ⟨2⟩ <;>
    simp +decide [postMean, model, belief, bright, Fin.sum_univ_three, h]

private theorem mono (b : Bool) {m m' : M.{u}} (h : m ≤ m') :
    postMean (model.{u} b) (belief b) m ≤ postMean (model.{u} b) (belief b) m' := by
  rw [value, value]
  split_ifs with a a' <;> try norm_num
  exact (a' (a.imp (fun x => x.trans_le (h _)) (fun x => ⟨x.1, x.2.trans_le (h _)⟩))).elim

private theorem nonneg (b : Bool) (t : T) (ht : 0 ≤ t.1) : 0 ≤ dataset (model.{u} b) t :=
  fun d => mul_nonneg ht ((model b).f_nonneg _ d)

private theorem pay (b : Bool) (t : T) (ht : 0 ≤ t.1) :
    outcomeAt (model.{u} b) (belief b) (dataset (model b) t) =
    postMean (model.{u} b) (belief b) (dataset (model.{u} b) t) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, ⟨nonneg _ _ ht, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨m,hm,rfl⟩
  exact mono _ hm.2

private theorem measurableData (b : Bool) : Measurable (dataset (model.{u} b)) := by
  apply measurable_pi_lambda
  intro d
  exact measurable_fst.mul ((measurable_of_finite (fun j => (model b).f j d)).comp measurable_snd)

private def truth (b : Bool) : Kernel T M.{u} :=
  Kernel.deterministic _ (measurableData b)

private instance (b : Bool) : IsFiniteMeasure (typeLaw (model.{u} b)) := by
  have : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (g x))) :=
    isFiniteMeasure_withDensity_ofReal gi.hasFiniteIntegral
  unfold typeLaw
  change IsFiniteMeasure (∑ j : Fin 3, ENNReal.ofReal ((model.{u} b).prior j) •
    (volume.withDensity (fun x => ENNReal.ofReal (g x))).map (fun x : ℝ => (x, j)))
  constructor
  rw [Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro j _
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem support (b : Bool) : ∀ᵐ t ∂typeLaw (model.{u} b),
    t.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ (model.{u} b).prior t.2 ≠ 0 := by
  rw [typeLaw, ae_finsetSum_measure_iff]
  intro j _
  by_cases hp : (model.{u} b).prior j = 0
  · simp [hp]
  apply Measure.ae_smul_measure
  have hm : MeasurableSet {t : T | t.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ (model.{u} b).prior t.2 ≠ 0} :=
    (measurable_fst measurableSet_Ioc).inter
      (measurable_snd (Set.toFinite {i | (model.{u} b).prior i ≠ 0}).measurableSet)
  rw [ae_map_iff (by fun_prop) hm]
  rw [ae_withDensity_iff' ((model.{u} b).g_integrable j).aemeasurable.ennreal_ofReal]
  have hz : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx
  intro hd
  have h : x ∈ Set.Icc (0 : ℝ) 1 := by
    by_contra hn
    exact hd (by rw [(model.{u} b).g_support j x hn]; simp)
  exact ⟨⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩, hp⟩

private theorem bayes (b : Bool) : BayesConsistent (model.{u} b) (truth b) (belief b) := by
  classical
  refine ⟨measurableBelief _, ?_⟩
  intro j A hA
  have hE : MeasurableSet {t : T | t.2 = j} := measurable_snd (measurableSet_singleton j)
  have hid : (fun t => ENNReal.ofReal (belief b (dataset (model.{u} b) t) j))
      =ᵐ[typeLaw (model.{u} b)] {t : T | t.2 = j}.indicator (1 : T → ℝ≥0∞) := by
    filter_upwards [support.{u} b] with t ht
    rcases t with ⟨x,i⟩
    have hx : 0 < x := ht.1.1
    have hp := ht.2
    fin_cases i <;> cases b <;> fin_cases j <;>
      simp +decide [Set.indicator, model, belief, bright, dataset, hx] at hp ⊢
  unfold msgLaw jointLaw truth
  have hg : Measurable (fun a => (a, dataset (model.{u} b) a)) :=
    measurable_id.prodMk (measurableData b)
  have hB : MeasurableSet {p : T × M.{u} | p.1.2 = j ∧ p.2 ∈ A} :=
    (measurable_fst hE).inter (measurable_snd hA)
  rw [Measure.compProd_deterministic, Measure.map_map measurable_snd hg]
  simp only [Function.comp_def]
  rw [
    setLIntegral_map hA (measurableBelief b j).ennreal_ofReal (measurableData b),
    Measure.map_apply hg hB,
    lintegral_congr_ae (ae_restrict_of_ae hid), lintegral_indicator_one hE,
    Measure.restrict_apply hE]
  rfl

private theorem eqm (b : Bool) : IsImitationEq (model.{u} b) (truth b) (belief b) := by
  classical
  refine ⟨⟨by unfold truth; infer_instance, ?_, bayes b, ?_⟩, ?_⟩
  · intro m
    by_cases h : m ∈ bright b <;> simp [IsBeliefVec, belief, h] <;>
      intro j <;> split <;> norm_num
  · intro t ht
    rw [truth, Kernel.deterministic_apply, Measure.dirac_apply]
    apply Set.indicator_of_notMem
    exact not_not.mpr ⟨⟨nonneg _ _ ht.1, le_rfl⟩, fun _ hm => mono _ hm.2⟩
  · intro t ht
    rw [truth, Kernel.deterministic_apply]
    refine ⟨?_, ?_, fun _ => rfl⟩
    · rw [Measure.dirac_apply]
      exact Set.indicator_of_notMem (not_not.mpr ⟨_, ht, t.2, rfl⟩) _
    · rw [pay _ _ ht.1, value]
      rcases t with ⟨x,i⟩
      fin_cases i <;> simp +decide [model, dataset] <;> split <;> norm_num

private theorem uniformCounterexample : ¬ (∀ {J : ℕ} {D : Type u} [Fintype D] (G G' : Game J D) (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hf : G'.f = G.f) (hg : G'.g = G.g)
    (j : Fin J) (hj : G.prior j < G'.prior j) (c : ℝ) (hc : 0 < c)
    (hprop : ∀ k, k ≠ j → G'.prior k = c * G.prior k)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β'),
    ∀ j' : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      (G.θ j ≤ uhat G β j' μ → uhat G' β' j' μ ≤ uhat G β j' μ) ∧
      (uhat G β j' μ ≤ G.θ j → uhat G β j' μ ≤ uhat G' β' j' μ)) := by
  intro h
  have hh := (h (model.{u} false) (model true) (mainData _) rfl rfl rfl 0
    (by simp +decide [model]) (1/2) (by norm_num)
    (by intro k hk; fin_cases k <;> simp +decide [model] at hk ⊢)
    _ _ (eqm _) _ _ (eqm _) 2 1 (by simp)).1
  unfold uhat at hh
  rw [pay _ _ (by norm_num), pay _ _ (by norm_num), value, value] at hh
  simp +decide [model, dataset] at hh
  norm_num at hh

-- Fix the universe for the platform’s closed contradiction check.
theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] (G G' : Game J D) (hG : MainTextData G)
    (hθ : G'.θ = G.θ) (hf : G'.f = G.f) (hg : G'.g = G.g)
    (j : Fin J) (hj : G.prior j < G'.prior j) (c : ℝ) (hc : 0 < c)
    (hprop : ∀ k, k ≠ j → G'.prior k = c * G.prior k)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β)
    (σ' : Kernel (ℝ × Fin J) (D → ℝ)) (β' : (D → ℝ) → Fin J → ℝ)
    (hσ' : IsImitationEq G' σ' β'),
    ∀ j' : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      (G.θ j ≤ uhat G β j' μ → uhat G' β' j' μ ≤ uhat G β j' μ) ∧
      (uhat G β j' μ ≤ G.θ j → uhat G β j' μ ≤ uhat G' β' j' μ)) :=
  uniformCounterexample.{0}
