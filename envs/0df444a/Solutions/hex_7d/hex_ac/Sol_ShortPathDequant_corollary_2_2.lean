-- Prove2me | solution 1 for ShortPathDequant.corollary_2_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:39:28.129916+00:00
-- url     : https://prove2.me/submissions/96f4c1f6-cec5-4c0d-87e2-e80f9639bf39

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant

open Classical in
/-- Expected total cost of "repeat until the sample leaves `G`", for independent trials: the
`i`-th trial is paid iff all earlier trials stayed in `G`. -/
private lemma geom_sum_bound {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → β) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (G : Set β) (hG : MeasurableSet G) (c : β → ℝ≥0∞) (hc : Measurable c) (q τ : ℝ≥0∞)
    (hq : ∀ i, P (Y i ⁻¹' G) ≤ q) (hτ : ∀ i, ∫⁻ ω, c (Y i ω) ∂P ≤ τ) :
    ∫⁻ ω, ∑' i, (if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0) ∂P ≤ τ * (1 - q)⁻¹ := by
  -- the `i`-th term as a product of independent factors
  have hterm : ∀ i : ℕ, ∀ ω,
      (if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0)
        = ∏ j ∈ range (i + 1), (if j < i then G.indicator 1 else c) (Y j ω) := by
    intro i ω
    rw [prod_range_succ, if_neg (lt_irrefl i)]
    have hprod : ∏ j ∈ range i, (if j < i then G.indicator 1 else c) (Y j ω)
        = ∏ j ∈ range i, (if Y j ω ∈ G then (1 : ℝ≥0∞) else 0) := by
      refine prod_congr rfl fun j hj => ?_
      rw [if_pos (mem_range.mp hj), Set.indicator_apply]
      rfl
    rw [hprod, prod_boole]
    by_cases h : ∀ j < i, Y j ω ∈ G
    · rw [if_pos h, if_pos (fun j hj => h j (mem_range.mp hj)), one_mul]
    · rw [if_neg h, if_neg (fun h' => h fun j hj => h' j (mem_range.mpr hj)), zero_mul]
  have hgm : ∀ i j : ℕ, Measurable (if j < i then G.indicator 1 else c) := by
    intro i j
    split_ifs
    · exact measurable_one.indicator hG
    · exact hc
  have hmeas : ∀ i, Measurable fun ω =>
      ∏ j ∈ range (i + 1), (if j < i then G.indicator 1 else c) (Y j ω) := by
    intro i
    exact Finset.measurable_prod _ fun j _ => (hgm i j).comp (hY j)
  have hbound : ∀ i : ℕ,
      ∫⁻ ω, (if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0) ∂P ≤ τ * q ^ i := by
    intro i
    simp_rw [hterm i]
    have hind' : iIndepFun (fun j ω => (if j < i then G.indicator 1 else c) (Y j ω)) P :=
      hind.comp (fun j => if j < i then G.indicator 1 else c) (hgm i)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (range (i + 1)) _ hind'
      (fun j => (hgm i j).comp (hY j)), prod_range_succ, if_neg (lt_irrefl i)]
    have hfac : ∀ j ∈ range i,
        ∫⁻ ω, (if j < i then G.indicator 1 else c) (Y j ω) ∂P = P (Y j ⁻¹' G) := by
      intro j hj
      rw [if_pos (mem_range.mp hj)]
      have : (fun ω => G.indicator (1 : β → ℝ≥0∞) (Y j ω)) = (Y j ⁻¹' G).indicator 1 := by
        funext ω
        simp [Set.indicator_apply]
      rw [this, lintegral_indicator_one ((hY j) hG)]
    rw [prod_congr rfl hfac, mul_comm]
    have hq' : ∏ j ∈ range i, P (Y j ⁻¹' G) ≤ q ^ i := by
      calc ∏ j ∈ range i, P (Y j ⁻¹' G) ≤ ∏ _j ∈ range i, q :=
            prod_le_prod' fun j _ => hq j
        _ = q ^ i := by rw [prod_const, card_range]
    exact mul_le_mul' (hτ i) hq'
  calc ∫⁻ ω, ∑' i, (if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0) ∂P
      = ∑' i, ∫⁻ ω, (if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0) ∂P := by
        rw [lintegral_tsum]
        intro i
        have : (fun ω => if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0)
            = fun ω => ∏ j ∈ range (i + 1), (if j < i then G.indicator 1 else c) (Y j ω) := by
          funext ω
          exact hterm i ω
        rw [this]
        exact (hmeas i).aemeasurable
    _ ≤ ∑' i, τ * q ^ i := ENNReal.tsum_le_tsum hbound
    _ = τ * (1 - q)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

private theorem thm21 {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (μ : Measure α) [IsProbabilityMeasure μ] (hμT : μ (↑T)ᶜ = 0)
    (f : α → Bool) (region : α → Finset α) (searchCost : α → ℝ≥0∞) (τsamp τsearch : ℝ≥0∞)
    (hsearch : ∀ x ∈ T, searchCost x ≤ τsearch)
    (S : Finset α) (hST : S ⊆ T) (xstar : α) (hfx : f xstar = true)
    (hreg : ∀ x ∈ S, xstar ∈ region x)
    (β : ℝ≥0∞) (hβ : 0 < β) (hμS : β ≤ μ ↑S)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → α) (C : ℕ → Ω → ℝ≥0∞) (hX : ∀ i, Measurable (X i))
    (hC : ∀ i, Measurable (C i))
    (hind : iIndepFun (fun i ω => (X i ω, C i ω)) P) (hlaw : ∀ i, P.map (X i) = μ)
    (hcost : ∀ i, ∫⁻ ω, C i ω ∂P ≤ τsamp) :
    ∫⁻ ω, csSteps region f searchCost (fun i => X i ω) (fun i => C i ω) ∂P
      ≤ (τsamp + τsearch) / β := by
  classical
  set G : Set (α × ℝ≥0∞) := {p | ¬ csSucceeds region f p.1} with hGdef
  have hall : ∀ s : Set α, MeasurableSet s := fun s => s.toFinite.measurableSet
  have hG : MeasurableSet G := measurable_fst (hall {x | ¬ csSucceeds region f x})
  have hsc : Measurable searchCost := measurable_of_countable searchCost
  have hc : Measurable fun p : α × ℝ≥0∞ => p.2 + searchCost p.1 :=
    measurable_snd.add (hsc.comp measurable_fst)
  have hY : ∀ i, Measurable fun ω => (X i ω, C i ω) := fun i => (hX i).prodMk (hC i)
  have hβ1 : β ≤ 1 := hμS.trans prob_le_one
  -- probability that one iteration does not succeed
  have hq : ∀ i, P ((fun ω => (X i ω, C i ω)) ⁻¹' G) ≤ 1 - β := by
    intro i
    have hpre : (fun ω => (X i ω, C i ω)) ⁻¹' G = X i ⁻¹' {x | ¬ csSucceeds region f x} := rfl
    rw [hpre, ← Measure.map_apply (hX i) (hall _), hlaw i]
    have hsub : {x | ¬ csSucceeds region f x} ⊆ (↑S : Set α)ᶜ := by
      intro x hx hxS
      exact hx ⟨xstar, hreg x hxS, hfx⟩
    calc μ {x | ¬ csSucceeds region f x} ≤ μ (↑S : Set α)ᶜ := measure_mono hsub
      _ = 1 - μ ↑S := prob_compl_eq_one_sub (hall _)
      _ ≤ 1 - β := tsub_le_tsub_left hμS 1
  -- expected cost of one iteration
  have hτ : ∀ i, ∫⁻ ω, (X i ω, C i ω).2 + searchCost (X i ω, C i ω).1 ∂P ≤ τsamp + τsearch := by
    intro i
    simp only
    rw [lintegral_add_left (hC i)]
    refine add_le_add (hcost i) ?_
    have : ∫⁻ ω, searchCost (X i ω) ∂P = ∫⁻ x, searchCost x ∂μ := by
      rw [← hlaw i, lintegral_map hsc (hX i)]
    rw [this]
    have hae : ∀ᵐ x ∂μ, searchCost x ≤ τsearch := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hμT
      by_contra hxT
      exact hx (hsearch x (by simpa using hxT))
    calc ∫⁻ x, searchCost x ∂μ ≤ ∫⁻ _x, τsearch ∂μ := lintegral_mono_ae hae
      _ = τsearch := by rw [lintegral_const, measure_univ, mul_one]
  have key := geom_sum_bound (fun i ω => (X i ω, C i ω)) hY hind G hG
    (fun p => p.2 + searchCost p.1) hc (1 - β) (τsamp + τsearch) hq hτ
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hβ1, ← div_eq_mul_inv] at key
  refine le_trans (le_of_eq ?_) key
  unfold csSteps
  refine lintegral_congr fun ω => tsum_congr fun i => ?_
  simp only [hGdef, Set.mem_setOf_eq]

/-- **Corollary 2.2** (Uniform specialization), arXiv:2604.12131v1, p. 9 (PDF 11).

In the setting of Theorem 2.1 with `μ` the uniform distribution on `T` (and a nonempty successful
set `S`, which the condition `μ(S) ≥ β_n > 0` of Theorem 2.1 forces), the expected running time
is at most `(|T|/|S|)(τ_samp + τ_search)` (the paper's `O(·)` with constant `1`). -/
theorem solution {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (f : α → Bool) (region : α → Finset α) (searchCost : α → ℝ≥0∞)
    (τsamp τsearch : ℝ≥0∞) (hsearch : ∀ x ∈ T, searchCost x ≤ τsearch)
    (S : Finset α) (hST : S ⊆ T) (hS : S.Nonempty) (xstar : α) (hfx : f xstar = true)
    (hreg : ∀ x ∈ S, xstar ∈ region x)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → α) (C : ℕ → Ω → ℝ≥0∞) (hX : ∀ i, Measurable (X i))
    (hC : ∀ i, Measurable (C i))
    (hind : iIndepFun (fun i ω => (X i ω, C i ω)) P)
    (hlaw : ∀ i, P.map (X i) = uniformOn (↑T : Set α))
    (hcost : ∀ i, ∫⁻ ω, C i ω ∂P ≤ τsamp) :
    ∫⁻ ω, csSteps region f searchCost (fun i => X i ω) (fun i => C i ω) ∂P
      ≤ ((T.card : ℝ≥0∞) / S.card) * (τsamp + τsearch) := by
  classical
  have hTne : (↑T : Set α).Nonempty := (hS.mono hST).coe_sort.elim fun x => ⟨x, x.2⟩
  haveI : IsProbabilityMeasure (uniformOn (↑T : Set α)) :=
    isProbabilityMeasure_uniformOn T.finite_toSet hTne
  have hμT : uniformOn (↑T : Set α) (↑T)ᶜ = 0 := by
    rw [uniformOn_eq_zero_iff T.finite_toSet, Set.inter_compl_self]
  have hS0 : (S.card : ℝ≥0∞) ≠ 0 := by
    simpa using hS.ne_empty
  have hμS : (S.card : ℝ≥0∞) / T.card ≤ uniformOn (↑T : Set α) ↑S := by
    rw [uniformOn_apply_finset, Finset.inter_eq_right.mpr hST]
  have hβ : 0 < (S.card : ℝ≥0∞) / T.card :=
    ENNReal.div_pos hS0 (ENNReal.natCast_ne_top _)
  have key := thm21 T (uniformOn (↑T : Set α)) hμT f region searchCost τsamp τsearch hsearch
    S hST xstar hfx hreg _ hβ hμS P X C hX hC hind hlaw hcost
  calc ∫⁻ ω, csSteps region f searchCost (fun i => X i ω) (fun i => C i ω) ∂P
      ≤ (τsamp + τsearch) / ((S.card : ℝ≥0∞) / T.card) := key
    _ = ((T.card : ℝ≥0∞) / S.card) * (τsamp + τsearch) := by
      rw [div_eq_mul_inv, ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inr hS0),
        mul_comm]
