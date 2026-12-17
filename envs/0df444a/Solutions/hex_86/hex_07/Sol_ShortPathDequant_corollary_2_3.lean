-- Prove2me | solution 1 for ShortPathDequant.corollary_2_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:41:15.902207+00:00
-- url     : https://prove2.me/submissions/6f7e3d01-0b15-44a4-89bf-37d9d5e4942d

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


/-- **Corollary 2.3** (Rejection-sampling form), arXiv:2604.12131v1, p. 9 (PDF 11).

The uniform distribution on `T` is sampled by rejection sampling from the finite ambient space
`α = Ω_n`: independent uniform raw samples `z 0, z 1, …` of `α`, each raw sample and its membership
test in `T` costing `p`. With the search costs bounded by `τ_search` on `T`, a nonempty `S ⊆ T`,
`f(x*) = 1` and `x* ∈ N(x)` for every `x ∈ S`, the expected running time is at most
`(|Ω_n|/|S|) p + (|T|/|S|) τ_search` (the paper's `O(·)` with constant `1`). -/
theorem solution {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (f : α → Bool) (region : α → Finset α) (searchCost : α → ℝ≥0∞)
    (τsearch : ℝ≥0∞) (hsearch : ∀ x ∈ T, searchCost x ≤ τsearch)
    (S : Finset α) (hST : S ⊆ T) (hS : S.Nonempty) (xstar : α) (hfx : f xstar = true)
    (hreg : ∀ x ∈ S, xstar ∈ region x) (p : ℝ≥0∞)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → α) (hZ : IsUniformSource P Z) :
    ∫⁻ ω, rsSteps T region f p searchCost (fun j => Z j ω) ∂P
      ≤ ((Fintype.card α : ℝ≥0∞) / S.card) * p + ((T.card : ℝ≥0∞) / S.card) * τsearch := by
  classical
  obtain ⟨hZm, hZind, hZlaw⟩ := hZ
  haveI : Nonempty α := ⟨hS.choose⟩
  set G : Set α := {x | ¬ rsAccepts T region f x} with hGdef
  have hall : ∀ s : Set α, MeasurableSet s := fun s => s.toFinite.measurableSet
  have hsc : Measurable searchCost := measurable_of_countable searchCost
  set c : α → ℝ≥0∞ := fun x => p + (if x ∈ T then searchCost x else 0) with hcdef
  have hc : Measurable c := measurable_of_countable c
  have hn0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hntop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hS0 : (S.card : ℝ≥0∞) ≠ 0 := by simpa using hS.ne_empty
  have hunif : ∀ s : Finset α,
      uniformOn (Set.univ : Set α) (↑s : Set α) = (s.card : ℝ≥0∞) / Fintype.card α := by
    intro s
    rw [uniformOn_univ, Measure.count_apply_finset]
  have hSle : (S.card : ℝ≥0∞) / Fintype.card α ≤ 1 := by
    rw [← hunif]
    exact prob_le_one
  -- probability that one raw sample does not end the algorithm
  have hq : ∀ i, P (Z i ⁻¹' G) ≤ 1 - (S.card : ℝ≥0∞) / Fintype.card α := by
    intro i
    rw [← Measure.map_apply (hZm i) (hall _), hZlaw i]
    have hsub : G ⊆ (↑S : Set α)ᶜ := by
      intro x hx hxS
      exact hx ⟨hST hxS, xstar, hreg x hxS, hfx⟩
    calc uniformOn (Set.univ : Set α) G ≤ uniformOn (Set.univ : Set α) (↑S : Set α)ᶜ :=
          measure_mono hsub
      _ = 1 - uniformOn (Set.univ : Set α) ↑S := prob_compl_eq_one_sub (hall _)
      _ = 1 - (S.card : ℝ≥0∞) / Fintype.card α := by rw [hunif]
  -- expected cost of one raw sample
  have hτ : ∀ i, ∫⁻ ω, c (Z i ω) ∂P
      ≤ p + τsearch * ((T.card : ℝ≥0∞) / Fintype.card α) := by
    intro i
    rw [← lintegral_map hc (hZm i), hZlaw i]
    have hsplit : c = fun x => p + (↑T : Set α).indicator searchCost x := by
      funext x
      simp only [hcdef, Set.indicator_apply, Finset.mem_coe]
    rw [hsplit, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator (hall _)]
    gcongr
    calc ∫⁻ x in (↑T : Set α), searchCost x ∂uniformOn Set.univ
        ≤ ∫⁻ _x in (↑T : Set α), τsearch ∂uniformOn Set.univ :=
          setLIntegral_mono measurable_const fun x hx => hsearch x hx
      _ = τsearch * ((T.card : ℝ≥0∞) / Fintype.card α) := by
          rw [setLIntegral_const, hunif]
  have key := geom_sum_bound Z hZm hZind G (hall _) c hc _ _ hq hτ
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hSle,
    ENNReal.inv_div (a := (S.card : ℝ≥0∞)) (b := (Fintype.card α : ℝ≥0∞)) (Or.inl hntop)
      (Or.inl hn0)] at key
  calc ∫⁻ ω, rsSteps T region f p searchCost (fun j => Z j ω) ∂P
      ≤ (p + τsearch * ((T.card : ℝ≥0∞) / Fintype.card α)) *
          ((Fintype.card α : ℝ≥0∞) / S.card) := by
        refine le_trans (le_of_eq ?_) key
        unfold rsSteps
        refine lintegral_congr fun ω => tsum_congr fun i => ?_
        simp only [hGdef, hcdef, Set.mem_setOf_eq]
    _ = ((Fintype.card α : ℝ≥0∞) / S.card) * p + ((T.card : ℝ≥0∞) / S.card) * τsearch := by
        simp only [div_eq_mul_inv]
        calc (p + τsearch * ((T.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹)) *
              ((Fintype.card α : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹)
            = (Fintype.card α : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ * p
              + (T.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ * τsearch *
                ((Fintype.card α : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)) := by ring
          _ = _ := by rw [ENNReal.inv_mul_cancel hn0 hntop, mul_one]
