-- Prove2me | solution 1 for GivenDegreeSeq.MeanPolytope.beta_model_prob
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:48:19.705068+00:00
-- url     : https://prove2.me/submissions/103bbbea-492e-4eed-a4cd-cb626241ad01

import Mathlib
import Definitions.hex_07.hex_ed.Def_GivenDegreeSeq_MeanPolytope_Model

open MeasureTheory

/-- Singletons of graphs are measurable for Mathlib's σ-algebra on `SimpleGraph (Fin n)`. -/
lemma gds_measurableSet_singleton {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) :=
  ⟨{G.Adj}, measurableSet_singleton _, by
    ext H; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => SimpleGraph.ext h, fun h => h ▸ rfl⟩⟩

/-- A finite sum of weighted Dirac masses evaluated at a singleton. -/
lemma gds_sum_dirac_singleton {n : ℕ} (w : SimpleGraph (Fin n) → ENNReal)
    (G : SimpleGraph (Fin n)) :
    (∑ H : SimpleGraph (Fin n), w H • Measure.dirac H) {G} = w G := by
  classical
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [Measure.smul_apply, Measure.dirac_apply' _ (gds_measurableSet_singleton G),
    Set.indicator_apply, Set.mem_singleton_iff, smul_eq_mul]
  simp

/-- The double product over `i < j` as a product over the pairs `p` with `p.1 < p.2`. -/
lemma gds_prod_pairs {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), F i j =
      ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), F p.1 p.2 := by
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_filter]

open Classical in
/-- Independent edges: the edge weights sum to one over all graphs. -/
lemma gds_sum_weights {n : ℕ} (q : Fin n → Fin n → ℝ) :
    ∑ G : SimpleGraph (Fin n), ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (if G.Adj i j then q i j else 1 - q i j) = 1 := by
  classical
  set s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hs
  simp_rw [gds_prod_pairs]
  have hone : ∏ p ∈ s, (q p.1 p.2 + (1 - q p.1 p.2)) = 1 := by simp
  rw [Finset.prod_add] at hone
  refine Eq.trans ?_ hone
  refine Finset.sum_nbij' (fun G => s.filter (fun p => G.Adj p.1 p.2))
    (fun t => SimpleGraph.fromRel (fun i j => (i, j) ∈ t)) ?_ ?_ ?_ ?_ ?_
  · intro G _; simp [Finset.mem_powerset]
  · intro t _; simp
  · intro G _
    ext i j
    simp only [SimpleGraph.fromRel_adj, Finset.mem_filter, hs, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, (⟨_, h⟩ | ⟨_, h⟩)⟩
      · exact h
      · exact G.adj_symm h
    · intro h
      refine ⟨G.ne_of_adj h, ?_⟩
      rcases lt_or_gt_of_ne (G.ne_of_adj h) with hij | hij
      · exact Or.inl ⟨hij, h⟩
      · exact Or.inr ⟨hij, G.adj_symm h⟩
  · intro t ht
    rw [Finset.mem_powerset] at ht
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hp, _, (h | h)⟩
      · exact h
      · exfalso
        have h1 := (Finset.mem_filter.1 hp).2
        have h2 := (Finset.mem_filter.1 (ht h)).2
        exact lt_asymm h1 h2
    · intro h
      have hp := ht h
      exact ⟨hp, ne_of_lt (Finset.mem_filter.1 hp).2, Or.inl h⟩
  · intro G _
    rw [Finset.prod_ite]
    congr 1
    congr 1
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, hs, Finset.mem_univ, true_and]
    tauto

open Classical in
/-- `Σ_i x_i deg_G(i) = Σ_{i<j, ij ∈ G} (x_i + x_j)`. -/
lemma gds_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    ∑ i, x i * (G.degree i : ℝ) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if G.Adj i j then x i + x j else 0) := by
  have hdeg : ∀ i, (G.degree i : ℝ) = ∑ j, (if G.Adj i j then (1 : ℝ) else 0) := by
    intro i
    simp only [← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, Finset.sum_boole]
  have h1 : ∀ i, x i * (G.degree i : ℝ) = ∑ j, (if G.Adj i j then x i else 0) := by
    intro i; rw [hdeg, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [h1, Finset.sum_filter]
  have h2 : ∀ i j : Fin n, (if i < j then (if G.Adj i j then x i + x j else 0) else 0) =
      (if i < j then (if G.Adj i j then x i else 0) else 0) +
      (if i < j then (if G.Adj i j then x j else 0) else 0) := by
    intro i j; split_ifs <;> simp
  simp_rw [h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then (if G.Adj i j then x j else 0) else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have : ¬ j < i := lt_asymm hij
    simp [hij, this]
  · by_cases hji : j < i
    · simp [hij, hji, G.adj_comm j i]
    · have : i = j := le_antisymm (not_lt.1 hji) (not_lt.1 hij)
      subst this; simp

open Classical in
/-- The independent-edge weight equals the exponential-family formula. -/
lemma gds_weight_formula {n : ℕ} (β : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (if G.Adj i j then GivenDegreeSeq.FixedPoint.edgeProb β i j
        else 1 - GivenDegreeSeq.FixedPoint.edgeProb β i j) =
      Real.exp (∑ i, β i * (G.degree i : ℝ)) /
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (1 + Real.exp (β i + β j)) := by
  have hfac : ∀ i j : Fin n,
      (if G.Adj i j then GivenDegreeSeq.FixedPoint.edgeProb β i j
        else 1 - GivenDegreeSeq.FixedPoint.edgeProb β i j) =
      Real.exp (if G.Adj i j then β i + β j else 0) / (1 + Real.exp (β i + β j)) := by
    intro i j
    have hpos : (0 : ℝ) < 1 + Real.exp (β i + β j) := by positivity
    unfold GivenDegreeSeq.FixedPoint.edgeProb
    split_ifs
    · rfl
    · rw [Real.exp_zero]; field_simp; ring
  simp_rw [hfac, Finset.prod_div_distrib, ← Real.exp_sum, gds_sum_deg]

/-- Each independent-edge factor is nonnegative. -/
lemma gds_edgeProb_mem {n : ℕ} (β : Fin n → ℝ) (i j : Fin n) :
    0 ≤ GivenDegreeSeq.FixedPoint.edgeProb β i j ∧
      GivenDegreeSeq.FixedPoint.edgeProb β i j ≤ 1 := by
  unfold GivenDegreeSeq.FixedPoint.edgeProb
  have h := Real.exp_pos (β i + β j)
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]; linarith

open Classical in
lemma gds_weight_nonneg {n : ℕ} (β : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (if G.Adj i j then GivenDegreeSeq.FixedPoint.edgeProb β i j
        else 1 - GivenDegreeSeq.FixedPoint.edgeProb β i j) :=
  Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
    have := gds_edgeProb_mem β i j
    split_ifs <;> linarith

theorem solution {n : ℕ} (β : Fin n → ℝ) :
    IsProbabilityMeasure (GivenDegreeSeq.MeanPolytope.betaModel β) ∧
      ∀ G : SimpleGraph (Fin n),
        GivenDegreeSeq.MeanPolytope.betaModel β {G} =
          ENNReal.ofReal
            (Real.exp (∑ i, β i * GivenDegreeSeq.MeanPolytope.degSeq G i) /
              ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
                (1 + Real.exp (β i + β j))) := by
  classical
  refine ⟨⟨?_⟩, fun G => ?_⟩
  · rw [GivenDegreeSeq.MeanPolytope.betaModel, Measure.coe_finsetSum, Finset.sum_apply]
    simp_rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    unfold GivenDegreeSeq.MeanPolytope.graphWeight
    rw [← ENNReal.ofReal_sum_of_nonneg fun G _ => gds_weight_nonneg β G]
    rw [gds_sum_weights, ENNReal.ofReal_one]
  · rw [GivenDegreeSeq.MeanPolytope.betaModel, gds_sum_dirac_singleton]
    unfold GivenDegreeSeq.MeanPolytope.graphWeight GivenDegreeSeq.MeanPolytope.degSeq
    rw [gds_weight_formula]
