-- Prove2me | solution 1 for GivenDegreeSeq.MeanPolytope.theorem_1_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:29:52.979286+00:00
-- url     : https://prove2.me/submissions/a667c0d4-5633-4935-afe4-f3bd525b780d

import Mathlib
import Definitions.hex_07.hex_ed.Def_GivenDegreeSeq_MeanPolytope_Model

namespace GDS1

open MeasureTheory

/-- Singletons of graphs are measurable for Mathlib's σ-algebra on `SimpleGraph (Fin n)`. -/
lemma gds_measurableSet_singleton {n : ℕ} (G : SimpleGraph (Fin n)) :
    MeasurableSet ({G} : Set (SimpleGraph (Fin n))) :=
  ⟨{G.Adj}, measurableSet_singleton _, by
    ext H; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => SimpleGraph.ext h, fun h => h ▸ rfl⟩⟩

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

open Classical in
/-- Edge marginal: the total weight of graphs containing the pair `a < b` is `q a b`. -/
lemma gds_edge_marginal {n : ℕ} (q : Fin n → Fin n → ℝ) {a b : Fin n} (hab : a < b) :
    ∑ G : SimpleGraph (Fin n), (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      (if G.Adj i j then q i j else 1 - q i j)) * (if G.Adj a b then 1 else 0) = q a b := by
  classical
  set q' : Fin n → Fin n → ℝ := fun i j => if i = a ∧ j = b then 1 else q i j with hq'
  set s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hs
  have hmem : (a, b) ∈ s := by simp [hs, hab]
  have key : ∀ G : SimpleGraph (Fin n),
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (if G.Adj i j then q i j else 1 - q i j)) * (if G.Adj a b then 1 else 0) =
      q a b * ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (if G.Adj i j then q' i j else 1 - q' i j) := by
    intro G
    simp_rw [gds_prod_pairs]
    rw [← Finset.mul_prod_erase s _ hmem, ← Finset.mul_prod_erase s _ hmem]
    have hrest : ∏ p ∈ s.erase (a, b), (if G.Adj p.1 p.2 then q p.1 p.2 else 1 - q p.1 p.2) =
        ∏ p ∈ s.erase (a, b), (if G.Adj p.1 p.2 then q' p.1 p.2 else 1 - q' p.1 p.2) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hne : ¬ (p.1 = a ∧ p.2 = b) := by
        rintro ⟨h1, h2⟩; exact (Finset.mem_erase.1 hp).1 (Prod.ext h1 h2)
      simp [hq', hne]
    rw [hrest]
    by_cases h : G.Adj a b <;> simp [h, hq']
  simp_rw [key, ← Finset.mul_sum, gds_sum_weights, mul_one]

instance gds_discrete {n : ℕ} : DiscreteMeasurableSpace (SimpleGraph (Fin n)) where
  forall_measurableSet S := by
    rw [← Set.biUnion_of_singleton S]
    exact S.toFinite.measurableSet_biUnion fun G _ => gds_measurableSet_singleton G

open Classical in
/-- The integral against `betaModel` is the weighted finite sum. -/
lemma gds_integral_betaModel {n : ℕ} (β : Fin n → ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂ GivenDegreeSeq.MeanPolytope.betaModel β =
      ∑ G, GivenDegreeSeq.MeanPolytope.graphWeight β G * f G := by
  rw [GivenDegreeSeq.MeanPolytope.betaModel, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun G _ => ?_
    have h0 : 0 ≤ GivenDegreeSeq.MeanPolytope.graphWeight β G := by
      unfold GivenDegreeSeq.MeanPolytope.graphWeight; convert gds_weight_nonneg β G
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h0, smul_eq_mul]
  · intro G _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem main {n : ℕ} :
    (∀ (x : Fin n → ℝ) (i : Fin n),
        ∫ G, GivenDegreeSeq.MeanPolytope.degSeq G i ∂ GivenDegreeSeq.MeanPolytope.betaModel x =
          GivenDegreeSeq.MeanPolytope.g x i) ∧
      GivenDegreeSeq.MeanPolytope.R n = Set.range (GivenDegreeSeq.MeanPolytope.g (n := n)) := by
  classical
  have h1 : ∀ (x : Fin n → ℝ) (i : Fin n),
      ∫ G, GivenDegreeSeq.MeanPolytope.degSeq G i ∂ GivenDegreeSeq.MeanPolytope.betaModel x =
        GivenDegreeSeq.MeanPolytope.g x i := by
    intro x i
    rw [gds_integral_betaModel]
    have hdeg : ∀ G : SimpleGraph (Fin n), GivenDegreeSeq.MeanPolytope.degSeq G i =
        ∑ j ∈ Finset.univ.erase i, (if G.Adj i j then (1 : ℝ) else 0) := by
      intro G
      rw [Finset.sum_erase _ (by simp), GivenDegreeSeq.MeanPolytope.degSeq]
      simp only [← SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter, Finset.sum_boole]
    simp_rw [hdeg, Finset.mul_sum]
    rw [Finset.sum_comm, GivenDegreeSeq.MeanPolytope.g]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    unfold GivenDegreeSeq.MeanPolytope.graphWeight
    rcases lt_or_gt_of_ne hji with h | h
    · simp_rw [SimpleGraph.adj_comm _ i j]
      rw [gds_edge_marginal _ h]
      unfold GivenDegreeSeq.FixedPoint.edgeProb
      rw [add_comm (x j)]
    · rw [gds_edge_marginal _ h]
      rfl
  refine ⟨h1, ?_⟩
  unfold GivenDegreeSeq.MeanPolytope.R
  congr 1
  funext x i
  exact h1 x i

end GDS1

namespace GDS2

open MeasureTheory

instance gds_measurableSingletonClass {n : ℕ} :
    MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun G => ⟨{G.Adj}, measurableSet_singleton _, by
    ext H; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => SimpleGraph.ext h, fun h => h ▸ rfl⟩⟩⟩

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

open Classical in
lemma gds_graphWeight_sum {n : ℕ} (β : Fin n → ℝ) :
    ∑ G : SimpleGraph (Fin n), GivenDegreeSeq.MeanPolytope.graphWeight β G = 1 := by
  unfold GivenDegreeSeq.MeanPolytope.graphWeight
  exact gds_sum_weights _

lemma gds_R_subset {n : ℕ} :
    GivenDegreeSeq.MeanPolytope.R n ⊆ convexHull ℝ (GivenDegreeSeq.MeanPolytope.D n) := by
  classical
  rintro _ ⟨β, rfl⟩
  have hw : ∀ G, 0 ≤ GivenDegreeSeq.MeanPolytope.graphWeight β G := fun G => by
    unfold GivenDegreeSeq.MeanPolytope.graphWeight; exact gds_weight_nonneg β G
  have hy : (fun i => ∫ G, GivenDegreeSeq.MeanPolytope.degSeq G i
      ∂ GivenDegreeSeq.MeanPolytope.betaModel β) =
      ∑ G, GivenDegreeSeq.MeanPolytope.graphWeight β G • GivenDegreeSeq.MeanPolytope.degSeq G := by
    funext i
    rw [GivenDegreeSeq.MeanPolytope.betaModel, integral_finsetSum_measure]
    · simp only [integral_smul_measure, integral_dirac, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ENNReal.toReal_ofReal (hw _)]
    · intro G _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (fun i => _) ∈ _
  rw [hy]
  refine (convex_convexHull ℝ _).sum_mem (fun G _ => hw G) (gds_graphWeight_sum β) ?_
  intro G _
  exact subset_convexHull ℝ _ ⟨G, rfl⟩

theorem main (n : ℕ) :
    closure (GivenDegreeSeq.MeanPolytope.R n) ⊆
      convexHull ℝ (GivenDegreeSeq.MeanPolytope.D n) := by
  have hfin : (GivenDegreeSeq.MeanPolytope.D n).Finite := by
    have : GivenDegreeSeq.MeanPolytope.D n =
        Set.range (GivenDegreeSeq.MeanPolytope.degSeq (n := n)) := by
      ext y; simp [GivenDegreeSeq.MeanPolytope.D, eq_comm]
    rw [this]; exact Set.finite_range _
  exact closure_minimal gds_R_subset (hfin.isCompact_convexHull ℝ).isClosed

end GDS2

namespace GDS3

open GivenDegreeSeq.MeanPolytope

open Classical in
lemma gds_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    ∑ i, x i * degSeq G i =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (if G.Adj i j then x i + x j else 0) := by
  classical
  have hdeg : ∀ i, degSeq G i = ∑ j, (if G.Adj i j then (1 : ℝ) else 0) := by
    intro i
    simp only [degSeq, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter, Finset.sum_boole]
  have h1 : ∀ i, x i * degSeq G i = ∑ j, (if G.Adj i j then x i else 0) := by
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

lemma gds_fy_D {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) : fy (degSeq G) x ≤ 0 := by
  unfold fy
  rw [gds_sum_deg, sub_nonpos]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · calc x i + x j = Real.log (Real.exp (x i + x j)) := (Real.log_exp _).symm
      _ ≤ Real.log (1 + Real.exp (x i + x j)) :=
        Real.log_le_log (Real.exp_pos _) (by linarith)
  · exact Real.log_nonneg (by linarith [Real.exp_pos (x i + x j)])

theorem main {n : ℕ} :
    ∀ y ∈ convexHull ℝ (GivenDegreeSeq.MeanPolytope.D n), ∀ x : Fin n → ℝ,
      GivenDegreeSeq.MeanPolytope.fy y x ≤ 0 := by
  intro y hy x
  set C := ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    Real.log (1 + Real.exp (x i + x j))
  have hlin : IsLinearMap ℝ (fun y : Fin n → ℝ => ∑ i, x i * y i) :=
    ⟨fun a b => by simp [mul_add, Finset.sum_add_distrib],
     fun c a => by simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring⟩
  have hS : convexHull ℝ (D n) ⊆ {y | ∑ i, x i * y i ≤ C} := by
    refine convexHull_min ?_ (convex_halfSpace_le hlin C)
    rintro _ ⟨G, rfl⟩
    have := gds_fy_D G x
    unfold fy at this
    simp only [Set.mem_ofPred_eq]; linarith
  have := hS hy
  simp only [Set.mem_ofPred_eq] at this
  unfold fy; linarith

end GDS3

namespace GDS4

open GivenDegreeSeq.MeanPolytope

noncomputable def gdsSig (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

lemma gdsSig_hasDerivAt (t : ℝ) :
    HasDerivAt gdsSig (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have h := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1) (by positivity)
  refine h.congr_deriv ?_
  ring

lemma gdsSig_deriv_le (t : ℝ) : ‖Real.exp t / (1 + Real.exp t) ^ 2‖ ≤ 1 := by
  have he := Real.exp_pos t
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
  nlinarith

theorem main {n : ℕ} (y : Fin n → ℝ) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin n) => fy y x.ofLp) ∧
      Differentiable ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => fy y x.ofLp)) ∧
        ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => fy y x.ofLp)) x‖ ≤ C := by
  set E := EuclideanSpace ℝ (Fin n)
  let P : Fin n → (E →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  let L : Fin n → Fin n → (E →L[ℝ] ℝ) := fun i j => P i + P j
  have hp : ∀ i (x : E), HasFDerivAt (fun z : E => z.ofLp i) (P i) x :=
    fun i x => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hs : ∀ i j (x : E), HasFDerivAt (fun z : E => z.ofLp i + z.ofLp j) (L i j) x :=
    fun i j x => (hp i x).fun_add (hp j x)
  let D : E → (E →L[ℝ] ℝ) := fun x => ∑ i, y i • P i -
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), gdsSig (x.ofLp i + x.ofLp j) • L i j
  have hf : ∀ x : E, HasFDerivAt (fun z : E => fy y z.ofLp) (D x) x := by
    intro x
    have hl : ∀ i j, HasFDerivAt (fun z : E => Real.log (1 + Real.exp (z.ofLp i + z.ofLp j)))
        (gdsSig (x.ofLp i + x.ofLp j) • L i j) x := by
      intro i j
      have h1 := (((hs i j x).exp.const_add 1).log (by positivity))
      refine h1.congr_fderiv ?_
      rw [smul_smul, inv_mul_eq_div]
      rfl
    unfold fy
    refine (HasFDerivAt.fun_sum fun i _ => ?_).sub
      (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hl i j)
    simpa [smul_eq_mul, mul_comm] using (hp i x).mul_const (y i)
  have hfd : fderiv ℝ (fun z : E => fy y z.ofLp) = D := funext fun x => (hf x).fderiv
  let D2 : E → (E →L[ℝ] E →L[ℝ] ℝ) := fun x =>
    -∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      ((Real.exp (x.ofLp i + x.ofLp j) / (1 + Real.exp (x.ofLp i + x.ofLp j)) ^ 2) • L i j).smulRight
        (L i j)
  have hD : ∀ x : E, HasFDerivAt D (D2 x) x := by
    intro x
    have h := (hasFDerivAt_const (∑ i, y i • P i) x).sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasFDerivAt.fun_sum (u := Finset.univ.filter (fun j => i < j)) fun j _ =>
        (((gdsSig_hasDerivAt _).comp_hasFDerivAt x (hs i j x))).smul_const (L i j))
    refine h.congr_fderiv ?_
    simp [D2]
  refine ⟨fun x => (hf x).differentiableAt, ?_, ?_⟩
  · rw [hfd]; exact fun x => (hD x).differentiableAt
  · refine ⟨∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), ‖L i j‖ * ‖L i j‖, fun x => ?_⟩
    rw [hfd, (hD x).fderiv]
    simp only [D2]
    refine (norm_neg (E := E →L[ℝ] E →L[ℝ] ℝ) _).trans_le ?_
    refine (norm_sum_le (E := E →L[ℝ] E →L[ℝ] ℝ) _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le (E := E →L[ℝ] E →L[ℝ] ℝ) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) (gdsSig_deriv_le _))

end GDS4

namespace GDS5

open Filter Topology

theorem gds_taylor_lower {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (fderiv ℝ f)) (C : ℝ)
    (hC : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (ht : 0 ≤ t) :
    f x + t * ‖gradient f x‖ ^ 2 - C * t ^ 2 * ‖gradient f x‖ ^ 2 / 2 ≤
      f (x + t • gradient f x) := by
  set g := gradient f x with hg
  have hgg : fderiv ℝ f x g = ‖g‖ ^ 2 := by
    rw [hg, gradient, ← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq]
  let ψ : ℝ → ℝ := fun s => f (x + s • g) - s * ‖g‖ ^ 2 + C * s ^ 2 * ‖g‖ ^ 2 / 2
  have hder : ∀ s, HasDerivAt ψ
      (fderiv ℝ f (x + s • g) g - ‖g‖ ^ 2 + C * s * ‖g‖ ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x + s • g) g s := by
      simpa using ((hasDerivAt_id s).smul_const g).const_add x
    have h2 := (hf (x + s • g)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 := ((hasDerivAt_id s).mul_const (‖g‖ ^ 2))
    have h4 := (((hasDerivAt_pow 2 s).const_mul C).mul_const (‖g‖ ^ 2)).div_const 2
    exact ((h2.sub h3).add h4 : HasDerivAt ψ _ s).congr_deriv (by simp; ring)
  have hmono : MonotoneOn ψ (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => (hder s).hasDerivWithinAt)
    intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hmvt : ‖fderiv ℝ f (x + s • g) - fderiv ℝ f x‖ ≤ C * ‖(x + s • g) - x‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf2 z) (fun z _ => hC z)
        trivial trivial
    have hnorm : ‖(x + s • g) - x‖ = s * ‖g‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
    have hop : |(fderiv ℝ f (x + s • g) - fderiv ℝ f x) g| ≤
        ‖fderiv ℝ f (x + s • g) - fderiv ℝ f x‖ * ‖g‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
    have hsub : (fderiv ℝ f (x + s • g) - fderiv ℝ f x) g =
        fderiv ℝ f (x + s • g) g - ‖g‖ ^ 2 := by
      rw [sub_apply, hgg]
    rw [hsub] at hop
    have := (abs_le.mp hop).1
    have hb : ‖fderiv ℝ f (x + s • g) - fderiv ℝ f x‖ * ‖g‖ ≤ C * (s * ‖g‖) * ‖g‖ := by
      rw [← hnorm]; exact mul_le_mul_of_nonneg_right hmvt (norm_nonneg _)
    nlinarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (show t ∈ Set.Ici (0:ℝ) from ht) ht
  simp only [ψ, zero_smul, add_zero, zero_mul, sub_zero] at this
  nlinarith

theorem main {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (fderiv ℝ f)) (hbdd : BddAbove (Set.range f)) (C : ℝ)
    (hC : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) :
    (∀ x, ‖gradient f x‖ ^ 2 ≤ 2 * C * ((⨆ z, f z) - f x)) ∧
      ∃ xs : ℕ → EuclideanSpace ℝ (Fin n), Tendsto (fun k => gradient f (xs k)) atTop (𝓝 0) := by
  have hle : ∀ z, f z ≤ ⨆ z, f z := fun z => le_ciSup hbdd z
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)) (hC 0)
  have key : ∀ x, ‖gradient f x‖ ^ 2 ≤ 2 * C * ((⨆ z, f z) - f x) := by
    intro x
    set M := ⨆ z, f z
    set a := ‖gradient f x‖ ^ 2 with ha
    have ha0 : 0 ≤ a := by positivity
    have hT : ∀ t, 0 ≤ t → t * a - C * t ^ 2 * a / 2 ≤ M - f x := by
      intro t ht
      have := gds_taylor_lower f hf hf2 C hC x t ht
      have := hle (x + t • gradient f x)
      linarith
    rcases hC0.lt_or_eq with hCp | hCz
    · have := hT (1 / C) (by positivity)
      have e : 1 / C * a - C * (1 / C) ^ 2 * a / 2 = a / (2 * C) := by
        field_simp; ring
      rw [e, div_le_iff₀ (by positivity)] at this
      linarith
    · subst hCz
      have hMf : 0 ≤ M - f x := by linarith [hle x]
      by_contra hcon
      have hapos : 0 < a := by
        rcases ha0.lt_or_eq with h | h
        · exact h
        · exfalso; apply hcon; rw [← h]; simp
      have := hT ((M - f x) / a + 1) (by positivity)
      have e : ((M - f x) / a + 1) * a = (M - f x) + a := by
        field_simp
      nlinarith
  refine ⟨key, ?_⟩
  have hex : ∀ k : ℕ, ∃ z, (⨆ z, f z) - 1 / ((k : ℝ) + 1) < f z := by
    intro k
    have hk : (0:ℝ) < 1 / ((k:ℝ)+1) := by positivity
    exact exists_lt_of_lt_ciSup (by linarith)
  choose xs hxs using hex
  refine ⟨xs, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun k => ‖gradient f (xs k)‖ ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ => 2 * C * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * C)
    apply squeeze_zero (fun k => by positivity) _ hlim
    intro k
    have := key (xs k)
    have := hxs k
    nlinarith
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

end GDS5

namespace GDS6

open GivenDegreeSeq.MeanPolytope

lemma gds_regroup {n : ℕ} (c : Fin n → Fin n → ℝ) (hc : ∀ i j, c i j = c j i) (v : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), c i j * (v i + v j) =
      ∑ i : Fin n, v i * ∑ j ∈ Finset.univ.erase i, c i j := by
  have hR : ∀ i, v i * ∑ j ∈ Finset.univ.erase i, c i j =
      ∑ j, ((if i < j then c i j * v i else 0) + (if j < i then c j i * v i else 0)) := by
    intro i
    rw [Finset.mul_sum, ← Finset.filter_ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne', not_lt.2 h.le, mul_comm]
    · simp
    · simp [h, h.ne, not_lt.2 h.le, mul_comm, hc i j]
  simp_rw [hR, Finset.sum_add_distrib, Finset.sum_filter, mul_add]
  rw [Finset.sum_comm (f := fun i j : Fin n => if j < i then c j i * v i else (0:ℝ))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem main {n : ℕ} (y : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun z : EuclideanSpace ℝ (Fin n) => fy y z.ofLp) x = WithLp.toLp 2 (y - g x.ofLp) := by
  have hp : ∀ i, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp i) (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  set c : Fin n → Fin n → ℝ := fun i j =>
    Real.exp (x.ofLp i + x.ofLp j) / (1 + Real.exp (x.ofLp i + x.ofLp j)) with hcdef
  have hl : ∀ i j, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => Real.log (1 + Real.exp (z.ofLp i + z.ofLp j)))
      (c i j • ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) + EuclideanSpace.proj j)) x := by
    intro i j
    have h1 := (((hp i).fun_add (hp j)).exp.const_add 1).log (by positivity)
    refine h1.congr_fderiv ?_
    rw [smul_smul, inv_mul_eq_div]
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => fy y z.ofLp)
      (∑ i, y i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          c i j • ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) + EuclideanSpace.proj j)) x := by
    unfold fy
    refine (HasFDerivAt.fun_sum fun i _ => ?_).sub (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hl i j)
    simpa [smul_eq_mul, mul_comm] using (hp i).mul_const (y i)
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_)).gradient
  ext v
  have key := gds_regroup c (fun i j => by simp only [hcdef, add_comm]) v.ofLp
  simp only [mul_add] at key
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, add_apply,
    EuclideanSpace.proj, smul_eq_mul, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    PiLp.proj_apply, mul_add, key, Pi.sub_apply, RCLike.inner_apply,
    conj_trivial]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [g, hcdef]
  ring

end GDS6

open GivenDegreeSeq.MeanPolytope Filter Topology

theorem solution (n : ℕ) : convexHull ℝ (D n) = closure (R n) := by
  refine le_antisymm ?_ (GDS2.main n)
  intro y hy
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => fy y x.ofLp with hf
  obtain ⟨h1, h2, C, hC⟩ := GDS4.main (n := n) y
  have hbdd : BddAbove (Set.range f) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact GDS3.main y hy x.ofLp⟩
  obtain ⟨-, xs, hxs⟩ := GDS5.main f h1 h2 hbdd C hC
  have ht : Tendsto (fun k => g (xs k).ofLp) atTop (𝓝 y) := by
    have h0 : Tendsto (fun k => (gradient f (xs k)).ofLp) atTop (𝓝 (0 : Fin n → ℝ)) := by
      have := ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).tendsto 0).comp hxs
      simpa [Function.comp_def] using this
    have h3 : (fun k => (gradient f (xs k)).ofLp) = fun k => y - g (xs k).ofLp := by
      funext k; rw [hf, GDS6.main]
    rw [h3] at h0
    have := (tendsto_const_nhds (x := y)).sub h0
    simpa using this
  rw [(GDS1.main (n := n)).2]
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun k => ⟨_, rfl⟩)
