-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.simple_paths_first_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:48:32.091251+00:00
-- url     : https://prove2.me/submissions/4c743be2-c6db-4d6b-8fac-9150fadb9f68

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal


namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem descFact_ineq (j N : ℕ) (hjN : j ≤ N) :
    ∀ k : ℕ, j.descFactorial k * N ^ k ≤ N.descFactorial k * j ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h2 : (j - k) * N ≤ (N - k) * j := by
      rcases le_or_gt k j with h | h
      · have : (j - k) * N + k * N = j * N := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
        have : (N - k) * j + k * j = N * j := by rw [← Nat.add_mul, Nat.sub_add_cancel (h.trans hjN)]
        have : k * j ≤ k * N := Nat.mul_le_mul_left _ hjN
        nlinarith
      · rw [Nat.sub_eq_zero_of_le h.le]; simp
    calc (j - k) * j.descFactorial k * (N ^ k * N)
        = ((j - k) * N) * (j.descFactorial k * N ^ k) := by ring
      _ ≤ ((N - k) * j) * (N.descFactorial k * j ^ k) := Nat.mul_le_mul h2 ih
      _ = (N - k) * N.descFactorial k * (j ^ k * j) := by ring

theorem choose_ineq (j N k : ℕ) (hkj : k ≤ j) (hjN : j ≤ N) :
    (N - k).choose (j - k) * N ^ k ≤ N.choose j * j ^ k := by
  have hcm := Nat.choose_mul (n := N) (k := j) (s := k) hkj
  have hpos : 0 < N.choose k * k.factorial :=
    Nat.mul_pos (Nat.choose_pos (hkj.trans hjN)) (Nat.factorial_pos k)
  have hd := descFact_ineq j N hjN k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hd
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc (N - k).choose (j - k) * N ^ k * (N.choose k * k.factorial)
      = N.choose j * (k.factorial * j.choose k * N ^ k) := by
        rw [show (N - k).choose (j - k) * N ^ k * (N.choose k * k.factorial)
          = (N.choose k * (N - k).choose (j - k)) * (k.factorial * N ^ k) by ring, ← hcm]; ring
    _ ≤ N.choose j * (k.factorial * N.choose k * j ^ k) := Nat.mul_le_mul_left _ hd
    _ = N.choose j * j ^ k * (N.choose k * k.factorial) := by ring

theorem card_filter_superset {α : Type*} [DecidableEq α] (U A : Finset α) (hA : A ⊆ U) (j : ℕ)
    (hkj : A.card ≤ j) :
    ((U.powersetCard j).filter (fun S => A ⊆ S)).card = (U.card - A.card).choose (j - A.card) := by
  rw [← Finset.card_sdiff_of_subset hA, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun S => S \ A) (fun T => T ∪ A) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.mem_coe,
      Finset.mem_filter] at hS ⊢
    refine ⟨Finset.sdiff_subset_sdiff hS.1.1 le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.mem_coe,
      Finset.mem_filter] at hT ⊢
    have hdis : Disjoint T A := by
      rw [Finset.disjoint_left]; intro a ha haA
      have := hT.1 ha; simp at this; exact this.2 haA
    refine ⟨⟨Finset.union_subset (hT.1.trans Finset.sdiff_subset) hA, ?_⟩,
      Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdis, hT.2]; omega
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.mem_coe,
      Finset.mem_filter] at hS
    exact Finset.sdiff_union_of_subset hS.2
  · intro T hT
    simp only [Finset.mem_powersetCard, Finset.mem_coe] at hT
    ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · intro h; refine ⟨Or.inl h, ?_⟩
      have := hT.1 h; simp at this; exact this.2

theorem card_offDiagPairs : (offDiagPairs n).card = numPairs n := by
  unfold offDiagPairs numPairs
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

theorem arcSets_eq (j : ℕ) :
    arcSetsOfSize n j = ↑((offDiagPairs n).powersetCard j) := by
  ext S; simp [arcSetsOfSize, Finset.mem_powersetCard]

/-- A fixed `k`-set of off-diagonal pairs is contained in a uniform `j`-set with probability
at most `(j/N)^k`. -/
theorem uniform_superset_le (j : ℕ) (hj : j ≤ numPairs n) (A : Finset (Fin n × Fin n))
    (hA : A ⊆ offDiagPairs n) :
    uniformOn (arcSetsOfSize n j) {S | A ⊆ S} ≤
      ENNReal.ofReal (((j : ℝ) / numPairs n) ^ A.card) := by
  classical
  set U := offDiagPairs n
  set N := numPairs n
  have hUc : U.card = N := card_offDiagPairs
  rw [arcSets_eq]
  have hmeas : MeasurableSet (↑(U.powersetCard j) : Set (Finset (Fin n × Fin n))) :=
    (Set.to_countable _).measurableSet
  have hset : (↑(U.powersetCard j) : Set (Finset (Fin n × Fin n))) ∩ {S | A ⊆ S} =
      ↑((U.powersetCard j).filter (fun S => A ⊆ S)) := by
    ext S; simp
  have hre : uniformOn (↑(U.powersetCard j) : Set (Finset (Fin n × Fin n))) {S | A ⊆ S} =
      uniformOn (↑(U.powersetCard j) : Set (Finset (Fin n × Fin n)))
        ↑((U.powersetCard j).filter (fun S => A ⊆ S)) := by
    rw [uniformOn, ← cond_inter_self hmeas, hset]
  rw [hre]
  rw [uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  rcases lt_or_ge j A.card with hlt | hkj
  · have : (U.powersetCard j).filter (fun S => A ⊆ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hAS
      rw [Finset.mem_powersetCard] at hS
      have := Finset.card_le_card hAS; omega
    rw [this]; simp
  rw [card_filter_superset U A hA j hkj, Finset.card_powersetCard, hUc]
  set k := A.card
  have hNj : 0 < N.choose j := Nat.choose_pos hj
  have hci := choose_ineq j N k hkj hj
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]; simp only [Nat.sub_zero, Nat.choose_zero_right, pow_zero, ENNReal.ofReal_one]
    exact ENNReal.div_self_le_one
  have hN : 0 < N := lt_of_lt_of_le (lt_of_lt_of_le hkpos hkj) hj
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hNj)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow, div_le_div_iff₀ (by exact_mod_cast hNj) (by positivity)]
  rw [mul_comm ((j:ℝ) ^ k)]; exact_mod_cast hci

end ExactDynamicSSSP.ExpectedUpdate.PK


namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

/-- `ψ_m(u) = (u/C)^m/m!` for `u ≥ 0`, and `0` for `u < 0`. -/
noncomputable def psi (C : ℝ) (m : ℕ) (u : ℝ) : ℝ≥0∞ :=
  if 0 ≤ u then ENNReal.ofReal ((u / C) ^ m / (m.factorial : ℝ)) else 0

theorem unifIco_prob {C : ℝ} (hC : 0 < C) : IsProbabilityMeasure (unifIco C) :=
  cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Ico, hC]) (by simp [Real.volume_Ico])

theorem integral_simplex_step (C : ℝ) (m : ℕ) (t : ℝ) :
    ∫ y in (0 : ℝ)..t, ((t - y) / C) ^ m / (m.factorial : ℝ) =
      t ^ (m + 1) / (C ^ m * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => (x / C) ^ m / (m.factorial : ℝ)) t]
  simp only [sub_self, sub_zero]
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div, integral_pow]
  push_cast
  field_simp
  ring

theorem psi_step {C : ℝ} (hC : 0 < C) (m : ℕ) (t : ℝ) :
    ∫⁻ y, psi C m (t - max y 0) ∂(unifIco C) ≤ psi C (m + 1) t := by
  by_cases ht : 0 ≤ t
  · have hmeasI : MeasurableSet (Set.Ico (0 : ℝ) C) := measurableSet_Ico
    change ∫⁻ y, psi C m (t - max y 0) ∂((volume (Set.Ico (0:ℝ) C))⁻¹ •
      volume.restrict (Set.Ico (0:ℝ) C)) ≤ _
    rw [lintegral_smul_measure, Real.volume_Ico, sub_zero]
    have h1 : ∫⁻ y in Set.Ico (0:ℝ) C, psi C m (t - max y 0) ≤
        ∫⁻ y in Set.Ioc (0:ℝ) t, ENNReal.ofReal (((t - y) / C) ^ m / (m.factorial : ℝ)) := by
      rw [setLIntegral_congr (Ioc_ae_eq_Icc (μ := volume)), ← lintegral_indicator hmeasI,
        ← lintegral_indicator measurableSet_Icc]
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ Set.Ico (0:ℝ) C
      · rw [Set.indicator_of_mem hy]
        have hy0 : max y 0 = y := max_eq_left hy.1
        rw [hy0]
        by_cases hyt : y ≤ t
        · rw [Set.indicator_of_mem (show y ∈ Set.Icc (0:ℝ) t from ⟨hy.1, hyt⟩)]
          unfold psi; rw [if_pos (by linarith)]
        · unfold psi; rw [if_neg (by linarith)]; exact zero_le
      · rw [Set.indicator_of_notMem hy]; exact zero_le
    have h2 : ∫⁻ y in Set.Ioc (0:ℝ) t, ENNReal.ofReal (((t - y) / C) ^ m / (m.factorial : ℝ)) =
        ENNReal.ofReal (t ^ (m + 1) / (C ^ m * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le ht,
        integral_simplex_step C m t]
      · exact (Continuous.integrableOn_Ioc (by fun_prop))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have : 0 ≤ t - y := by linarith [hy.2]
        positivity
    calc (ENNReal.ofReal C)⁻¹ * ∫⁻ y in Set.Ico (0:ℝ) C, psi C m (t - max y 0)
        ≤ (ENNReal.ofReal C)⁻¹ *
            ENNReal.ofReal (t ^ (m + 1) / (C ^ m * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) := by
          rw [← h2]; gcongr
      _ = psi C (m + 1) t := by
          unfold psi; rw [if_pos ht, ← ENNReal.ofReal_inv_of_pos hC,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Nat.factorial_succ]; push_cast
          rw [div_pow]
          field_simp
          ring
  · have : ∀ y : ℝ, psi C m (t - max y 0) = 0 := by
      intro y; unfold psi; rw [if_neg]; have := le_max_right y 0; linarith
    simp only [this, lintegral_zero]; exact zero_le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem simplex_marg {C : ℝ} (hC : 0 < C) (P : Finset ι) (t : ℝ) (V : Finset ι) :
    ∀ x : ι → ℝ, lmarginal (fun _ : ι => unifIco C) V
      (Set.indicator {z : ι → ℝ | ∑ i ∈ P, max (z i) 0 ≤ t} 1) x ≤
      psi C (P ∩ V).card (t - ∑ i ∈ P \ V, max (x i) 0) := by
  haveI := unifIco_prob hC
  have hf : Measurable (Set.indicator {z : ι → ℝ | ∑ i ∈ P, max (z i) 0 ≤ t}
      (1 : (ι → ℝ) → ℝ≥0∞)) := by
    apply Measurable.indicator measurable_const
    exact measurableSet_le (Finset.measurable_sum _ (fun i _ =>
      (measurable_pi_apply i).max measurable_const)) measurable_const
  induction V using Finset.induction_on with
  | empty =>
    intro x
    rw [lmarginal_empty]
    simp only [Finset.inter_empty, Finset.card_empty, Finset.sdiff_empty]
    by_cases h : ∑ i ∈ P, max (x i) 0 ≤ t
    · rw [Set.indicator_of_mem (by exact h)]
      unfold psi; rw [if_pos (by linarith)]; simp
    · rw [Set.indicator_of_notMem (by exact h)]; exact zero_le
  | insert a V ha ih =>
    intro x
    rw [lmarginal_insert _ hf ha]
    calc ∫⁻ y, lmarginal (fun _ : ι => unifIco C) V
          (Set.indicator {z : ι → ℝ | ∑ i ∈ P, max (z i) 0 ≤ t} 1) (Function.update x a y)
          ∂(unifIco C)
        ≤ ∫⁻ y, psi C (P ∩ V).card
            (t - ∑ i ∈ P \ V, max (Function.update x a y i) 0) ∂(unifIco C) :=
          lintegral_mono (fun y => ih _)
      _ ≤ psi C (P ∩ insert a V).card (t - ∑ i ∈ P \ insert a V, max (x i) 0) := by
        by_cases haP : a ∈ P
        · have hPV : P \ V = insert a (P \ insert a V) := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2⟩; by_cases hia : i = a
              · exact Or.inl hia
              · exact Or.inr ⟨h1, by tauto⟩
            · rintro (h | ⟨h1, h2⟩)
              · subst h; exact ⟨haP, ha⟩
              · exact ⟨h1, by tauto⟩
          have hcard : (P ∩ insert a V).card = (P ∩ V).card + 1 := by
            rw [Finset.inter_insert_of_mem haP, Finset.card_insert_of_notMem]
            simp [ha]
          rw [hcard]
          have hsum : ∀ y, ∑ i ∈ P \ V, max (Function.update x a y i) 0 =
              max y 0 + ∑ i ∈ P \ insert a V, max (x i) 0 := by
            intro y
            rw [hPV, Finset.sum_insert (by simp), Function.update_self]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            have : i ≠ a := by simp at hi; exact hi.2.1
            rw [Function.update_of_ne this]
          simp_rw [hsum]
          have := psi_step hC (P ∩ V).card (t - ∑ i ∈ P \ insert a V, max (x i) 0)
          simp_rw [sub_add_eq_sub_sub, sub_right_comm t (max _ 0)] at this ⊢
          convert this using 3
        · have hPV : P \ V = P \ insert a V := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rintro (h | h)
              · subst h; exact haP h1
              · exact h2 h
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inr h)⟩
          have hcard : P ∩ insert a V = P ∩ V := Finset.inter_insert_of_notMem haP
          rw [hcard]
          have hsum : ∀ y, ∑ i ∈ P \ V, max (Function.update x a y i) 0 =
              ∑ i ∈ P \ insert a V, max (x i) 0 := by
            intro y; rw [hPV]
            apply Finset.sum_congr rfl
            intro i hi
            have : i ≠ a := by simp at hi; exact hi.2.1
            rw [Function.update_of_ne this]
          simp_rw [hsum]
          rw [lintegral_const, measure_univ, mul_one]

/-- Positive-simplex bound: `P(Σ_{i ∈ P} max(w_i, 0) ≤ t) ≤ (t/C)^{|P|}/|P|!` under i.i.d.
`U[0, C)` coordinates. -/
theorem simplex_bound {C : ℝ} (hC : 0 < C) (P : Finset ι) (t : ℝ) :
    (Measure.pi fun _ : ι => unifIco C) {w : ι → ℝ | ∑ i ∈ P, max (w i) 0 ≤ t} ≤
      psi C P.card t := by
  haveI := unifIco_prob hC
  have hm : MeasurableSet {w : ι → ℝ | ∑ i ∈ P, max (w i) 0 ≤ t} :=
    measurableSet_le (Finset.measurable_sum _ (fun i _ =>
      (measurable_pi_apply i).max measurable_const)) measurable_const
  rw [← lintegral_indicator_one hm, lintegral_eq_lmarginal_univ 0]
  have := simplex_marg hC P t Finset.univ 0
  simpa using this

end ExactDynamicSSSP.ExpectedUpdate.PK

namespace ExactDynamicSSSP.ExpectedUpdate.PK

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem graph_adj (g : Sample n) (x y : Fin n) :
    g.graph.Adj x y ↔ (x, y) ∈ g.1 ∧ x ≠ y := by
  unfold WDigraph.Adj Sample.graph
  dsimp only
  by_cases h : (x, y) ∈ g.1 ∧ x ≠ y
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

theorem graph_ewt (g : Sample n) {x y : Fin n} (h : g.graph.Adj x y) :
    g.graph.ewt x y = ENNReal.ofReal (g.2 (x, y)) := by
  rw [graph_adj] at h
  unfold WDigraph.ewt Sample.graph
  dsimp only
  rw [if_pos h]; rfl

theorem ofReal_max_zero (r : ℝ) : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- The arcs of a vertex sequence. -/
def arcsOf {k : ℕ} (f : Fin (k + 1) → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin k => (f i.castSucc, f i.succ))

theorem arcMap_inj {k : ℕ} {f : Fin (k + 1) → Fin n} (hf : Function.Injective f) :
    Function.Injective (fun i : Fin k => (f i.castSucc, f i.succ)) := by
  intro i i' h
  have := hf (Prod.mk.inj h).1
  exact Fin.castSucc_injective _ this

theorem card_arcsOf {k : ℕ} {f : Fin (k + 1) → Fin n} (hf : Function.Injective f) :
    (arcsOf f).card = k := by
  unfold arcsOf
  rw [Finset.card_image_of_injective _ (arcMap_inj hf), Finset.card_univ, Fintype.card_fin]

theorem arcsOf_offDiag {k : ℕ} {f : Fin (k + 1) → Fin n} (hf : Function.Injective f) :
    arcsOf f ⊆ offDiagPairs n := by
  intro e he
  unfold arcsOf at he
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨i, rfl⟩ := he
  unfold offDiagPairs
  simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
  intro h
  exact absurd (hf h) (Fin.castSucc_lt_succ (i := i)).ne

theorem gnm_prod {C : ℝ} (hC : 0 < C) (j : ℕ) (T : Set (Finset (Fin n × Fin n))) (W : Set (Fin n × Fin n → ℝ)) :
    gnm n C j (T ×ˢ W) = uniformOn (arcSetsOfSize n j) T * (Measure.pi fun _ => unifIco C) W := by
  haveI := unifIco_prob hC
  unfold gnm
  exact Measure.prod_prod T W

/-- All arcs of a fixed injective sequence are present with probability `≤ (j/N)^k`. -/
theorem gnm_arcs_le {C : ℝ} (hC : 0 < C) {j : ℕ} (hj : j ≤ numPairs n) {k : ℕ}
    {f : Fin (k + 1) → Fin n} (hf : Function.Injective f) :
    gnm n C j (Prod.fst ⁻¹' {S | arcsOf f ⊆ S}) ≤ ENNReal.ofReal (((j : ℝ) / numPairs n) ^ k) := by
  haveI := unifIco_prob hC
  rw [← Set.prod_univ, gnm_prod hC, measure_univ, mul_one]
  have := uniform_superset_le j hj (arcsOf f) (arcsOf_offDiag hf)
  rwa [card_arcsOf hf] at this

theorem event_arcs_sub {k : ℕ} (f : Fin (k + 1) → Fin n) :
    {g : Sample n | ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ)} ⊆
      Prod.fst ⁻¹' {S | arcsOf f ⊆ S} := by
  intro g hg e he
  unfold arcsOf at he
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨i, rfl⟩ := he
  exact ((graph_adj g _ _).1 (hg i)).1

/-- The weighted path event is contained in a product event. -/
theorem event_wpath_sub {k : ℕ} {f : Fin (k + 1) → Fin n} (hf : Function.Injective f)
    {t : ℝ} (ht : 0 ≤ t) :
    {g : Sample n | (∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ)) ∧
        ∑ i : Fin k, g.graph.ewt (f i.castSucc) (f i.succ) ≤ ENNReal.ofReal t} ⊆
      {S | arcsOf f ⊆ S} ×ˢ {w | ∑ e ∈ arcsOf f, max (w e) 0 ≤ t} := by
  rintro g ⟨hadj, hw⟩
  refine ⟨event_arcs_sub f hadj, ?_⟩
  simp only [Set.mem_ofPred_eq]
  unfold arcsOf
  rw [Finset.sum_image (fun i _ i' _ h => arcMap_inj hf h)]
  have : ∑ i : Fin k, g.graph.ewt (f i.castSucc) (f i.succ) =
      ENNReal.ofReal (∑ i : Fin k, max (g.2 (f i.castSucc, f i.succ)) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [graph_ewt g (hadj i), ofReal_max_zero]
  rw [this, ENNReal.ofReal_le_ofReal_iff ht] at hw
  exact hw

theorem gnm_wpath_le {C : ℝ} (hC : 0 < C) {j : ℕ} (hj : j ≤ numPairs n) {k : ℕ}
    {f : Fin (k + 1) → Fin n} (hf : Function.Injective f) {t : ℝ} (ht : 0 ≤ t) :
    gnm n C j ({S | arcsOf f ⊆ S} ×ˢ {w | ∑ e ∈ arcsOf f, max (w e) 0 ≤ t}) ≤
      ENNReal.ofReal (((j : ℝ) / numPairs n) ^ k) * psi C k t := by
  rw [gnm_prod hC]
  have h1 := uniform_superset_le j hj (arcsOf f) (arcsOf_offDiag hf)
  have h2 := simplex_bound hC (arcsOf f) t
  rw [card_arcsOf hf] at h1 h2
  exact mul_le_mul' h1 h2

theorem measurableSet_wpath {k : ℕ} (f : Fin (k + 1) → Fin n) (t : ℝ) :
    MeasurableSet ({S | arcsOf f ⊆ S} ×ˢ {w | ∑ e ∈ arcsOf f, max (w e) 0 ≤ t} :
      Set (Sample n)) :=
  ((Set.to_countable _).measurableSet).prod
    (measurableSet_le (Finset.measurable_sum _ (fun i _ =>
      (measurable_pi_apply i).max measurable_const)) measurable_const)

theorem measurableSet_arcs {k : ℕ} (f : Fin (k + 1) → Fin n) :
    MeasurableSet (Prod.fst ⁻¹' {S | arcsOf f ⊆ S} : Set (Sample n)) :=
  measurable_fst ((Set.to_countable _).measurableSet)

/-- Number of injective sequences from `s`. -/
theorem card_injSeq_le (s : Fin n) (k : ℕ) :
    (Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s)).card ≤
      (n - 1) ^ k := by
  classical
  have hcard : (Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin n)).erase s)).card =
      (n - 1) ^ k := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun f i => f i.succ)
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    intro i h
    rw [← hf.2] at h
    exact absurd (hf.1 h) (Fin.succ_ne_zero i)
  · intro f hf f' hf' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hf'
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hf.2, hf'.2]
    · exact congrFun h i

theorem nm1_mul_le (n j : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) - 1) * ((j : ℝ) / numPairs n) ≤ (j : ℝ) / n := by
  unfold numPairs
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; simp
  · have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    have : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h
      linarith
    have hn0 : (0 : ℝ) < n := by linarith
    apply le_of_eq
    field_simp

theorem simple_paths_first_moment' {n : ℕ} (C : ℝ) (hC : 0 < C) (s : Fin n) (j k : ℕ)
    (hj : j ≤ numPairs n) :
    ∫⁻ g, ((Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
        ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ))).card : ℝ≥0∞) ∂(gnm n C j) ≤
      ENNReal.ofReal (((j : ℝ) / n) ^ k) := by
  classical
  set F := Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s)
  have hpt : ∀ g : Sample n,
      ((Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
        ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ))).card : ℝ≥0∞) ≤
      ∑ f ∈ F, (Prod.fst ⁻¹' {S | arcsOf f ⊆ S} : Set (Sample n)).indicator 1 g := by
    intro g
    have : (Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
        ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ))) =
        F.filter (fun f => ∀ i : Fin k, g.graph.Adj (f i.castSucc) (f i.succ)) := by
      rw [Finset.filter_filter]; simp only [and_assoc]
    rw [this, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro f _
    split_ifs with h
    · rw [Set.indicator_of_mem (event_arcs_sub f h)]; simp
    · simp
  calc _ ≤ ∫⁻ g, ∑ f ∈ F, (Prod.fst ⁻¹' {S | arcsOf f ⊆ S} : Set (Sample n)).indicator 1 g
          ∂(gnm n C j) := lintegral_mono hpt
    _ = ∑ f ∈ F, gnm n C j (Prod.fst ⁻¹' {S | arcsOf f ⊆ S}) := by
        rw [lintegral_finsetSum _ (fun f _ => (measurable_one.indicator (measurableSet_arcs f)))]
        apply Finset.sum_congr rfl
        intro f _
        exact lintegral_indicator_one (measurableSet_arcs f)
    _ ≤ ∑ f ∈ F, ENNReal.ofReal (((j : ℝ) / numPairs n) ^ k) := by
        apply Finset.sum_le_sum
        intro f hf
        simp only [F, Finset.mem_filter] at hf
        exact gnm_arcs_le hC hj hf.2.1
    _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (((j : ℝ) / numPairs n) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n - 1) ^ k : ℕ) * ENNReal.ofReal (((j : ℝ) / numPairs n) ^ k) := by
        gcongr; exact card_injSeq_le s k
    _ ≤ ENNReal.ofReal (((j : ℝ) / n) ^ k) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact s.elim0)
        rw [Nat.cast_pow, ← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        have := nm1_mul_le n j hn
        rwa [Nat.cast_sub hn, Nat.cast_one]

end ExactDynamicSSSP.ExpectedUpdate.PK

theorem solution {n : ℕ} (C : ℝ) (hC : 0 < C) (s : Fin n) (j k : ℕ)
    (hj : j ≤ ExactDynamicSSSP.ExpectedUpdate.numPairs n) :
    ∫⁻ g, ((Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
        ∀ i : Fin k, (ExactDynamicSSSP.ExpectedUpdate.Sample.graph g).Adj (f i.castSucc) (f i.succ))).card : ℝ≥0∞)
        ∂(ExactDynamicSSSP.ExpectedUpdate.gnm n C j) ≤
      ENNReal.ofReal (((j : ℝ) / n) ^ k) :=
  ExactDynamicSSSP.ExpectedUpdate.PK.simple_paths_first_moment' C hC s j k hj

