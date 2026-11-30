-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:34:23.317383+00:00
-- url     : https://prove2.me/submissions/e49bc07e-42d1-41ab-9142-359f2fb87556

import Definitions.hex_ed.hex_02.Def_SpatialHalfspace_FullLabels_Construction

open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal InnerProductSpace

namespace L42Aux
open SpatialHalfspace.FullLabels

lemma finset_card_le (p : ℕ) (A : Set (Phys p)) (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (c : Phys p) (t : ℝ) (ht : 0 ≤ t) (s : Finset (Phys p))
    (hs : (s : Set (Phys p)) ⊆ A ∩ Metric.closedBall c t) :
    (s.card : ℝ) ≤ (2 * t + 1) ^ p := by
  set μ : Measure (Phys p) := volume
  have hdisj : Set.PairwiseDisjoint (s : Set (Phys p)) (fun x => Metric.ball x (1 / 2)) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun z hz1 hz2 => ?_
    have h1 := hA x (hs hx).1 y (hs hy).1 hxy
    rw [Metric.mem_ball] at hz1 hz2
    have := dist_triangle_left x y z
    linarith
  have hsub : (⋃ x ∈ s, Metric.ball x (1 / 2)) ⊆ Metric.ball c (t + 1 / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [Metric.mem_ball] at hz ⊢
    have hxc : dist x c ≤ t := (hs hx).2
    have := dist_triangle z x c
    linarith
  have hmeas : μ (⋃ x ∈ s, Metric.ball x (1 / 2)) = ∑ x ∈ s, μ (Metric.ball x (1 / 2)) :=
    measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)
  have hfr : Module.finrank ℝ (Phys p) = p := finrank_euclideanSpace_fin
  have hball : ∀ x : Phys p, μ (Metric.ball x (1 / 2)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ p) * μ (Metric.ball 0 1) := by
    intro x; rw [Measure.addHaar_ball_of_pos μ x (by norm_num : (0 : ℝ) < 1 / 2), hfr]
  have hbig : μ (Metric.ball c (t + 1 / 2)) =
      ENNReal.ofReal ((t + 1 / 2) ^ p) * μ (Metric.ball 0 1) := by
    rw [Measure.addHaar_ball_of_pos μ c (by linarith : (0 : ℝ) < t + 1 / 2), hfr]
  have hle := measure_mono (μ := μ) hsub
  rw [hmeas, hbig] at hle
  simp only [hball, Finset.sum_const, nsmul_eq_mul] at hle
  have hpos : 0 < μ (Metric.ball (0 : Phys p) 1) := Metric.measure_ball_pos μ 0 one_pos
  have hfin : μ (Metric.ball (0 : Phys p) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hle
  have hle2 := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).1 hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hle2
  have hle3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle2
  have h2 : ((2 : ℝ) * t + 1) ^ p = 2 ^ p * (t + 1 / 2) ^ p := by
    rw [← mul_pow]; congr 1; ring
  have h3 : (2 : ℝ) ^ p * (1 / 2) ^ p = 1 := by rw [← mul_pow]; norm_num
  rw [h2]
  have h4 : (0 : ℝ) ≤ 2 ^ p := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hle3 h4]

lemma packing (p : ℕ) (A : Set (Phys p)) (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (c : Phys p) (t : ℝ) (ht : 0 ≤ t) :
    (A ∩ Metric.closedBall c t).Finite ∧
      ((A ∩ Metric.closedBall c t).ncard : ℝ) ≤ (2 * t + 1) ^ p := by
  have hfin : (A ∩ Metric.closedBall c t).Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊(2 * t + 1) ^ p⌋₊ + 1)
    have := finset_card_le p A hA c t ht s hs
    rw [hcard] at this
    push_cast at this
    have := Nat.lt_floor_add_one ((2 * t + 1) ^ p)
    linarith
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact finset_card_le p A hA c t ht _ (by simp)

lemma mem_boundary_iff {p : ℕ} {U : Type} (S : Substrate p U) (e : S.Edge) (t : ℝ) :
    e ∈ S.boundary (S.ball t) ↔
      t ∈ Set.Ico (min (S.rootDist e.1.1) (S.rootDist e.1.2))
        (max (S.rootDist e.1.1) (S.rootDist e.1.2)) := by
  simp only [Substrate.boundary, Substrate.ball, Set.mem_ofPred_eq, Set.mem_Ico, min_le_iff,
    lt_max_iff, not_le]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, Or.inr h2⟩
    · exact ⟨Or.inr h2, Or.inl h1⟩
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact absurd h1 (not_le.2 h2)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact absurd h1 (not_le.2 h2)

lemma radial {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U) {Inp Out : Type}
    [MeasurableSpace Inp] (Pr : Protocol S Inp Out) (ν : Measure (U → Inp)) :
    ∫⁻ t in Set.Ici (0 : ℝ), Pr.cutTraffic ν (S.ball t) =
      ∑ e, Pr.expLen ν e * ENNReal.ofReal |S.rootDist e.1.1 - S.rootDist e.1.2| := by
  classical
  set I : S.Edge → Set ℝ := fun e => Set.Ico (min (S.rootDist e.1.1) (S.rootDist e.1.2))
    (max (S.rootDist e.1.1) (S.rootDist e.1.2)) with hI
  have hfun : (fun t => Pr.cutTraffic ν (S.ball t)) =
      fun t => ∑ e, (I e).indicator (fun _ => Pr.expLen ν e) t := by
    funext t
    unfold Protocol.cutTraffic
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Set.indicator_apply]
    have h := mem_boundary_iff S e t
    by_cases hb : e ∈ S.boundary (S.ball t)
    · rw [if_pos hb, if_pos (h.1 hb)]
    · rw [if_neg hb, if_neg (fun h' => hb (h.2 h'))]
  rw [hfun, lintegral_finsetSum _ (fun e _ => (measurable_const.indicator measurableSet_Ico))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lintegral_indicator_const measurableSet_Ico, Measure.restrict_apply measurableSet_Ico]
  have hsub : I e ∩ Set.Ici 0 = I e := by
    apply Set.inter_eq_left.2
    intro x hx
    have h0 : 0 ≤ min (S.rootDist e.1.1) (S.rootDist e.1.2) :=
      le_min dist_nonneg dist_nonneg
    exact le_trans h0 hx.1
  rw [hsub, hI, Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm]

lemma bm_le {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U) {Inp Out : Type}
    [MeasurableSpace Inp] (Pr : Protocol S Inp Out) (ν : Measure (U → Inp)) :
    ∑ e, Pr.expLen ν e * ENNReal.ofReal |S.rootDist e.1.1 - S.rootDist e.1.2| ≤ Pr.BM ν := by
  unfold Protocol.BM
  refine Finset.sum_le_sum fun e _ => ?_
  rw [mul_comm]
  gcongr
  unfold Substrate.edgeLength Substrate.rootDist
  exact le_trans (abs_dist_sub_le _ _ _) (S.dist_le_ℓ _ _ e.2.2)

end L42Aux

open SpatialHalfspace.FullLabels L42Aux in
theorem solution (p : ℕ) :
    (∀ A : Set (Phys p), (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) →
      ∀ (c : Phys p) (t : ℝ), 0 ≤ t →
        (A ∩ Metric.closedBall c t).Finite ∧
          ((A ∩ Metric.closedBall c t).ncard : ℝ) ≤ (2 * t + 1) ^ p) ∧
    ∀ {U : Type} [Fintype U] (S : Substrate p U) {Inp Out : Type} [MeasurableSpace Inp]
      (Pr : Protocol S Inp Out) (ν : Measure (U → Inp)),
      ∫⁻ t in Set.Ici (0 : ℝ), Pr.cutTraffic ν (S.ball t) =
          ∑ e, Pr.expLen ν e * ENNReal.ofReal |S.rootDist e.1.1 - S.rootDist e.1.2| ∧
        ∑ e, Pr.expLen ν e * ENNReal.ofReal |S.rootDist e.1.1 - S.rootDist e.1.2| ≤ Pr.BM ν :=
  ⟨fun A hA c t ht => packing p A hA c t ht,
   fun S _ _ _ Pr ν => ⟨radial S Pr ν, bm_le S Pr ν⟩⟩
