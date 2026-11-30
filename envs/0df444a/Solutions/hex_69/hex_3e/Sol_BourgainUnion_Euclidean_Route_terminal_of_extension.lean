-- Prove2me | solution 1 for BourgainUnion.Euclidean.Route.terminal_of_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:42:24.108856+00:00
-- url     : https://prove2.me/submissions/29ae4a4d-ab12-413b-9ae4-cd2bc8259870

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Theorems.hex_c7.hex_cf.Thm_HilbertEmbedding_exists_linearIsometry_l2

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section
open BourgainUnion.Euclidean

/-- `ℓ²(ℕ)` is separable: it is the closure of the span of the unit vectors. -/
lemma td_separable_H2 : TopologicalSpace.SeparableSpace H2 := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  let s : Set H2 := Set.range (fun i : ℕ => lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ))
  have hs : TopologicalSpace.IsSeparable s := (Set.countable_range _).isSeparable
  have hspan := (hs.span (R := ℝ)).closure
  refine hspan.mono ?_
  intro f _
  have hsum := lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) f
  apply mem_closure_of_tendsto hsum
  refine Filter.Eventually.of_forall (fun F => ?_)
  refine Submodule.sum_mem _ (fun i _ => ?_)
  have : lp.single 2 i (f i : ℝ) = (f i : ℝ) • lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ) := by
    rw [← lp.single_smul]; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Separability of an `L²` product. -/
lemma td_separable_prod (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F] :
    TopologicalSpace.SeparableSpace (WithLp 2 (E × F)) := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have h := TopologicalSpace.isSeparable_range
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous
  have hr : Set.range (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm = Set.univ :=
    Set.range_eq_univ.2 (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.surjective
  rw [hr] at h
  exact h

/-- Pairing a map into `ℓ²` with a map into a separable Hilbert space, adding squared distances. -/
lemma td_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] {X : Type*} (A : X → H2) (B : X → E) :
    ∃ G : X → H2, ∀ x y, dist (G x) (G y) ^ 2 = dist (A x) (A y) ^ 2 + dist (B x) (B y) ^ 2 := by
  have := td_separable_H2
  have := td_separable_prod H2 E
  obtain ⟨T⟩ := HilbertEmbedding.exists_linearIsometry_l2 (WithLp 2 (H2 × E))
  refine ⟨fun x => T (WithLp.toLp 2 (A x, B x)), fun x y => ?_⟩
  rw [T.isometry.dist_eq, WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
  rfl

theorem solution {X : Type*} [PseudoMetricSpace X]
    (V : Set X) (hV : V.Nonempty) (D : ℝ) (hD : 1 ≤ D) (φ F : X → H2)
    (hnoncontract : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ dist (φ x) (φ y))
    (hextend : Set.EqOn F φ V) (hF : LipOn D F Set.univ) :
    ∃ g : X → H2, Terminal V (3 * Real.sqrt 2 * D) g := by
  have hD0 : 0 < D := by linarith
  obtain ⟨G, hG⟩ := td_pair (fun x => (1 / D) • F x) (fun x => Metric.infDist x V)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨fun x => (1 / Real.sqrt 2) • G x, hV, ?_, ?_, ?_⟩
  · have : (1:ℝ) ≤ Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  · intro x _ y _
    have hdist : dist ((1 / Real.sqrt 2) • G x) ((1 / Real.sqrt 2) • G y) =
        (1 / Real.sqrt 2) * dist (G x) (G y) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hdist]
    have h1 : dist ((1 / D) • F x) ((1 / D) • F y) ≤ dist x y := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have := hF x (Set.mem_univ _) y (Set.mem_univ _)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hD0]; linarith
    have h2 : dist (Metric.infDist x V) (Metric.infDist y V) ≤ dist x y := by
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor
      · linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := V)]
      · linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := V), dist_comm x y]
    have hGsq : dist (G x) (G y) ^ 2 ≤ 2 * dist x y ^ 2 := by
      rw [hG]
      have a1 : 0 ≤ dist ((1 / D) • F x) ((1 / D) • F y) := dist_nonneg
      have a2 : 0 ≤ dist (Metric.infDist x V) (Metric.infDist y V) := dist_nonneg
      nlinarith
    have hGle : dist (G x) (G y) ≤ Real.sqrt 2 * dist x y := by
      have := Real.sqrt_le_sqrt hGsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by norm_num), Real.sqrt_sq dist_nonneg] at this
    rw [one_mul, div_mul_eq_mul_div, one_mul, div_le_iff₀ hs2]
    linarith
  · intro u hu x
    set Δ := dist (G u) (G x) with hΔ
    have hgd : dist ((1 / Real.sqrt 2) • G u) ((1 / Real.sqrt 2) • G x) = Δ / Real.sqrt 2 := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
    rw [hgd]
    have hΔ0 : 0 ≤ Δ := dist_nonneg
    -- the two components are bounded by Δ
    have hc1 : dist (F u) (F x) ≤ D * Δ := by
      have h := hG u x
      have hle : dist ((1 / D) • F u) ((1 / D) • F x) ≤ Δ := by
        have : dist ((1 / D) • F u) ((1 / D) • F x) ^ 2 ≤ Δ ^ 2 := by
          rw [h]; nlinarith [sq_nonneg (dist (Metric.infDist u V) (Metric.infDist x V))]
        nlinarith [dist_nonneg (x := (1 / D) • F u) (y := (1 / D) • F x)]
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hD0] at hle
      linarith
    have hc2 : Metric.infDist x V ≤ Δ := by
      have h := hG u x
      have hu0 : Metric.infDist u V = 0 := Metric.infDist_zero_of_mem hu
      have : dist (Metric.infDist u V) (Metric.infDist x V) ^ 2 ≤ Δ ^ 2 := by
        rw [h]; nlinarith [sq_nonneg (dist ((1 / D) • F u) ((1 / D) • F x))]
      have h3 := abs_le_of_sq_le_sq' this hΔ0
      rw [hu0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg Metric.infDist_nonneg] at h3
      linarith [h3.2]
    have key : dist u x ≤ 3 * D * Δ := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have hε' : 0 < ε / (D + 1) := by positivity
      obtain ⟨v, hv, hxv⟩ := (Metric.infDist_lt_iff hV).1
        (show Metric.infDist x V < Metric.infDist x V + ε / (D + 1) by linarith)
      have h1 : dist u v ≤ dist (F u) (F v) := by
        rw [hextend hu, hextend hv]; exact hnoncontract u hu v hv
      have h2 : dist (F x) (F v) ≤ D * dist x v := hF x (Set.mem_univ _) v (Set.mem_univ _)
      have h3 : dist (F u) (F v) ≤ dist (F u) (F x) + dist (F x) (F v) := dist_triangle _ _ _
      have h4 : dist u x ≤ dist u v + dist v x := dist_triangle _ _ _
      rw [dist_comm v x] at h4
      have h5 : D * dist x v ≤ D * (Metric.infDist x V + ε / (D + 1)) :=
        mul_le_mul_of_nonneg_left hxv.le hD0.le
      have h6 : (D + 1) * (ε / (D + 1)) = ε := by field_simp
      nlinarith
    rw [div_le_div_iff₀ (by positivity) hs2]
    calc dist u x * Real.sqrt 2 ≤ 3 * D * Δ * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right key hs2.le
      _ = Δ * (3 * Real.sqrt 2 * D) := by ring
