-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:42:33.587807+00:00
-- url     : https://prove2.me/submissions/c5e2663a-9359-4f95-bb47-16ce4eb3290b

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn
import Definitions.hex_aa.hex_36.Def_STOC2027BoolCSP_Approximation_Gaussian
import Definitions.hex_9f.hex_cc.Def_STOC2027BoolCSP_Approximation_WSC_Product

open MeasureTheory ProbabilityTheory Filter Topology

namespace Thm41Aux

lemma lc_ineq {f : ℝ → ℝ} (hf : ConvexOptimization.LogConcaveOn Set.univ f) (x y t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f x ^ t * f y ^ (1 - t) ≤ f (t * x + (1 - t) * y) := by
  have := hf.2 x trivial y trivial t (1 - t) ht0 (by linarith) (by ring)
  simpa [smul_eq_mul] using this

lemma isLogConcave {f : ℝ → ℝ} (hf : ConvexOptimization.LogConcaveOn Set.univ f)
    (hnn : ∀ x, 0 ≤ f x) :
    WeakSimplex.IsLogConcave (fun x ↦ ENNReal.ofReal (f x)) := by
  intro t ht0 ht1 x y
  rw [ENNReal.ofReal_rpow_of_nonneg (hnn x) ht0.le,
    ENNReal.ofReal_rpow_of_nonneg (hnn y) (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hnn x) _)]
  exact ENNReal.ofReal_le_ofReal (by simpa [smul_eq_mul] using lc_ineq hf x y t ht0.le ht1.le)

/-- Between two points, `z = t x + (1-t) y` with `t ∈ [0,1]`. -/
lemma exists_weight {x y z : ℝ} (hxz : x ≤ z) (hzy : z ≤ y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * x + (1 - t) * y = z := by
  rcases eq_or_lt_of_le (hxz.trans hzy) with hxy | hxy
  · refine ⟨1, zero_le_one, le_rfl, ?_⟩
    have : z = x := le_antisymm (hxy ▸ hzy) hxz
    simp [this]
  · refine ⟨(y - z) / (y - x), div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith), ?_⟩
    have hne : y - x ≠ 0 := by linarith
    field_simp
    ring

lemma ordConnected_superlevel {f : ℝ → ℝ} (hf : ConvexOptimization.LogConcaveOn Set.univ f)
    (hnn : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 < c) : Set.OrdConnected {x | c ≤ f x} := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  obtain ⟨t, ht0, ht1, hz'⟩ := exists_weight hz.1 hz.2
  have key := lc_ineq hf x y t ht0 ht1
  rw [hz'] at key
  show c ≤ f z
  calc c = c ^ t * c ^ (1 - t) := by rw [← Real.rpow_add hc]; simp
    _ ≤ f x ^ t * f y ^ (1 - t) :=
        mul_le_mul (Real.rpow_le_rpow hc.le hx ht0) (Real.rpow_le_rpow hc.le hy (by linarith))
          (by positivity) (Real.rpow_nonneg (hnn x) _)
    _ ≤ f z := key

lemma ordConnected_support {f : ℝ → ℝ} (hf : ConvexOptimization.LogConcaveOn Set.univ f) :
    Set.OrdConnected {x | 0 < f x} := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  obtain ⟨t, ht0, ht1, hz'⟩ := exists_weight hz.1 hz.2
  have key := lc_ineq hf x y t ht0 ht1
  rw [hz'] at key
  exact (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)).trans_le key

lemma measurable_of_lc {f : ℝ → ℝ} (hf : ConvexOptimization.LogConcaveOn Set.univ f)
    (hnn : ∀ x, 0 ≤ f x) : Measurable f := by
  refine measurable_of_Ici fun c => ?_
  by_cases hc : 0 < c
  · exact (ordConnected_superlevel hf hnn hc).measurableSet
  · have : f ⁻¹' Set.Ici c = Set.univ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
      linarith [hnn x]
    rw [this]; exact MeasurableSet.univ

lemma continuousAt_of_not_frontier {f : ℝ → ℝ} (hf : ConvexOptimization.LogConcaveOn Set.univ f)
    (hnn : ∀ x, 0 ≤ f x) {x : ℝ} (hx : x ∉ frontier {y | 0 < f y}) : ContinuousAt f x := by
  set S := {y | 0 < f y} with hS
  by_cases hxi : x ∈ interior S
  · have hconc : ConcaveOn ℝ S (fun y => Real.log (f y)) := by
      refine ⟨(ordConnected_support hf).convex, fun a ha b hb s t hs ht hst => ?_⟩
      have key := hf.2 a trivial b trivial s t hs ht hst
      have ha' : 0 < f a := ha
      have hb' : 0 < f b := hb
      have hpos1 : 0 < f a ^ s * f b ^ t :=
        mul_pos (Real.rpow_pos_of_pos ha' _) (Real.rpow_pos_of_pos hb' _)
      calc s • Real.log (f a) + t • Real.log (f b) = Real.log (f a ^ s * f b ^ t) := by
            rw [Real.log_mul (Real.rpow_pos_of_pos ha' _).ne' (Real.rpow_pos_of_pos hb' _).ne',
              Real.log_rpow ha', Real.log_rpow hb']
            simp [smul_eq_mul]
        _ ≤ Real.log (f (s • a + t • b)) := Real.log_le_log hpos1 key
    have hlogc : ContinuousAt (fun y => Real.log (f y)) x :=
      hconc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hxi)
    have heq : (fun y => Real.exp (Real.log (f y))) =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_interior.mem_nhds hxi] with y hy
      have hyS : y ∈ S := interior_subset hy
      exact Real.exp_log hyS
    exact (Real.continuous_exp.continuousAt.comp hlogc).congr heq
  · have hxc : x ∉ closure S := fun h => hx ⟨h, hxi⟩
    have heq : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] f := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      have hyS : y ∉ S := fun h => hy (subset_closure h)
      have : ¬ 0 < f y := hyS
      linarith [hnn y]
    exact continuousAt_const.congr heq

lemma gaussian_frontier_null {f : ℝ → ℝ} (hf : ConvexOptimization.LogConcaveOn Set.univ f) :
    ∀ᵐ y ∂(gaussianReal 0 1), y ∉ frontier {y | 0 < f y} := by
  have h0 : volume (frontier {y | 0 < f y}) = 0 :=
    (ordConnected_support hf).convex.addHaar_frontier volume
  have h1 : gaussianReal 0 1 (frontier {y | 0 < f y}) = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero h0
  exact (measure_eq_zero_iff_ae_notMem).1 h1

end Thm41Aux

open Thm41Aux STOC2027BoolCSP.Approximation

theorem solution (m : ℕ) (R : Matrix (Fin m) (Fin m) ℝ) (hR : IsCorrelation R)
    (f : Fin m → ℝ → ℝ) (hf_nonneg : ∀ i x, 0 ≤ f i x) (hf_bdd : ∀ i, BddAbove (Set.range (f i)))
    (hf_logconc : ∀ i, ConvexOptimization.LogConcaveOn Set.univ (f i))
    (hf_pos : ∀ i, 0 < ∫ z, f i z ∂(gaussianReal 0 1))
    (hf_center : ∀ i, ∫ z, z * f i z ∂(gaussianReal 0 1) = 0) :
    ∏ i, ∫ z, f i z ∂(gaussianReal 0 1) ≤
      ∫ x, ∏ i, f i (x i) ∂(multivariateGaussian 0 R) := by
  classical
  have hmeas : ∀ i, Measurable (f i) := fun i => measurable_of_lc (hf_logconc i) (hf_nonneg i)
  choose C hC using hf_bdd
  have hCi : ∀ i x, f i x ≤ C i := fun i x => hC i ⟨x, rfl⟩
  have hbdd : ∀ i, Bornology.IsBounded (Set.range (f i)) := fun i => by
    refine (Metric.isBounded_Icc 0 (C i)).subset ?_
    rintro _ ⟨x, rfl⟩; exact ⟨hf_nonneg i x, hCi i x⟩
  have hlc := fun i => isLogConcave (hf_logconc i) (hf_nonneg i)
  let F : WeakSimplex.Coord m → ℝ := fun x => ∏ i, f i (x i)
  have hFmeas : Measurable F :=
    Finset.measurable_prod _ fun i _ => (hmeas i).comp (by fun_prop)
  let P := (multivariateGaussian (0 : WeakSimplex.Coord m) R).prod
    (stdGaussian (WeakSimplex.Coord m))
  let g : ℕ → WeakSimplex.Coord m × WeakSimplex.Coord m → WeakSimplex.Coord m :=
    fun n => WeakSimplex.gaussianRegularizationMap (WeakSimplex.regularizationEpsilon n)
  have hgmeas : ∀ n, Measurable (g n) := fun n => by
    unfold g WeakSimplex.gaussianRegularizationMap; fun_prop
  have hRw : WeakSimplex.IsCorrelation R := ⟨hR.1, hR.2⟩
  have hineq : ∀ n, ∏ i, ∫ z, f i z ∂gaussianReal 0 1 ≤ ∫ p, F (g n p) ∂P := by
    intro n
    have hε0 := WeakSimplex.regularizationEpsilon_pos n
    have hε1 := (WeakSimplex.regularizationEpsilon_lt_one n).le
    have hpd := WeakSimplex.regularizedCovariance_posDef R hR.1 hε0 hε1
    have hcorr := WeakSimplex.regularizedCovariance_isCorrelation R hRw hε0 hε1
    have h := WeakSimplex.centered_product_of_posDef _ hpd hcorr.2 f hmeas hf_nonneg hbdd hlc
      hf_pos hf_center
    have hmap := WeakSimplex.map_gaussianRegularization_eq_multivariateGaussian R hR.1 _
      hε0.le hε1
    rw [← integral_map (hgmeas n).aemeasurable hFmeas.aestronglyMeasurable]
    simp only [g]
    rw [hmap]
    exact h
  have hbound : ∀ x, ‖F x‖ ≤ ∏ i, C i := fun x => by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hf_nonneg i _)]
    exact Finset.prod_le_prod (fun i _ => hf_nonneg i _) (fun i _ => hCi i _)
  have hnull : ∀ᵐ p ∂P, ∀ i, p.1 i ∉ frontier {y | 0 < f i y} := by
    rw [ae_all_iff]
    intro i
    have hmp1 : MeasurePreserving (Prod.fst) P (multivariateGaussian 0 R) :=
      measurePreserving_fst
    have hmp2 : MeasurePreserving (fun x : WeakSimplex.Coord m => x i)
        (multivariateGaussian 0 R) (gaussianReal 0 1) := by
      have := measurePreserving_eval_multivariateGaussian (μ := (0 : WeakSimplex.Coord m))
        hR.1 (i := i)
      simpa [hR.2 i] using this
    exact (hmp2.comp hmp1).quasiMeasurePreserving.ae (gaussian_frontier_null (hf_logconc i))
  have hlim : Tendsto (fun n => ∫ p, F (g n p) ∂P) atTop (𝓝 (∫ p, F p.1 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ∏ i, C i)
      (fun n => (hFmeas.comp (hgmeas n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun p => hbound _) ?_
    filter_upwards [hnull] with p hp
    have hcont : ContinuousAt F p.1 := by
      have : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          ContinuousAt (fun x : WeakSimplex.Coord m => f i (x i)) p.1 := fun i _ =>
        ContinuousAt.comp (f := fun x : WeakSimplex.Coord m => x i) (x := p.1)
          (continuousAt_of_not_frontier (hf_logconc i) (hf_nonneg i) (hp i))
          ((PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).continuousAt)
      exact tendsto_finsetProd _ this
    exact hcont.tendsto.comp (WeakSimplex.tendsto_gaussianRegularizationMap p)
  have hfst : ∫ p, F p.1 ∂P = ∫ x, F x ∂multivariateGaussian 0 R := by
    rw [← (measurePreserving_fst (μ := multivariateGaussian (0 : WeakSimplex.Coord m) R)
      (ν := stdGaussian (WeakSimplex.Coord m))).map_eq,
      integral_map measurable_fst.aemeasurable hFmeas.aestronglyMeasurable]
  rw [hfst] at hlim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hineq)

