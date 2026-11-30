-- Prove2me | solution 1 for PrescAnalytics.ERM.Supplement.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:46.086664+00:00
-- url     : https://prove2.me/submissions/cf61ed93-b369-4df6-b980-f14fa92bbd11

import Mathlib
import Definitions.hex_c6.hex_55.Def_PrescAnalytics_ERM_Supplement_Prescription
import Definitions.hex_b2.hex_f7.Def_PrescAnalytics_ERM_Supplement_Mixing

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

open PrescAnalytics
open PrescAnalytics.ERM
open PrescAnalytics.ERM.Supplement

/-- Theorem 7, arXiv:1402.5481v4; both alternatives of Assumption 5 retained. -/
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dx dy dz : ℕ} (hdx : 0 < dx)
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (hS_meas : ∀ i, Measurable (S i)) (hS_law : ∀ i, P.map (S i) = μ)
    (c : EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin dy) → ℝ)
    (Z : Set (EuclideanSpace ℝ (Fin dz)))
    (Xs : Set (EuclideanSpace ℝ (Fin dx))) (Ys : Set (EuclideanSpace ℝ (Fin dy)))
    (hXs : ∀ᵐ p ∂μ, p.1 ∈ Xs) (hYs : ∀ᵐ p ∂μ, p.2 ∈ Ys)
    (h3 : PrescAnalytics.KNN.Assumption3 μ c Z)
    (h4 : PrescAnalytics.KNN.Assumption4 c Z Ys)
    (h5 : PrescAnalytics.KNN.Assumption5 μ c Z Xs Ys)
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hindep : iIndepFun S P)
    (hbandwidth : δ < 1 / (2 * (dx : ℝ))) :
    OptimalAndConsistent P μ c Z (prescription (.recursive) C δ c Z S) := by
      set_option maxHeartbeats 0 in
        classical
        have hscore : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) x i,
            0 ≤ recursiveScore C δ xs x i := by
          intro xs x i
          unfold recursiveScore kernel
          split <;> norm_num
        have hweight : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) x N i,
            0 ≤ recursiveWeight C δ xs x N i := by
          intro xs x N i
          unfold recursiveWeight
          split
          · exact div_nonneg (hscore xs x i) (Finset.sum_nonneg fun j _ => hscore xs x j)
          · exact le_refl 0
        have hsum : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) x N,
            (∑ j ∈ Finset.range N, recursiveScore C δ xs x j) ≠ 0 →
            ∑ i ∈ Finset.range N, recursiveWeight C δ xs x N i = 1 := by
          intro xs x N hN
          calc
            _ = ∑ i ∈ Finset.range N, recursiveScore C δ xs x i /
                (∑ j ∈ Finset.range N, recursiveScore C δ xs x j) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [recursiveWeight, if_pos (Finset.mem_range.mp hi)]
            _ = 1 := by rw [← Finset.sum_div, div_self hN]
        let wt := fun ω x => recursiveWeight C δ (fun i => (S i ω).1) x
        let obj := fun ω x N z => KNN.weightedCost c (wt ω x) (fun i => (S i ω).2) N z
        have hys : ∀ᵐ ω ∂P, ∀ i, (S i ω).2 ∈ Ys := by
          apply ae_all_iff.mpr
          intro i
          have hi : ∀ᵐ p ∂P.map (S i), p.2 ∈ Ys := by
            rw [hS_law i]
            exact hYs
          exact ae_of_ae_map (hS_meas i).aemeasurable hi
        have hccont : ∀ y ∈ Ys, ContinuousOn (fun z => c z y) Z := by
          intro y hy
          apply Metric.continuousOn_iff.mpr
          intro z hz ε hε
          obtain ⟨r, hr, hbound⟩ := h4 z hz (ε / 2) (by positivity)
          refine ⟨r, hr, ?_⟩
          intro z' hz' hdist
          have hnorm : ‖z - z'‖ ≤ r := by
            rw [← dist_eq_norm]
            exact (dist_comm z z' ▸ hdist).le
          have hb := hbound z' hz' hnorm y hy
          rw [Real.dist_eq, abs_sub_comm]
          exact hb.trans_lt (by linarith)
        have hXcond : ∀ᵐ x ∂(μ.map Prod.fst), x ∈ Xs := by
          have h : ∀ᵐ p ∂(μ.fst ⊗ₘ μ.condKernel), p.1 ∈ Xs := by
            rw [μ.disintegrate μ.condKernel]
            exact hXs
          have h' := Measure.ae_ae_of_ae_compProd h
          filter_upwards [h'] with x hx
          obtain ⟨y, hy⟩ := hx.exists
          exact hy
        have hYcond : ∀ᵐ x ∂(μ.map Prod.fst), ∀ᵐ y ∂μ.condKernel x, y ∈ Ys := by
          have h : ∀ᵐ p ∂(μ.fst ⊗ₘ μ.condKernel), p.2 ∈ Ys := by
            rw [μ.disintegrate μ.condKernel]
            exact hYs
          have h' := Measure.ae_ae_of_ae_compProd h
          exact h'
        haveI : Nonempty Z := h5.2.1.to_subtype
        let d : ℕ → Z := TopologicalSpace.denseSeq Z
        have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq Z
        have hdint : ∀ᵐ x ∂(μ.map Prod.fst), ∀ n, Integrable (c (d n).val) (μ.condKernel x) := by
          apply ae_all_iff.mpr
          intro n
          exact (h3.1 (d n).val (d n).property).condKernel_ae
        have hintall : ∀ᵐ x ∂(μ.map Prod.fst), ∀ z ∈ Z, Integrable (c z) (μ.condKernel x) := by
          filter_upwards [hdint, hYcond] with x hx hY
          intro z hz
          obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp (hd ⟨z, hz⟩)
          have hui : ∀ n, Integrable (c (u n).val) (μ.condKernel x) := by
            intro n
            obtain ⟨k, hk⟩ := hu n
            rw [← hk]
            exact hx k
          have hmeas : AEStronglyMeasurable (c z) (μ.condKernel x) := by
            apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hui n).aestronglyMeasurable)
            filter_upwards [hY] with y hy
            have hcy : Continuous (fun a : Z => c a.val y) :=
              (continuousOn_iff_continuous_domRestrict.mp (hccont y hy))
            exact hcy.continuousAt.tendsto.comp hut
          obtain ⟨r, hr, hbound⟩ := h4 z hz 1 zero_lt_one
          have hut' : Tendsto (fun n => (u n).val) atTop (𝓝 z) :=
            continuous_subtype_val.continuousAt.tendsto.comp hut
          have he : ∀ᶠ n in atTop, dist (u n).val z < r :=
            (Metric.tendsto_nhds.mp hut') r hr
          obtain ⟨n, hn⟩ := he.exists
          apply ((hui n).norm.add (integrable_const 1)).mono' hmeas
          filter_upwards [hY] with y hy
          have hb := hbound (u n).val (u n).property
            (by simpa only [← dist_eq_norm, dist_comm] using hn.le) y hy
          change |c z y| ≤ ‖c (u n).val y‖ + 1
          rw [Real.norm_eq_abs]
          have h1 := (abs_le.mp hb).1
          have h2 := (abs_le.mp hb).2
          have h3 := le_abs_self (c (u n).val y)
          have h4 := neg_le_abs (c (u n).val y)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hcondcont : ∀ᵐ x ∂(μ.map Prod.fst),
            ContinuousOn (fun z => KNN.condCost μ c z x) Z := by
          filter_upwards [hintall, hYcond] with x hI hY
          apply Metric.continuousOn_iff.mpr
          intro z hz ε hε
          obtain ⟨r, hr, hbound⟩ := h4 z hz (ε / 2) (by positivity)
          refine ⟨r, hr, ?_⟩
          intro z' hz' hdist
          have hnorm : ‖z - z'‖ ≤ r := by
            simpa only [← dist_eq_norm, dist_comm] using hdist.le
          have hb : ∀ᵐ y ∂μ.condKernel x, ‖c z' y - c z y‖ ≤ ε / 2 := by
            filter_upwards [hY] with y hy
            simpa only [Real.norm_eq_abs, abs_sub_comm] using hbound z' hz' hnorm y hy
          have hB := norm_integral_le_of_norm_le_const hb
          have hB' : ‖∫ y, c z' y - c z y ∂μ.condKernel x‖ ≤ ε / 2 := by
            simpa using hB
          rw [dist_eq_norm]
          unfold KNN.condCost
          rw [← integral_sub (hI z' hz') (hI z hz)]
          exact hB'.trans_lt (by linarith)
        have hcostcont : ∀ ω, (∀ i, (S i ω).2 ∈ Ys) → ∀ x N,
            ContinuousOn (fun z => KNN.weightedCost c
              (wt ω x)
              (fun i => (S i ω).2) N z) Z := by
          intro ω hω x N
          unfold KNN.weightedCost KNN.weightedMean
          apply continuousOn_finsetSum
          intro i hi
          exact continuousOn_const.mul (hccont _ (hω i))
        have hcostbound : ∀ ω, (∀ i, (S i ω).2 ∈ Ys) → ∀ x N,
            (∑ i ∈ Finset.range N, wt ω x N i) = 1 →
            ∀ z z' ε, (∀ y ∈ Ys, |c z y - c z' y| ≤ ε) →
              |obj ω x N z -
                obj ω x N z'| ≤ ε := by
          intro ω hω x N hsumN z z' ε hb
          let w := wt ω x
          change |(∑ i ∈ Finset.range N, w N i * c z (S i ω).2) -
            (∑ i ∈ Finset.range N, w N i * c z' (S i ω).2)| ≤ ε
          calc
            _ = |∑ i ∈ Finset.range N, w N i * (c z (S i ω).2 - c z' (S i ω).2)| := by
              simp only [mul_sub, Finset.sum_sub_distrib]
            _ ≤ ∑ i ∈ Finset.range N, |w N i * (c z (S i ω).2 - c z' (S i ω).2)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.range N, w N i * ε := by
              apply Finset.sum_le_sum
              intro i hi
              rw [abs_mul, abs_of_nonneg (hweight _ _ _ _)]
              exact mul_le_mul_of_nonneg_left (hb _ (hω i)) (hweight _ _ _ _)
            _ = ε := by rw [← Finset.sum_mul, hsumN, one_mul]
        have huniform : ∀ ω, (∀ i, (S i ω).2 ∈ Ys) → ∀ x,
            ContinuousOn (fun z => KNN.condCost μ c z x) Z →
            (∀ᶠ N in atTop, ∑ i ∈ Finset.range N,
              wt ω x N i = 1) →
            (∀ z ∈ Z, Tendsto
              (fun N => obj ω x N z)
              atTop (𝓝 (KNN.condCost μ c z x))) →
            ∀ K : Set (EuclideanSpace ℝ (Fin dz)), IsCompact K → K ⊆ Z →
              TendstoUniformlyOn
                (fun N z => obj ω x N z)
                (fun z => KNN.condCost μ c z x) atTop K := by
          intro ω hω x hf hw hp K hK hKZ
          let f := fun z => KNN.condCost μ c z x
          let fN := fun N z => obj ω x N z
          apply Metric.tendstoUniformlyOn_iff.mpr
          intro ε hε
          have hε3 : 0 < ε / 3 := by positivity
          have hr : ∀ a : K, ∃ r > 0, ∀ z ∈ Z, ‖a.val - z‖ ≤ r →
              ∀ y ∈ Ys, |c a.val y - c z y| ≤ ε / 3 := by
            intro a
            exact h4 a.val (hKZ a.property) _ hε3
          choose r hr hbr using hr
          have hs : ∀ a : K, ∃ s > 0, ∀ z ∈ Z, dist z a.val < s → dist (f z) (f a.val) < ε / 3 := by
            intro a
            exact Metric.continuousOn_iff.mp hf a.val (hKZ a.property) _ hε3
          choose s hs hbs using hs
          obtain ⟨t, ht⟩ := hK.elim_finite_subcover
            (fun a : K => Metric.ball a.val (min (r a) (s a))) (fun _ => Metric.isOpen_ball)
            (by
              intro z hz
              exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, by simp [hr, hs]⟩)
          have hcenters : ∀ᶠ N in atTop, ∀ a ∈ t, dist (fN N a.val) (f a.val) < ε / 3 := by
            apply (Filter.eventually_all_finset t).mpr
            intro a ha
            exact (Metric.tendsto_nhds.mp (hp a.val (hKZ a.property))) _ hε3
          filter_upwards [hw, hcenters] with N hN hcenter
          intro z hz
          obtain ⟨a, hza⟩ := Set.mem_iUnion.mp (ht hz)
          obtain ⟨ha, hza⟩ := Set.mem_iUnion.mp hza
          have hdist : dist z a.val < min (r a) (s a) := hza
          have hnorm : ‖a.val - z‖ ≤ r a := by
            rw [← dist_eq_norm, dist_comm]
            exact (lt_of_lt_of_le hdist (min_le_left _ _)).le
          have hb : dist (fN N a.val) (fN N z) ≤ ε / 3 := by
            rw [Real.dist_eq]
            exact hcostbound ω hω x N hN a.val z _ (hbr a z (hKZ hz) hnorm)
          have hfnear := hbs a z (hKZ hz) (lt_of_lt_of_le hdist (min_le_right _ _))
          have hfixed := hcenter a ha
          have ht1 := dist_triangle (f z) (f a.val) (fN N z)
          have ht2 := dist_triangle (f a.val) (fN N a.val) (fN N z)
          rw [dist_comm (f a.val) (fN N a.val)] at ht2
          change dist (f z) (fN N z) < ε
          linarith
        have hpointall : ∀ ω, (∀ i, (S i ω).2 ∈ Ys) → ∀ x,
            ContinuousOn (fun z => KNN.condCost μ c z x) Z →
            (∀ᶠ N in atTop, ∑ i ∈ Finset.range N,
              wt ω x N i = 1) →
            (∀ n, Tendsto
              (fun N => KNN.weightedCost c
                (wt ω x) (fun i => (S i ω).2) N (d n).val)
              atTop (𝓝 (KNN.condCost μ c (d n).val x))) →
            ∀ z ∈ Z, Tendsto
              (fun N => obj ω x N z)
              atTop (𝓝 (KNN.condCost μ c z x)) := by
          intro ω hω x hf hw hp z hz
          let f := fun z => KNN.condCost μ c z x
          let fN := fun N z => obj ω x N z
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          have hε3 : 0 < ε / 3 := by positivity
          obtain ⟨r, hr, hbr⟩ := h4 z hz _ hε3
          obtain ⟨s, hs, hbs⟩ := Metric.continuousOn_iff.mp hf z hz _ hε3
          obtain ⟨n, hn⟩ := hd.exists_dist_lt ⟨z, hz⟩ (lt_min hr hs)
          have hn' : dist z (d n).val < min r s := hn
          have hfnear : dist (f (d n).val) (f z) < ε / 3 :=
            hbs (d n).val (d n).property (by rw [dist_comm]; exact lt_of_lt_of_le hn' (min_le_right _ _))
          have hnconv := (Metric.tendsto_nhds.mp (hp n)) _ hε3
          filter_upwards [hw, hnconv] with N hN hcenter
          have hb : dist (fN N z) (fN N (d n).val) ≤ ε / 3 := by
            rw [Real.dist_eq]
            exact hcostbound ω hω x N hN z (d n).val _
              (hbr (d n).val (d n).property (by
                rw [← dist_eq_norm]
                exact (lt_of_lt_of_le hn' (min_le_left _ _)).le))
          have ht1 := dist_triangle (fN N z) (fN N (d n).val) (f z)
          have ht2 := dist_triangle (fN N (d n).val) (f (d n).val) (f z)
          change dist (fN N z) (f z) < ε
          change dist (fN N (d n).val) (f (d n).val) < ε / 3 at hcenter
          linarith
        let D : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin dy)) := fun n m =>
          {y | ∀ k, (n : ℝ) ≤ ‖(d k).val‖ → (m : ℝ) ≤ c (d k).val y}
        have hDint : ∀ n m, Integrable (fun p => (D n m).indicator (fun _ => (1 : ℝ)) p.2) μ := by
          intro n m
          have hnull : NullMeasurableSet {p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) |
              p.2 ∈ D n m} μ := by
            have heq : {p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) | p.2 ∈ D n m} =
                ⋂ k, {p | (n : ℝ) ≤ ‖(d k).val‖ → (m : ℝ) ≤ c (d k).val p.2} := by
              ext p
              simp only [D, Set.mem_setOf_eq, Set.mem_iInter]
            rw [heq]
            apply NullMeasurableSet.iInter
            intro k
            by_cases hk : (n : ℝ) ≤ ‖(d k).val‖
            · simpa only [hk, true_implies] using
                nullMeasurableSet_le aemeasurable_const
                  (h3.1 (d k).val (d k).property).aemeasurable
            · simp only [hk, false_implies, Set.ofPred_true]
              exact MeasurableSet.univ.nullMeasurableSet
          change Integrable ({p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) |
            p.2 ∈ D n m}.indicator (fun _ => (1 : ℝ))) μ
          exact (integrable_const (1 : ℝ)).indicator₀ hnull
        have hDnullcond : ∀ᵐ x ∂(μ.map Prod.fst), ∀ n m, NullMeasurableSet (D n m) (μ.condKernel x) := by
          filter_upwards [hdint] with x hx
          intro n m
          have heq : D n m = ⋂ k, {y | (n : ℝ) ≤ ‖(d k).val‖ → (m : ℝ) ≤ c (d k).val y} := by
            ext y
            simp only [D, Set.mem_setOf_eq, Set.mem_iInter]
          rw [heq]
          apply NullMeasurableSet.iInter
          intro k
          by_cases hk : (n : ℝ) ≤ ‖(d k).val‖
          · simpa only [hk, true_implies] using
              nullMeasurableSet_le aemeasurable_const (hx k).aemeasurable
          · simp only [hk, false_implies, Set.ofPred_true]
            exact MeasurableSet.univ.nullMeasurableSet
        have hDbound : ∀ n m y, y ∈ Ys → y ∈ D n m → ∀ z ∈ Z,
            (n : ℝ) + 1 ≤ ‖z‖ → (m : ℝ) ≤ c z y := by
          intro n m y hy hDy z hz hnorm
          obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp (hd ⟨z, hz⟩)
          have huc : Tendsto (fun i => c (u i).val y) atTop (𝓝 (c z y)) := by
            have hc : Continuous (fun a : Z => c a.val y) :=
              continuousOn_iff_continuous_domRestrict.mp (hccont y hy)
            exact hc.continuousAt.tendsto.comp hut
          have huval : Tendsto (fun i => (u i).val) atTop (𝓝 z) :=
            continuous_subtype_val.continuousAt.tendsto.comp hut
          have hunorm : Tendsto (fun i => ‖(u i).val‖) atTop (𝓝 ‖z‖) := huval.norm
          have he : ∀ᶠ i in atTop, (n : ℝ) < ‖(u i).val‖ :=
            hunorm.eventually (lt_mem_nhds (by linarith))
          apply ge_of_tendsto huc
          filter_upwards [he] with i hi
          obtain ⟨k, hk⟩ := hu i
          rw [← hk] at hi ⊢
          exact hDy k hi.le
        have hcompact_minimizers : ∀ ω, (∀ i, (S i ω).2 ∈ Ys) →
            Bornology.IsBounded Z → ∀ N x,
              (prescription (.recursive) C δ c Z S N ω x).Nonempty := by
          intro ω hω hbounded N x
          have hcompact : IsCompact Z := Metric.isCompact_iff_isClosed_bounded.mpr ⟨h5.1, hbounded⟩
          obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn h5.2.1 (hcostcont ω hω x N)
          exact ⟨z, hz, fun z' hz' => hmin hz'⟩
        have hstable : ∀ (K : Set (EuclideanSpace ℝ (Fin dz)))
            (f : EuclideanSpace ℝ (Fin dz) → ℝ)
            (fN : ℕ → EuclideanSpace ℝ (Fin dz) → ℝ),
            IsCompact K → K.Nonempty → ContinuousOn f K →
            TendstoUniformlyOn fN f atTop K →
            ∀ (zN : ℕ → EuclideanSpace ℝ (Fin dz)),
              (∀ᶠ N in atTop, zN N ∈ K ∧ ∀ z ∈ K, fN N (zN N) ≤ fN N z) →
              ∀ zstar ∈ K, (∀ z ∈ K, f zstar ≤ f z) →
                Tendsto (fun N => f (zN N)) atTop (𝓝 (f zstar)) ∧
                Tendsto (fun N => Metric.infDist (zN N)
                  {z | z ∈ K ∧ ∀ z' ∈ K, f z ≤ f z'}) atTop (𝓝 0) := by
          intro K f fN hK hKne hf hu zN hzN zstar hzstar hstar
          have hvalue : Tendsto (fun N => f (zN N)) atTop (𝓝 (f zstar)) := by
            apply Metric.tendsto_nhds.mpr
            intro ε hε
            have he := (Metric.tendstoUniformlyOn_iff.mp hu) (ε / 3) (by positivity)
            filter_upwards [he, hzN] with N hN hz
            have hnear := hN (zN N) hz.1
            have hfixed := hN zstar hzstar
            have hmin := hz.2 zstar hzstar
            have hlow := hstar (zN N) hz.1
            rw [Real.dist_eq] at hnear hfixed ⊢
            have hn := (abs_lt.mp hnear)
            have hs := (abs_lt.mp hfixed)
            apply abs_lt.mpr
            constructor <;> linarith
          refine ⟨hvalue, ?_⟩
          let A : Set (EuclideanSpace ℝ (Fin dz)) :=
            {z | z ∈ K ∧ ∀ z' ∈ K, f z ≤ f z'}
          have hAst : zstar ∈ A := ⟨hzstar, hstar⟩
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          let B := K ∩ {z | ε ≤ Metric.infDist z A}
          have hB : IsCompact B := hK.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt A))
          by_cases hBne : B.Nonempty
          · obtain ⟨b, hb, hbmin⟩ := hB.exists_isMinOn hBne (hf.mono Set.inter_subset_left)
            have hbnot : b ∉ A := by
              intro hba
              have hzero : Metric.infDist b A = 0 := Metric.infDist_zero_of_mem hba
              have := hb.2
              change ε ≤ Metric.infDist b A at this
              rw [hzero] at this
              linarith
            have hgap : f zstar < f b := by
              have hle := hstar b hb.1
              apply lt_of_le_of_ne hle
              intro heq
              apply hbnot
              refine ⟨hb.1, ?_⟩
              intro z hz
              rw [← heq]
              exact hstar z hz
            have hlt : ∀ᶠ N in atTop, f (zN N) < f b := hvalue.eventually (gt_mem_nhds hgap)
            filter_upwards [hlt, hzN] with N hN hz
            rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
            by_contra hnot
            have hzB : zN N ∈ B := ⟨hz.1, le_of_not_gt hnot⟩
            have hbad : f b ≤ f (zN N) := hbmin hzB
            linarith
          · filter_upwards [hzN] with N hz
            rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
            by_contra hnot
            exact hBne ⟨zN N, hz.1, le_of_not_gt hnot⟩
        have hpathwise : ∀ ω, (∀ i, (S i ω).2 ∈ Ys) → ∀ x,
            (∃ K : Set (EuclideanSpace ℝ (Fin dz)), IsCompact K ∧ K ⊆ Z ∧
              (∃ zstar ∈ K, zstar ∈ KNN.optSet μ c Z x) ∧
              ContinuousOn (fun z => KNN.condCost μ c z x) K ∧
              TendstoUniformlyOn
                (fun N z => obj ω x N z)
                (fun z => KNN.condCost μ c z x) atTop K ∧
              ∀ᶠ N in atTop, ∀ z ∈ Z, z ∉ K → ∀ zstar ∈ K,
                zstar ∈ KNN.optSet μ c Z x →
                obj ω x N zstar <
                obj ω x N z) →
            (KNN.optSet μ c Z x).Nonempty ∧
            (∀ᶠ N in atTop, (prescription (.recursive) C δ c Z S N ω x).Nonempty) ∧
            ∀ zN : ℕ → EuclideanSpace ℝ (Fin dz),
              (∀ᶠ N in atTop, zN N ∈ prescription (.recursive) C δ c Z S N ω x) →
              (∀ zstar ∈ KNN.optSet μ c Z x,
                Tendsto (fun N => KNN.condCost μ c (zN N) x) atTop
                  (𝓝 (KNN.condCost μ c zstar x))) ∧
              Tendsto (fun N => Metric.infDist (zN N) (KNN.optSet μ c Z x))
                atTop (𝓝 0) := by
          intro ω hω x hdata
          obtain ⟨K, hK, hKZ, ⟨zstar, hzK, hzopt⟩, hf, hu, htail⟩ := hdata
          let f := fun z => KNN.condCost μ c z x
          let fN := fun N z => obj ω x N z
          have hKne : K.Nonempty := ⟨zstar, hzK⟩
          have hattain : ∀ᶠ N in atTop, (prescription (.recursive) C δ c Z S N ω x).Nonempty := by
            filter_upwards [htail] with N hN
            obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hKne ((hcostcont ω hω x N).mono hKZ)
            refine ⟨z, hKZ hz, ?_⟩
            intro z' hz'
            by_cases hz'K : z' ∈ K
            · exact hmin hz'K
            · exact (hmin hzK).trans (hN z' hz' hz'K zstar hzK hzopt).le
          refine ⟨⟨zstar, hzopt⟩, hattain, ?_⟩
          intro zN hzN
          have hzN' : ∀ᶠ N in atTop, zN N ∈ K ∧ ∀ z ∈ K, fN N (zN N) ≤ fN N z := by
            filter_upwards [hzN, htail] with N hN hT
            have hz : zN N ∈ Z ∧ ∀ z ∈ Z, fN N (zN N) ≤ fN N z := hN
            refine ⟨?_, fun z hzK => hz.2 z (hKZ hzK)⟩
            by_contra hnK
            exact (not_lt_of_ge (hz.2 zstar hzopt.1)) (hT (zN N) hz.1 hnK zstar hzK hzopt)
          have hst := hstable K f fN hK hKne hf hu zN hzN' zstar hzK
            (fun z hz => hzopt.2 z (hKZ hz))
          refine ⟨?_, ?_⟩
          · intro z' hz'
            have heq : f zstar = f z' := le_antisymm (hzopt.2 z' hz'.1) (hz'.2 zstar hzopt.1)
            simpa only [f, heq] using hst.1
          · let A := {z | z ∈ K ∧ ∀ z' ∈ K, f z ≤ f z'}
            have hAne : A.Nonempty := ⟨zstar, hzK, fun z hz => hzopt.2 z (hKZ hz)⟩
            have hAZ : A ⊆ KNN.optSet μ c Z x := by
              intro z hz
              refine ⟨hKZ hz.1, ?_⟩
              intro z' hz'
              exact (hz.2 zstar hzK).trans (hzopt.2 z' hz')
            apply squeeze_zero (fun N => Metric.infDist_nonneg)
              (fun N => Metric.infDist_le_infDist_of_subset hAZ hAne)
            exact hst.2
        have hweightedLimit : ∀ (u v : ℕ → ℝ) L,
            (∀ i, 0 < v i) → Tendsto (fun N => ∑ i ∈ Finset.range N, v i) atTop atTop →
            Tendsto (fun i => u i / v i) atTop (𝓝 L) →
            Tendsto (fun N => (∑ i ∈ Finset.range N, u i) / (∑ i ∈ Finset.range N, v i))
              atTop (𝓝 L) := by
          intro u v L hv hsum hlim
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          have hε2 : 0 < ε / 2 := by positivity
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) _ hε2)
          let H := ∑ i ∈ Finset.range K, |u i - L * v i|
          have htail : ∀ i, K ≤ i → |u i - L * v i| ≤ (ε / 2) * v i := by
            intro i hi
            have hb := hK i hi
            rw [Real.dist_eq] at hb
            have heq : u i / v i - L = (u i - L * v i) / v i := by
              rw [sub_div, mul_div_cancel_right₀ _ (hv i).ne']
            rw [heq, abs_div, abs_of_pos (hv i)] at hb
            exact ((div_lt_iff₀ (hv i)).mp hb).le
          have hhead : Tendsto (fun N => H / (∑ i ∈ Finset.range N, v i)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hsum
          have he := hhead.eventually (gt_mem_nhds hε2)
          have hpos := hsum.eventually (eventually_gt_atTop (0 : ℝ))
          filter_upwards [he, hpos, eventually_ge_atTop K] with N hH hN hKN
          have hsumerr : (∑ i ∈ Finset.range N, |u i - L * v i|) ≤
              H + (ε / 2) * (∑ i ∈ Finset.range N, v i) := by
            have hsplit : (∑ i ∈ Finset.range N, |u i - L * v i|) =
                H + ∑ i ∈ Finset.range (N - K), |u (K + i) - L * v (K + i)| := by
              conv_lhs => rw [← Nat.add_sub_of_le hKN]
              rw [Finset.sum_range_add]
            have hvsplit : (∑ i ∈ Finset.range N, v i) =
                (∑ i ∈ Finset.range K, v i) + ∑ i ∈ Finset.range (N - K), v (K + i) := by
              conv_lhs => rw [← Nat.add_sub_of_le hKN]
              rw [Finset.sum_range_add]
            have htailSum : (∑ i ∈ Finset.range (N - K), |u (K + i) - L * v (K + i)|) ≤
                (ε / 2) * ∑ i ∈ Finset.range (N - K), v (K + i) := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i hi => htail (K + i) (Nat.le_add_right K i)
            have hheadV : 0 ≤ (ε / 2) * ∑ i ∈ Finset.range K, v i :=
              mul_nonneg hε2.le (Finset.sum_nonneg fun i hi => (hv i).le)
            rw [hsplit, hvsplit, mul_add]
            linarith only [htailSum, hheadV]
          have hsumabs := Finset.abs_sum_le_sum_abs (fun i => u i - L * v i) (Finset.range N)
          have heq : (∑ i ∈ Finset.range N, u i) / (∑ i ∈ Finset.range N, v i) - L =
              (∑ i ∈ Finset.range N, (u i - L * v i)) / (∑ i ∈ Finset.range N, v i) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_cancel_right₀ _ hN.ne']
          rw [Real.dist_eq, heq, abs_div, abs_of_pos hN]
          apply (div_lt_iff₀ hN).mpr
          have hH' := (div_lt_iff₀ hN).mp hH
          linarith only [hsumerr, hsumabs, hH']
        have hseries : ∀ V : ℕ → Ω → ℝ,
            (∀ i, StronglyMeasurable (V i)) → iIndepFun V P →
            (∀ i, MemLp (V i) 2 P) → (∀ i, (∫ ω, V i ω ∂P) = 0) →
            Summable (fun i => ∫ ω, (V i ω) ^ 2 ∂P) →
            ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, V i ω) atTop (𝓝 l) := by
          intro V hVm hVi hV2 hV0 hVs
          let F := Filtration.natural V hVm
          let W := fun n ω => ∑ i ∈ Finset.range (n + 1), V i ω
          have hWI : ∀ n, Integrable (W n) P := by
            intro n
            exact integrable_finsetSum _ (fun i hi => (hV2 i).integrable (by norm_num))
          have hW2 : ∀ n, MemLp (W n) 2 P := by
            intro n
            simpa only [W, ← Finset.sum_apply] using memLp_finsetSum' (Finset.range (n + 1)) (fun i hi => hV2 i)
          have hW0 : ∀ n, (∫ ω, W n ω ∂P) = 0 := by
            intro n
            rw [show W n = fun ω => ∑ i ∈ Finset.range (n + 1), V i ω from rfl,
              integral_finsetSum _ (fun i hi => (hV2 i).integrable (by norm_num))]
            simp only [hV0, Finset.sum_const_zero]
          have hWA : StronglyAdapted F W := by
            intro n
            have hh : ∀ i ∈ Finset.range (n + 1), StronglyMeasurable[F n] (V i) := by
              intro i hi
              exact (Filtration.stronglyAdapted_natural hVm i).mono
                (F.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
            simpa only [W, ← Finset.sum_apply] using Finset.stronglyMeasurable_sum (Finset.range (n + 1)) hh
          have hWM : Martingale W F P := by
            apply martingale_of_condExp_sub_eq_zero_nat hWA hWI
            intro n
            have heq : W (n + 1) - W n = V (n + 1) := by
              ext ω
              simp [W, Finset.sum_range_succ]
            rw [heq]
            have ht := hVi.condExp_natural_ae_eq_of_lt hVm (Nat.lt_succ_self n)
            change P[V (n + 1) | F n] =ᵐ[P] fun _ => 0
            simpa only [hV0] using ht
          have hWsq : ∀ n, (∫ ω, (W n ω) ^ 2 ∂P) =
              ∑ i ∈ Finset.range (n + 1), ∫ ω, (V i ω) ^ 2 ∂P := by
            intro n
            rw [← variance_of_integral_eq_zero (hW2 n).aemeasurable (hW0 n)]
            have heq : W n = ∑ i ∈ Finset.range (n + 1), V i := by
              ext ω
              simp only [W, Finset.sum_apply]
            rw [heq, IndepFun.variance_sum (fun i hi => hV2 i)
              (fun i hi j hj hij => hVi.indepFun hij)]
            apply Finset.sum_congr rfl
            intro i hi
            exact variance_of_integral_eq_zero (hV2 i).aemeasurable (hV0 i)
          let R : NNReal := ⟨1 + ∑' i, ∫ ω, (V i ω) ^ 2 ∂P,
            add_nonneg zero_le_one (tsum_nonneg fun i => integral_nonneg fun ω => sq_nonneg _)⟩
          have hWR : ∀ n, eLpNorm (W n) 1 P ≤ R := by
            intro n
            rw [(memLp_one_iff_integrable.mpr (hWI n)).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
            simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
            rw [← ENNReal.ofReal_coe_nnreal]
            change ENNReal.ofReal (∫ ω, ‖W n ω‖ ∂P) ≤ ENNReal.ofReal (1 + ∑' i, ∫ ω, (V i ω) ^ 2 ∂P)
            apply ENNReal.ofReal_le_ofReal
            calc
              _ ≤ ∫ ω, 1 + (W n ω) ^ 2 ∂P := by
                apply integral_mono (hWI n).norm ((integrable_const 1).add (hW2 n).integrable_sq)
                intro ω
                change ‖W n ω‖ ≤ 1 + (W n ω) ^ 2
                rw [Real.norm_eq_abs]
                nlinarith only [sq_nonneg (|W n ω| - 1), sq_abs (W n ω), sq_nonneg (W n ω)]
              _ = 1 + ∑ i ∈ Finset.range (n + 1), ∫ ω, (V i ω) ^ 2 ∂P := by
                rw [integral_add (integrable_const 1) (hW2 n).integrable_sq, hWsq]
                simp
              _ ≤ _ := add_le_add le_rfl (hVs.sum_le_tsum _ (fun i hi => integral_nonneg fun ω => sq_nonneg _))
          have ht := hWM.submartingale.exists_ae_tendsto_of_bdd hWR
          filter_upwards [ht] with ω hω
          obtain ⟨l, hl⟩ := hω
          refine ⟨l, ?_⟩
          apply (tendsto_add_atTop_iff_nat 1).mp
          exact hl
        have hkronecker : ∀ (b U : ℕ → ℝ), b 0 = 0 →
            (∀ i, b i < b (i + 1)) → Tendsto b atTop atTop →
            (∃ l : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, U i / b (i + 1)) atTop (𝓝 l)) →
            Tendsto (fun n => (∑ i ∈ Finset.range n, U i) / b n) atTop (𝓝 0) := by
          intro b U hb0 hb ht hsum
          obtain ⟨l, hl⟩ := hsum
          let B := fun n => ∑ i ∈ Finset.range n, U i / b (i + 1)
          let v := fun i => b (i + 1) - b i
          have hv : ∀ i, 0 < v i := fun i => sub_pos.mpr (hb i)
          have htel : ∀ n, (∑ i ∈ Finset.range n, v i) = b n := by
            intro n
            dsimp [v]
            rw [Finset.sum_range_sub]
            simp [hb0]
          have hbl : Tendsto (fun n => (∑ i ∈ Finset.range n, v i * B i) / b n) atTop (𝓝 l) := by
            have hq : Tendsto (fun i => (v i * B i) / v i) atTop (𝓝 l) := by
              simpa only [mul_div_cancel_left₀ _ (hv _).ne'] using hl
            simpa only [htel] using hweightedLimit (fun i => v i * B i) v l hv
              (by simpa only [htel] using ht) hq
          have hbpos : ∀ n, 0 < b (n + 1) := by
            intro n
            have hm : Monotone b := (strictMono_nat_of_lt_succ hb).monotone
            exact lt_of_le_of_lt (hb0 ▸ hm (Nat.zero_le n)) (hb n)
          have hab : ∀ n, (∑ i ∈ Finset.range n, U i) =
              b n * B n - ∑ i ∈ Finset.range n, v i * B i := by
            intro n
            induction n with
            | zero => simp [B, hb0]
            | succ n ih =>
              have hBn : B (n + 1) = B n + U n / b (n + 1) := by
                exact Finset.sum_range_succ _ _
              rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hBn]
              dsimp [v]
              rw [mul_add, mul_div_cancel₀ _ (hbpos n).ne']
              ring
          have hr := hl.sub hbl
          simp only [sub_self] at hr
          apply hr.congr'
          filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
          rw [hab]
          change B n - (∑ i ∈ Finset.range n, v i * B i) / b n = _
          rw [sub_div, mul_div_cancel_left₀ _ hn.ne']
        have hfiniteChange : ∀ (b U V : ℕ → ℝ), Tendsto b atTop atTop →
            (∀ᶠ i in atTop, U i = V i) →
            Tendsto (fun N => ((∑ i ∈ Finset.range N, U i) - (∑ i ∈ Finset.range N, V i)) / b N)
              atTop (𝓝 0) := by
          intro b U V hb hUV
          obtain ⟨K, hK⟩ := eventually_atTop.mp hUV
          have ht : Tendsto (fun N => (∑ i ∈ Finset.range K, (U i - V i)) / b N) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hb
          apply ht.congr'
          filter_upwards [eventually_ge_atTop K] with N hN
          rw [← Finset.sum_sub_distrib]
          congr 1
          conv_rhs => rw [← Nat.add_sub_of_le hN, Finset.sum_range_add]
          rw [Finset.sum_eq_zero (fun i hi => sub_eq_zero.mpr (hK (K + i) (Nat.le_add_right _ _))), add_zero]
        have hdominatedAverage : ∀ (b u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (L : ℕ → ℝ),
            Tendsto b atTop atTop → Tendsto L atTop (𝓝 0) →
            (∀ M i, 0 ≤ v M i) →
            (∀ M, Tendsto (fun N => (∑ i ∈ Finset.range N, v M i) / b N) atTop (𝓝 (L M))) →
            (∀ M, ∀ᶠ i in atTop, |u i| ≤ v M i) →
            Tendsto (fun N => (∑ i ∈ Finset.range N, u i) / b N) atTop (𝓝 0) := by
          intro b u v L hb hL hv hvlim hu
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          have hε3 : 0 < ε / 3 := by positivity
          obtain ⟨M, hM⟩ := (hL.eventually (gt_mem_nhds hε3)).exists
          obtain ⟨K, hK⟩ := eventually_atTop.mp (hu M)
          let H := ∑ i ∈ Finset.range K, |u i|
          have hhead : Tendsto (fun N => H / b N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hb
          have htail := (hvlim M).eventually (gt_mem_nhds (lt_add_of_pos_right (L M) hε3))
          filter_upwards [hhead.eventually (gt_mem_nhds hε3), htail,
            hb.eventually (eventually_gt_atTop (0 : ℝ)), eventually_ge_atTop K] with N hH hV hbN hKN
          have hbound : |∑ i ∈ Finset.range N, u i| ≤ H + ∑ i ∈ Finset.range N, v M i := by
            have husplit : (∑ i ∈ Finset.range N, u i) =
                (∑ i ∈ Finset.range K, u i) + ∑ i ∈ Finset.range (N - K), u (K + i) := by
              conv_lhs => rw [← Nat.add_sub_of_le hKN]
              rw [Finset.sum_range_add]
            have hvsplit : (∑ i ∈ Finset.range N, v M i) =
                (∑ i ∈ Finset.range K, v M i) + ∑ i ∈ Finset.range (N - K), v M (K + i) := by
              conv_lhs => rw [← Nat.add_sub_of_le hKN]
              rw [Finset.sum_range_add]
            have htailbound : |∑ i ∈ Finset.range (N - K), u (K + i)| ≤
                ∑ i ∈ Finset.range (N - K), v M (K + i) :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i hi => hK (K + i) (Nat.le_add_right _ _))
            have hheadbound : |∑ i ∈ Finset.range K, u i| ≤ H := Finset.abs_sum_le_sum_abs _ _
            have hheadV : 0 ≤ ∑ i ∈ Finset.range K, v M i := Finset.sum_nonneg fun i hi => hv _ _
            rw [husplit, hvsplit]
            exact (abs_add_le _ _).trans (by linarith only [htailbound, hheadbound, hheadV])
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hbN]
          have hbound' := (div_le_div_iff_of_pos_right hbN).mpr hbound
          rw [add_div] at hbound'
          linarith only [hbound', hH, hV, hM]
        have hregression : ∀ h : EuclideanSpace ℝ (Fin dy) → ℝ,
            Integrable (fun p => h p.2) μ →
            ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
              Tendsto
                (fun N => KNN.weightedMean
                  (wt ω x) (fun i => (S i ω).2) h N)
                atTop (𝓝 (∫ y, h y ∂μ.condKernel x)) := by
          clear hpathwise hstable hcompact_minimizers hDbound hDnullcond hDint hpointall huniform hcostbound hcostcont hcondcont hintall hdint hYcond hXcond hccont hys hweight hscore
          have hbpos : ∀ i : ℕ, 0 < bandwidth C δ (i + 1) := by
            intro i
            unfold bandwidth
            apply mul_pos hC
            exact Real.rpow_pos_of_pos (by positivity) _
          have hbtend : Tendsto (fun i : ℕ => bandwidth C δ (i + 1)) atTop (𝓝 0) := by
            have ht : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
            simpa only [bandwidth, mul_zero] using
              (tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hδ).comp ht) :
                Tendsto (fun i => C * (((i + 1 : ℕ) : ℝ) ^ (-δ))) atTop (𝓝 (C * 0)))
          let k := fun (x : EuclideanSpace ℝ (Fin dx)) (i : ℕ)
              (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) =>
            kernel .naive ((bandwidth C δ (i + 1))⁻¹ • (p.1 - x))
          have hkball : ∀ x i p, k x i p =
              (if dist p.1 x ≤ bandwidth C δ (i + 1) then 1 else 0) := by
            intro x i p
            dsimp [k, kernel]
            have hi := hbpos i
            have hinv : 0 ≤ (bandwidth C δ (i + 1))⁻¹ := inv_nonneg.mpr hi.le
            simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv,
              inv_mul_le_iff₀ hi, mul_one, ← dist_eq_norm]
          have hkmeas : ∀ x i, Measurable (k x i) := by
            intro x i
            have heq : k x i = fun p => if dist p.1 x ≤ bandwidth C δ (i + 1) then 1 else 0 :=
              funext (hkball x i)
            rw [heq]
            exact measurable_const.ite
              (measurableSet_le (measurable_fst.dist measurable_const) measurable_const) measurable_const
          have hk01 : ∀ x i p, 0 ≤ k x i p ∧ k x i p ≤ 1 := by
            intro x i p
            rw [hkball]
            split <;> norm_num
          let a := fun (x : EuclideanSpace ℝ (Fin dx)) (N : ℕ) =>
            ∑ i ∈ Finset.range N, ∫ p, k x i p ∂μ
          have hlinear : ∀ g : EuclideanSpace ℝ (Fin dy) → ℝ,
              Integrable (fun p => g p.2) μ →
              ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
                Tendsto (fun N => (∑ i ∈ Finset.range N,
                  k x i (S i ω) * g (S i ω).2) / a x N)
                  atTop (𝓝 (∫ y, g y ∂μ.condKernel x)) := by
            intro h hh
            have hki : ∀ x i, Integrable (fun p => k x i p * h p.2) μ := by
              intro x i
              apply hh.bdd_mul (hkmeas x i).aestronglyMeasurable
              exact Filter.Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hk01 x i p).1]
                exact (hk01 x i p).2
            let f := fun t : EuclideanSpace ℝ (Fin dx) => ∫ y, h y ∂μ.condKernel t
            have hES : ∀ x i, (∫ p, k x i p ∂μ) =
                μ.fst.real (Metric.closedBall x (bandwidth C δ (i + 1))) := by
              intro x i
              let T := Metric.closedBall x (bandwidth C δ (i + 1))
              have hT : MeasurableSet T := measurableSet_closedBall
              have hTm : AEStronglyMeasurable (T.indicator (fun _ => (1 : ℝ))) (μ.map Prod.fst) :=
                (measurable_const.indicator hT).aestronglyMeasurable
              calc
                _ = ∫ p, T.indicator (fun _ => (1 : ℝ)) p.1 ∂μ := by
                  apply integral_congr_ae
                  exact Filter.Eventually.of_forall fun p => by
                    simp [hkball, T, Set.indicator_apply, Metric.mem_closedBall]
                _ = ∫ t, T.indicator (fun _ => (1 : ℝ)) t ∂μ.fst :=
                  (integral_map measurable_fst.aemeasurable hTm).symm
                _ = μ.fst.real T := integral_indicator_one hT
            have hdim : δ * (dx : ℝ) < 1 := by
              have hd : 0 < (dx : ℝ) := Nat.cast_pos.mpr hdx
              have hh := (lt_div_iff₀ (mul_pos two_pos hd : 0 < 2 * (dx : ℝ))).mp hbandwidth
              nlinarith only [hh, mul_pos hδ hd]
            have hpownot : ¬Summable (fun i : ℕ => bandwidth C δ (i + 1) ^ dx) := by
              intro hs
              have hscale : ∀ i : ℕ, bandwidth C δ (i + 1) ^ dx =
                  C ^ dx * (((i + 1 : ℕ) : ℝ) ^ ((-δ) * (dx : ℝ))) := by
                intro i
                rw [bandwidth, mul_pow, ← Real.rpow_natCast (((i + 1 : ℕ) : ℝ) ^ (-δ)) dx,
                  ← Real.rpow_mul (by positivity : 0 ≤ ((i + 1 : ℕ) : ℝ))]
              have hs' : Summable (fun i : ℕ => C ^ dx * (((i + 1 : ℕ) : ℝ) ^ ((-δ) * (dx : ℝ)))) :=
                hs.congr hscale
              have hs'' := (summable_mul_left_iff (pow_ne_zero dx hC.ne')).mp hs'
              have hsbase : Summable (fun i : ℕ => (i : ℝ) ^ ((-δ) * (dx : ℝ))) :=
                (summable_nat_add_iff (f := fun i : ℕ => (i : ℝ) ^ ((-δ) * (dx : ℝ))) 1).mp hs''
              have hexp := Real.summable_nat_rpow.mp hsbase
              nlinarith only [hexp, hdim]
            have hdenatTop : ∀ᵐ x ∂μ.fst, Tendsto (a x) atTop atTop := by
              let vol := (volume : Measure (EuclideanSpace ℝ (Fin dx)))
              let V := vol.real (Metric.ball 0 1)
              have hV : 0 < V := ENNReal.toReal_pos
                (Metric.measure_ball_pos vol (0 : EuclideanSpace ℝ (Fin dx)) zero_lt_one).ne'
                measure_ball_lt_top.ne
              have hdiff := Besicovitch.ae_tendsto_rnDeriv vol μ.fst
              filter_upwards [hdiff, Measure.rnDeriv_lt_top vol μ.fst, μ.fst.support_mem_ae] with x hx hfin hsup
              have hbgt : Tendsto (fun i : ℕ => bandwidth C δ (i + 1)) atTop (𝓝[>] 0) :=
                tendsto_nhdsWithin_iff.mpr ⟨hbtend, Filter.Eventually.of_forall fun i => hbpos i⟩
              have ht := (ENNReal.tendsto_toReal hfin.ne).comp (hx.comp hbgt)
              let M := (vol.rnDeriv μ.fst x).toReal + 1
              have hM : 0 < M := by dsimp [M]; positivity
              have hbound : ∀ᶠ i in atTop,
                  vol.real (Metric.closedBall x (bandwidth C δ (i + 1))) /
                    μ.fst.real (Metric.closedBall x (bandwidth C δ (i + 1))) < M := by
                have he := ht.eventually (gt_mem_nhds (lt_add_one (vol.rnDeriv μ.fst x).toReal))
                simpa only [Function.comp_apply, ENNReal.toReal_div, measureReal_def] using he
              apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
                (fun i => integral_nonneg (fun p => (hk01 x i p).1))).mp
              intro hs
              apply hpownot
              apply (hs.mul_left (M / V)).of_norm_bounded_eventually_nat
              filter_upwards [hbound] with i hi
              have hpball : 0 < μ.fst.real (Metric.closedBall x (bandwidth C δ (i + 1))) := by
                apply ENNReal.toReal_pos _ (measure_ne_top _ _)
                exact ((Measure.mem_support_iff_forall x).mp hsup _
                  (Metric.closedBall_mem_nhds _ (hbpos i))).ne'
              have hvol : vol.real (Metric.closedBall x (bandwidth C δ (i + 1))) =
                  bandwidth C δ (i + 1) ^ dx * V := by
                simpa only [finrank_euclideanSpace, Fintype.card_fin] using
                  (Measure.addHaar_real_closedBall vol x (hbpos i).le)
              have hb := (div_lt_iff₀ hpball).mp hi
              rw [hvol] at hb
              rw [Real.norm_eq_abs, abs_of_pos (pow_pos (hbpos i) dx), hES]
              rw [div_mul_eq_mul_div]
              apply (le_div_iff₀ hV).mpr
              nlinarith only [hb]
            have hmeanall : ∀ g : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ,
                Integrable g μ → ∀ᵐ x ∂μ.fst,
                Tendsto (fun N => (∑ i ∈ Finset.range N, ∫ p, k x i p * g p ∂μ) / a x N)
                  atTop (𝓝 (∫ y, g (x,y) ∂μ.condKernel x)) := by
              intro g hg
              have hgi : ∀ x i, Integrable (fun p => k x i p * g p) μ := by
                intro x i
                exact hg.bdd_mul (hkmeas x i).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun p => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hk01 x i p).1]
                    exact (hk01 x i p).2)
              let fg := fun t : EuclideanSpace ℝ (Fin dx) => ∫ y, g (t,y) ∂μ.condKernel t
              have hfg : Integrable fg μ.fst := hg.integral_condKernel
              have he : ∀ x i, (∫ p, k x i p * g p ∂μ) =
                  ∫ t in Metric.closedBall x (bandwidth C δ (i + 1)), fg t ∂μ.fst := by
                intro x i
                have hi : Integrable (fun p => k x i p * g p) (μ.fst ⊗ₘ μ.condKernel) := by
                  rw [μ.disintegrate μ.condKernel]
                  exact hgi x i
                conv_lhs => rw [← μ.disintegrate μ.condKernel]
                rw [Measure.integral_compProd hi, ← integral_indicator measurableSet_closedBall]
                apply integral_congr_ae
                apply Filter.Eventually.of_forall
                intro t
                by_cases ht : dist t x ≤ bandwidth C δ (i + 1)
                · simp [hkball, Metric.mem_closedBall, ht, fg]
                · simp [hkball, Metric.mem_closedBall, ht]
              have hratioG : ∀ᵐ x ∂μ.fst, Tendsto
                  (fun i => (∫ p, k x i p * g p ∂μ) / (∫ p, k x i p ∂μ)) atTop (𝓝 (fg x)) := by
                have hdif := (Besicovitch.vitaliFamily μ.fst).ae_tendsto_average hfg.locallyIntegrable
                filter_upwards [hdif] with x hx
                have hbgt : Tendsto (fun i : ℕ => bandwidth C δ (i + 1)) atTop (𝓝[>] 0) :=
                  tendsto_nhdsWithin_iff.mpr ⟨hbtend, Filter.Eventually.of_forall fun i => hbpos i⟩
                have ht := (hx.comp (Besicovitch.tendsto_filterAt μ.fst x)).comp hbgt
                simpa only [Function.comp_def, he, hES, setAverage_eq, smul_eq_mul, div_eq_inv_mul] using ht
              filter_upwards [hratioG, hdenatTop, μ.fst.support_mem_ae] with x hx hden hsup
              apply hweightedLimit (fun i => ∫ p, k x i p * g p ∂μ)
                (fun i => ∫ p, k x i p ∂μ) (fg x) _ hden hx
              intro i
              rw [hES]
              apply ENNReal.toReal_pos _ (measure_ne_top _ _)
              exact ((Measure.mem_support_iff_forall x).mp hsup _
                (Metric.closedBall_mem_nhds _ (hbpos i))).ne'
            have hmeanlimit : ∀ᵐ x ∂μ.fst,
                Tendsto (fun N => (∑ i ∈ Finset.range N, ∫ p, k x i p * h p.2 ∂μ) / a x N)
                  atTop (𝓝 (f x)) := hmeanall (fun p => h p.2) hh
            have hfluct : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ.fst,
                Tendsto (fun N => ((∑ i ∈ Finset.range N, k x i (S i ω) * h (S i ω).2) -
                  (∑ i ∈ Finset.range N, ∫ p, k x i p * h p.2 ∂μ)) / a x N)
                  atTop (𝓝 0) := by
              have hdir_le : ∀ v w : EuclideanSpace ℝ (Fin dx), v ≠ 0 → w ≠ 0 →
                  ‖v‖ ≤ ‖w‖ → dist ((‖v‖⁻¹ : ℝ) • v) ((‖w‖⁻¹ : ℝ) • w) ≤ 1 → dist v w ≤ ‖w‖ := by
                intro v w hv hw hvw hd
                let v' := (‖v‖⁻¹ : ℝ) • v
                let w' := (‖w‖⁻¹ : ℝ) • w
                have hv' : ‖v‖ • v' = v := by
                  dsimp [v']
                  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
                have hw' : ‖w‖ • w' = w := by
                  dsimp [w']
                  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
                have hwn : ‖w'‖ = 1 := norm_smul_inv_norm hw
                have heq : v - w = ‖v‖ • (v' - w') + (‖v‖ - ‖w‖) • w' := by
                  calc
                    _ = ‖v‖ • v' - ‖w‖ • w' := by rw [hv', hw']
                    _ = _ := by module
                have hd' : ‖v' - w'‖ ≤ 1 := hd
                rw [dist_eq_norm, heq]
                calc
                  _ ≤ ‖‖v‖ • (v' - w')‖ + ‖(‖v‖ - ‖w‖) • w'‖ := norm_add_le _ _
                  _ = ‖v‖ * ‖v' - w'‖ + (‖w‖ - ‖v‖) := by
                    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                      abs_of_nonneg (norm_nonneg v), abs_of_nonpos (sub_nonpos.mpr hvw), hwn]
                    ring
                  _ ≤ ‖w‖ := by nlinarith only [mul_le_mul_of_nonneg_left hd' (norm_nonneg v)]
              have hcones : ∃ I : Finset (EuclideanSpace ℝ (Fin dx)),
                  ∃ Q : EuclideanSpace ℝ (Fin dx) → Set (EuclideanSpace ℝ (Fin dx)),
                    (∀ a, MeasurableSet (Q a)) ∧
                    (∀ v, ∃ a ∈ I, v ∈ Q a) ∧
                    ∀ a ∈ I, ∀ v ∈ Q a, ∀ w ∈ Q a, dist v w ≤ max ‖v‖ ‖w‖ := by
                let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) 1
                have hB : IsCompact B := isCompact_closedBall _ _
                obtain ⟨I, hI⟩ := hB.elim_finite_subcover
                  (fun a : EuclideanSpace ℝ (Fin dx) => Metric.ball a (1 / 2))
                  (fun _ => Metric.isOpen_ball)
                  (by intro x hx; exact Set.mem_iUnion.mpr ⟨x, by simp⟩)
                let Q := fun a => {v : EuclideanSpace ℝ (Fin dx) |
                  dist ((‖v‖⁻¹ : ℝ) • v) a < 1 / 2}
                refine ⟨I, Q, ?_, ?_, ?_⟩
                · intro a
                  exact measurableSet_lt
                    (((measurable_norm.inv).smul measurable_id).dist measurable_const) measurable_const
                · intro v
                  have hvB : (‖v‖⁻¹ : ℝ) • v ∈ B := by
                    by_cases hv : v = 0
                    · simp [B, hv]
                    · have hvn : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm hv
                      simpa only [B, Metric.mem_closedBall, dist_zero_right] using hvn.le
                  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hI hvB)
                  obtain ⟨ha, hv⟩ := Set.mem_iUnion.mp ha
                  exact ⟨a, ha, hv⟩
                · intro a ha v hv w hw
                  by_cases hv0 : v = 0
                  · simp [hv0]
                  by_cases hw0 : w = 0
                  · simp [hw0]
                  have hd : dist ((‖v‖⁻¹ : ℝ) • v) ((‖w‖⁻¹ : ℝ) • w) ≤ 1 := by
                    have ht := dist_triangle ((‖v‖⁻¹ : ℝ) • v) a ((‖w‖⁻¹ : ℝ) • w)
                    change dist ((‖v‖⁻¹ : ℝ) • v) a < 1 / 2 at hv
                    change dist ((‖w‖⁻¹ : ℝ) • w) a < 1 / 2 at hw
                    rw [dist_comm a] at ht
                    linarith only [ht, hv, hw]
                  by_cases hvw : ‖v‖ ≤ ‖w‖
                  · exact (hdir_le v w hv0 hw0 hvw hd).trans (le_max_right _ _)
                  · have hother : dist ((‖w‖⁻¹ : ℝ) • w) ((‖v‖⁻¹ : ℝ) • v) ≤ 1 := by
                      simpa only [dist_comm] using hd
                    rw [dist_comm]
                    exact (hdir_le w v hw0 hv0 (le_of_not_ge hvw) hother).trans (le_max_left _ _)
              obtain ⟨I, Q, hQmeas, hQcover, hQdist⟩ := hcones
              have hbanti : Antitone (fun i : ℕ => bandwidth C δ (i + 1)) := by
                intro i j hij
                unfold bandwidth
                apply mul_le_mul_of_nonneg_left _ hC.le
                apply Real.rpow_le_rpow_of_nonpos (by positivity)
                · exact_mod_cast Nat.add_le_add_right hij 1
                · exact neg_nonpos.mpr hδ.le
              let F := fun (u : EuclideanSpace ℝ (Fin dx)) (t : ℝ) q i =>
                {x | x - u ∈ Q q ∧ dist x u ≤ bandwidth C δ (i + 1) ∧ a x (i + 1) < t}
              have hcone_max : ∀ u t, 0 ≤ t → ∀ q ∈ I, ∀ N,
                  ∑ i ∈ Finset.range N, μ.fst.real (F u t q i) ≤ t := by
                intro u t ht q hq N
                induction N with
                | zero => simpa using ht
                | succ N ih =>
                  by_cases hne : (F u t q N).Nonempty
                  · obtain ⟨x, hx⟩ := hne
                    have hsub : ∀ j, j ≤ N → F u t q j ⊆ Metric.closedBall x (bandwidth C δ (j + 1)) := by
                      intro j hj y hy
                      have hd := hQdist q hq (x - u) hx.1 (y - u) hy.1
                      have hxnormN : ‖x - u‖ ≤ bandwidth C δ (N + 1) := by
                        simpa only [dist_eq_norm] using hx.2.1
                      have hxnorm : ‖x - u‖ ≤ bandwidth C δ (j + 1) := hxnormN.trans (hbanti hj)
                      have hynorm : ‖y - u‖ ≤ bandwidth C δ (j + 1) := by
                        simpa only [dist_eq_norm] using hy.2.1
                      have hmax := max_le hxnorm hynorm
                      have hxy : dist x y ≤ bandwidth C δ (j + 1) := by
                        rw [dist_eq_norm, sub_sub_sub_cancel_right] at hd
                        exact hd.trans hmax
                      simpa only [Metric.mem_closedBall, dist_comm] using hxy
                    have hsum : (∑ j ∈ Finset.range (N + 1), μ.fst.real (F u t q j)) ≤ a x (N + 1) := by
                      apply Finset.sum_le_sum
                      intro j hj
                      have hmono := measureReal_mono (μ := μ.fst) (hsub j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
                      exact hmono.trans_eq (hES x j).symm
                    exact hsum.trans hx.2.2.le
                  · have heq : F u t q N = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
                    rw [Finset.sum_range_succ, heq]
                    simpa using ih
              have hmax : ∀ u t, 0 ≤ t → ∀ N,
                  (∑ i ∈ Finset.range N, μ.fst.real {x | dist x u ≤ bandwidth C δ (i + 1) ∧
                    a x (i + 1) < t}) ≤ (I.card : ℝ) * t := by
                intro u t ht N
                have hi : ∀ i, μ.fst.real {x | dist x u ≤ bandwidth C δ (i + 1) ∧ a x (i + 1) < t} ≤
                    ∑ q ∈ I, μ.fst.real (F u t q i) := by
                  intro i
                  have hsub : {x | dist x u ≤ bandwidth C δ (i + 1) ∧ a x (i + 1) < t} ⊆
                      ⋃ q ∈ I, F u t q i := by
                    intro x hx
                    obtain ⟨q, hq, hxq⟩ := hQcover (x - u)
                    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hxq, hx⟩⟩
                  exact (measureReal_mono (μ := μ.fst) hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le I _)
                calc
                  _ ≤ ∑ i ∈ Finset.range N, ∑ q ∈ I, μ.fst.real (F u t q i) :=
                    Finset.sum_le_sum fun i hi' => hi i
                  _ = ∑ q ∈ I, ∑ i ∈ Finset.range N, μ.fst.real (F u t q i) := Finset.sum_comm
                  _ ≤ ∑ q ∈ I, t := Finset.sum_le_sum fun q hq => hcone_max u t ht q hq N
                  _ = (I.card : ℝ) * t := by simp
              have hkparam : ∀ i, Measurable (fun xp : EuclideanSpace ℝ (Fin dx) ×
                  (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) => k xp.1 i xp.2) := by
                intro i
                have heq : (fun xp : EuclideanSpace ℝ (Fin dx) ×
                    (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) => k xp.1 i xp.2) =
                    (fun xp => if dist xp.2.1 xp.1 ≤ bandwidth C δ (i + 1) then 1 else 0) :=
                  funext fun xp => hkball xp.1 i xp.2
                rw [heq]
                exact measurable_const.ite
                  (measurableSet_le ((measurable_fst.comp measurable_snd).dist measurable_fst) measurable_const)
                  measurable_const
              have hameas : ∀ N, Measurable (fun x => a x N) := by
                intro N
                apply Finset.measurable_sum
                intro i hi
                exact ((hkparam i).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
              let H := hh.aestronglyMeasurable.mk
                (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => h p.2)
              have hHmeas : Measurable H := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
              have hHeq : (fun p => h p.2) =ᵐ[μ] H := hh.aestronglyMeasurable.ae_eq_mk
              have hHint : Integrable H μ := hh.congr hHeq
              let T := fun i => {px : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
                  EuclideanSpace ℝ (Fin dx) |
                dist px.2 px.1.1 ≤ bandwidth C δ (i + 1) ∧ a px.2 (i + 1) < |H px.1|}
              have hTmeas : ∀ i, MeasurableSet (T i) := by
                intro i
                exact (measurableSet_le (measurable_snd.dist (measurable_fst.comp measurable_fst))
                  measurable_const).inter
                  (measurableSet_lt ((hameas (i + 1)).comp measurable_snd) (hHmeas.comp measurable_fst).abs)
              have hsection : ∀ i p, (∫ x, (T i).indicator (fun _ => (1 : ℝ)) (p, x) ∂μ.fst) =
                  μ.fst.real {x | dist x p.1 ≤ bandwidth C δ (i + 1) ∧ a x (i + 1) < |H p|} := by
                intro i p
                have hsec : MeasurableSet {x | dist x p.1 ≤ bandwidth C δ (i + 1) ∧
                    a x (i + 1) < |H p|} :=
                  (measurableSet_le (measurable_id.dist measurable_const) measurable_const).inter
                    (measurableSet_lt (hameas (i + 1)) measurable_const)
                exact integral_indicator_one hsec
              have htailbound : ∀ N, (∑ i ∈ Finset.range N, (μ.prod μ.fst).real (T i)) ≤
                  (I.card : ℝ) * ∫ p, |H p| ∂μ := by
                intro N
                have hi : ∀ i, (μ.prod μ.fst).real (T i) =
                    ∫ p, μ.fst.real {x | dist x p.1 ≤ bandwidth C δ (i + 1) ∧
                      a x (i + 1) < |H p|} ∂μ := by
                  intro i
                  have hTi : Integrable ((T i).indicator (fun _ => (1 : ℝ))) (μ.prod μ.fst) :=
                    (integrable_const 1).indicator (hTmeas i)
                  rw [← integral_indicator_one (hTmeas i)]
                  simp only [Pi.one_def]
                  rw [integral_prod _ hTi]
                  apply integral_congr_ae
                  exact Filter.Eventually.of_forall fun p => hsection i p
                simp_rw [hi]
                rw [← integral_finsetSum]
                · rw [← integral_const_mul]
                  apply integral_mono
                  · apply integrable_finsetSum
                    intro i hi'
                    have hTi : Integrable ((T i).indicator (fun _ => (1 : ℝ))) (μ.prod μ.fst) :=
                      (integrable_const 1).indicator (hTmeas i)
                    simpa only [hsection] using hTi.integral_prod_left
                  · exact hHint.abs.const_mul _
                  · intro p
                    exact hmax p.1 |H p| (abs_nonneg _) N
                · intro i hi'
                  have hTi : Integrable ((T i).indicator (fun _ => (1 : ℝ))) (μ.prod μ.fst) :=
                    (integrable_const 1).indicator (hTmeas i)
                  simpa only [hsection] using hTi.integral_prod_left
              have htailsum : Summable (fun i => (μ.prod μ.fst).real (T i)) :=
                summable_of_sum_range_le (fun i => measureReal_nonneg) htailbound
              have htailfinite : (∑' i, (μ.prod μ.fst) (T i)) ≠ ∞ := by
                simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
                  htailsum.tsum_ofReal_ne_top
              let U := fun i => Prod.map (S i) id ⁻¹' T i
              have hUmeasure : ∀ i, (P.prod μ.fst) (U i) = (μ.prod μ.fst) (T i) := by
                intro i
                have hSi : MeasurePreserving (S i) P μ := ⟨hS_meas i, hS_law i⟩
                have hprod := hSi.prod (MeasurePreserving.id μ.fst)
                rw [← hprod.map_eq, Measure.map_apply hprod.measurable (hTmeas i)]
              have hUfinite : (∑' i, (P.prod μ.fst) (U i)) ≠ ∞ := by
                simpa only [hUmeasure] using htailfinite
              have hUevent := ae_eventually_notMem hUfinite
              have hHeqS : ∀ᵐ ω ∂P, ∀ i, h (S i ω).2 = H (S i ω) := by
                apply ae_all_iff.mpr
                intro i
                have heqmap : (fun p => h p.2) =ᵐ[P.map (S i)] H := by
                  rw [hS_law i]
                  exact hHeq
                exact ae_of_ae_map (hS_meas i).aemeasurable heqmap
              have htailae : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ.fst,
                  ∀ᶠ i in atTop, dist (S i ω).1 x ≤ bandwidth C δ (i + 1) →
                    |h (S i ω).2| ≤ a x (i + 1) := by
                filter_upwards [Measure.ae_ae_of_ae_prod hUevent, hHeqS] with ω hω heq
                filter_upwards [hω] with x hx
                filter_upwards [hx] with i hi hdist
                by_contra hn
                apply hi
                change dist x (S i ω).1 ≤ bandwidth C δ (i + 1) ∧
                  a x (i + 1) < |H (S i ω)|
                refine ⟨by simpa only [dist_comm] using hdist, ?_⟩
                rw [← heq i]
                exact lt_of_not_ge hn
              let J := fun i (px : (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) ×
                  EuclideanSpace ℝ (Fin dx)) =>
                if |H px.1| ≤ a px.2 (i + 1) then k px.2 i px.1 * H px.1 / a px.2 (i + 1) else 0
              have hanonneg : ∀ x n, 0 ≤ a x n := by
                intro x n
                exact Finset.sum_nonneg fun i hi => integral_nonneg fun p => (hk01 x i p).1
              have hJmeas : ∀ i, Measurable (J i) := by
                intro i
                exact ((((hkparam i).comp measurable_swap).mul (hHmeas.comp measurable_fst)).div
                  ((hameas (i + 1)).comp measurable_snd)).ite
                  (measurableSet_le (hHmeas.comp measurable_fst).abs
                    ((hameas (i + 1)).comp measurable_snd)) measurable_const
              have hJbound : ∀ i px, |J i px| ≤ 1 := by
                intro i px
                dsimp [J]
                split_ifs with ht
                · by_cases ha : a px.2 (i + 1) = 0
                  · simp [ha]
                  · have ha' : 0 < a px.2 (i + 1) := lt_of_le_of_ne (hanonneg _ _) (Ne.symm ha)
                    rw [abs_div, abs_mul, abs_of_nonneg (hk01 _ _ _).1, abs_of_pos ha']
                    apply (div_le_one ha').mpr
                    exact (mul_le_of_le_one_left (abs_nonneg _) (hk01 _ _ _).2).trans ht
                · norm_num
              let G := fun (p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) (t : ℝ) i =>
                {x | dist x p.1 ≤ bandwidth C δ (i + 1) ∧ a x (i + 1) < t}
              have hGmeas : ∀ p t i, MeasurableSet (G p t i) := by
                intro p t i
                exact (measurableSet_le (measurable_id.dist measurable_const) measurable_const).inter
                  (measurableSet_lt (hameas (i + 1)) measurable_const)
              let A := fun p i j x => ENNReal.ofReal ((1 / 4 : ℝ) ^ j) *
                (G p (|H p| * (2 : ℝ) ^ (j + 1)) i).indicator (fun _ => (1 : ℝ≥0∞)) x
              have hAmeas : ∀ p i j, Measurable (A p i j) := by
                intro p i j
                exact measurable_const.mul (measurable_const.indicator (hGmeas _ _ _))
              have hdyad : ∀ p x i, ENNReal.ofReal ((J i (p, x)) ^ 2) ≤ ∑' j, A p i j x := by
                intro p x i
                by_cases hh0 : H p = 0
                · simp only [J, hh0, mul_zero, zero_div, ite_self, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
                  exact bot_le
                by_cases ht : |H p| ≤ a x (i + 1)
                swap
                · simp only [J, if_neg ht, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
                  exact bot_le
                by_cases hk : dist p.1 x ≤ bandwidth C δ (i + 1)
                swap
                · simp only [J, if_pos ht, hkball, if_neg hk, zero_mul, zero_div,
                    zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
                  exact bot_le
                have hHpos : 0 < |H p| := abs_pos.mpr hh0
                have hapos : 0 < a x (i + 1) := hHpos.trans_le ht
                obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near ((one_le_div hHpos).mpr ht) (by norm_num : (1 : ℝ) < 2)
                have hlo : |H p| * (2 : ℝ) ^ j ≤ a x (i + 1) := by
                  have := (le_div_iff₀ hHpos).mp hjlo
                  simpa only [mul_comm] using this
                have hhi : a x (i + 1) < |H p| * (2 : ℝ) ^ (j + 1) := by
                  have := (div_lt_iff₀ hHpos).mp hjhi
                  simpa only [mul_comm] using this
                have hrat : |H p| / a x (i + 1) ≤ 1 / (2 : ℝ) ^ j := by
                  apply (div_le_div_iff₀ hapos (pow_pos two_pos _)).mpr
                  simpa only [one_mul] using hlo
                have hcoef : (1 / (2 : ℝ) ^ j) ^ 2 = (1 / 4 : ℝ) ^ j := by
                  rw [div_pow, one_pow, ← pow_mul, mul_comm j 2, pow_mul]
                  norm_num [div_pow]
                have hsq : (H p / a x (i + 1)) ^ 2 ≤ (1 / 4 : ℝ) ^ j := by
                  rw [← hcoef, ← sq_abs, abs_div, abs_of_pos hapos]
                  exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hapos.le) hrat 2
                calc
                  _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
                    apply ENNReal.ofReal_le_ofReal
                    simpa only [J, if_pos ht, hkball, if_pos hk, one_mul] using hsq
                  _ = A p i j x := by
                    simp [A, G, Set.indicator_of_mem, dist_comm x p.1, hk, hhi]
                  _ ≤ _ := ENNReal.le_tsum j
              have hAint : ∀ p i j, (∫⁻ x, A p i j x ∂μ.fst) =
                  ENNReal.ofReal ((1 / 4 : ℝ) ^ j) * μ.fst (G p (|H p| * (2 : ℝ) ^ (j + 1)) i) := by
                intro p i j
                dsimp [A]
                rw [lintegral_const_mul _ (measurable_const.indicator (hGmeas _ _ _)),
                  lintegral_indicator_const (hGmeas _ _ _), one_mul]
              have hsecondpoint : ∀ p N, (∑ i ∈ Finset.range N,
                  ∫⁻ x, ENNReal.ofReal ((J i (p,x)) ^ 2) ∂μ.fst) ≤
                  ENNReal.ofReal (4 * (I.card : ℝ) * |H p|) := by
                intro p N
                calc
                  _ ≤ ∑ i ∈ Finset.range N, ∫⁻ x, ∑' j, A p i j x ∂μ.fst := by
                    apply Finset.sum_le_sum
                    intro i hi
                    exact lintegral_mono fun x => hdyad p x i
                  _ = ∑ i ∈ Finset.range N, ∑' j, ∫⁻ x, A p i j x ∂μ.fst := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    exact lintegral_tsum (fun j => (hAmeas p i j).aemeasurable)
                  _ = ∑' j, ∑ i ∈ Finset.range N, ∫⁻ x, A p i j x ∂μ.fst :=
                    (Summable.tsum_finsetSum (fun i hi => ENNReal.summable)).symm
                  _ ≤ ∑' j, ENNReal.ofReal ((1 / 4 : ℝ) ^ j * ((I.card : ℝ) * (|H p| * (2 : ℝ) ^ (j + 1)))) := by
                    apply ENNReal.tsum_le_tsum
                    intro j
                    simp_rw [hAint, ← Finset.mul_sum]
                    rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num) _)]
                    have hb := hmax p.1 (|H p| * (2 : ℝ) ^ (j + 1)) (mul_nonneg (abs_nonneg _) (pow_nonneg zero_le_two _)) N
                    have heq : (∑ i ∈ Finset.range N, μ.fst (G p (|H p| * (2 : ℝ) ^ (j + 1)) i)) =
                        ENNReal.ofReal (∑ i ∈ Finset.range N, μ.fst.real (G p (|H p| * (2 : ℝ) ^ (j + 1)) i)) := by
                      rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => measureReal_nonneg)]
                      apply Finset.sum_congr rfl
                      intro i hi
                      exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
                    rw [heq]
                    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hb) zero_le
                  _ = _ := by
                    have heq : ∀ j : ℕ, (1 / 4 : ℝ) ^ j * ((I.card : ℝ) * (|H p| * (2 : ℝ) ^ (j + 1))) =
                        (2 * (I.card : ℝ) * |H p|) * (1 / 2 : ℝ) ^ j := by
                      intro j
                      rw [pow_succ]
                      have hp : (1 / 4 : ℝ) ^ j * (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by
                        rw [← mul_pow]
                        norm_num
                      calc
                        _ = (2 * (I.card : ℝ) * |H p|) * ((1 / 4 : ℝ) ^ j * (2 : ℝ) ^ j) := by ring
                        _ = _ := by rw [hp]
                    simp_rw [heq, ENNReal.ofReal_mul (show 0 ≤ 2 * (I.card : ℝ) * |H p| from (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (abs_nonneg _)))]
                    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
                      (fun j => by positivity) (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)),
                      tsum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)]
                    norm_num only [one_div, inv_div, div_one, sub_half, inv_inv]
                    calc
                      _ = ENNReal.ofReal (2 * (I.card : ℝ) * |H p|) * ENNReal.ofReal 2 := by norm_num
                      _ = ENNReal.ofReal ((2 * (I.card : ℝ) * |H p|) * 2) :=
                        (ENNReal.ofReal_mul (show 0 ≤ 2 * (I.card : ℝ) * |H p| from (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (abs_nonneg _)))).symm
                      _ = _ := by congr 1; ring
              have hJ2 : ∀ x i, MemLp (fun p => J i (p,x)) 2 μ := by
                intro x i
                apply MemLp.of_bound ((hJmeas i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
                exact Filter.Eventually.of_forall fun p => by
                  change ‖J i (p,x)‖ ≤ 1
                  simpa only [Real.norm_eq_abs] using hJbound i (p,x)
              have hsecondtotal : (∑' i, ∫⁻ px, ENNReal.ofReal ((J i px) ^ 2) ∂μ.prod μ.fst) ≠ ∞ := by
                have hbound : ∀ N, (∑ i ∈ Finset.range N,
                    ∫⁻ px, ENNReal.ofReal ((J i px) ^ 2) ∂μ.prod μ.fst) ≤
                    ENNReal.ofReal (4 * (I.card : ℝ) * ∫ p, |H p| ∂μ) := by
                  intro N
                  calc
                    _ = ∫⁻ p, ∑ i ∈ Finset.range N, ∫⁻ x, ENNReal.ofReal ((J i (p,x)) ^ 2) ∂μ.fst ∂μ := by
                      simp_rw [lintegral_prod _ ((hJmeas _).pow_const 2).ennreal_ofReal.aemeasurable]
                      rw [lintegral_finsetSum]
                      intro i hi
                      exact ((hJmeas i).pow_const 2).ennreal_ofReal.lintegral_prod_right'
                    _ ≤ ∫⁻ p, ENNReal.ofReal (4 * (I.card : ℝ) * |H p|) ∂μ :=
                      lintegral_mono fun p => hsecondpoint p N
                    _ = _ := by
                      rw [← ofReal_integral_eq_lintegral_ofReal (hHint.abs.const_mul _)
                        (Filter.Eventually.of_forall fun p => show 0 ≤ 4 * (I.card : ℝ) * |H p| from mul_nonneg (mul_nonneg zero_le_four (Nat.cast_nonneg _)) (abs_nonneg _)), integral_const_mul]
                exact (lt_of_le_of_lt (ENNReal.tsum_le_of_sum_range_le hbound) ENNReal.ofReal_lt_top).ne
              have hsecondsum : ∀ᵐ x ∂μ.fst, Summable (fun i => ∫ p, (J i (p,x)) ^ 2 ∂μ) := by
                have hfinite : (∫⁻ x, ∑' i, ∫⁻ p, ENNReal.ofReal ((J i (p,x)) ^ 2) ∂μ ∂μ.fst) ≠ ∞ := by
                  rw [lintegral_tsum]
                  · simpa only [← lintegral_prod_symm _ ((hJmeas _).pow_const 2).ennreal_ofReal.aemeasurable]
                      using hsecondtotal
                  · intro i
                    exact (((hJmeas i).pow_const 2).ennreal_ofReal.lintegral_prod_left').aemeasurable
                have hmeas : Measurable (fun x => ∑' i, ∫⁻ p, ENNReal.ofReal ((J i (p,x)) ^ 2) ∂μ) := by
                  apply Measurable.ennreal_tsum
                  intro i
                  exact ((hJmeas i).pow_const 2).ennreal_ofReal.lintegral_prod_left'
                filter_upwards [ae_lt_top hmeas hfinite] with x hx
                have hs := ENNReal.summable_toReal hx.ne
                apply hs.congr
                intro i
                rw [← ofReal_integral_eq_lintegral_ofReal (hJ2 x i).integrable_sq
                  (Filter.Eventually.of_forall fun p => sq_nonneg _), ENNReal.toReal_ofReal
                    (integral_nonneg fun p => sq_nonneg _)]
              let V := fun x i ω => J i (S i ω, x) - ∫ p, J i (p,x) ∂μ
              have hJSm : ∀ x i, Measurable (fun ω => J i (S i ω,x)) := by
                intro x i
                exact (hJmeas i).comp ((hS_meas i).prodMk measurable_const)
              have hJS2 : ∀ x i, MemLp (fun ω => J i (S i ω,x)) 2 P := by
                intro x i
                exact (hJ2 x i).comp_measurePreserving ⟨hS_meas i, hS_law i⟩
              have hJSE : ∀ x i, (∫ ω, J i (S i ω,x) ∂P) = ∫ p, J i (p,x) ∂μ := by
                intro x i
                have hm : AEStronglyMeasurable (fun p => J i (p,x)) (P.map (S i)) := by
                  rw [hS_law i]
                  exact (hJ2 x i).aestronglyMeasurable
                rw [← integral_map (hS_meas i).aemeasurable hm, hS_law i]
              have hVm : ∀ x i, Measurable (V x i) := by
                intro x i
                exact (hJSm x i).sub measurable_const
              have hVind : ∀ x, iIndepFun (V x) P := by
                intro x
                exact hindep.comp
                  (fun i p => J i (p,x) - ∫ q, J i (q,x) ∂μ)
                  (fun i => ((hJmeas i).comp (measurable_id.prodMk measurable_const)).sub measurable_const)
              have hV2 : ∀ x i, MemLp (V x i) 2 P := by
                intro x i
                exact (hJS2 x i).sub (memLp_const _)
              have hV0 : ∀ x i, (∫ ω, V x i ω ∂P) = 0 := by
                intro x i
                dsimp [V]
                rw [integral_sub ((hJS2 x i).integrable (by norm_num)) (integrable_const _), hJSE]
                simp
              have hVvar : ∀ x i, (∫ ω, (V x i ω)^2 ∂P) ≤ ∫ p, (J i (p,x))^2 ∂μ := by
                intro x i
                rw [← variance_of_integral_eq_zero (hV2 x i).aemeasurable (hV0 x i)]
                change Var[(fun ω => J i (S i ω,x) - ∫ p, J i (p,x) ∂μ); P] ≤ _
                rw [variance_sub_const (hJS2 x i).aestronglyMeasurable]
                have hmp : MeasurePreserving (S i) P μ := ⟨hS_meas i, hS_law i⟩
                rw [hmp.variance_fun_comp (hJ2 x i).aemeasurable]
                exact variance_le_expectation_sq (hJ2 x i).aestronglyMeasurable
              have hVseries : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ.fst,
                  ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, V x i ω) atTop (𝓝 l) := by
                have hxw : ∀ᵐ x ∂μ.fst, ∀ᵐ ω ∂P,
                    ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, V x i ω) atTop (𝓝 l) := by
                  filter_upwards [hsecondsum] with x hx
                  exact hseries (V x) (fun i => (hVm x i).stronglyMeasurable) (hVind x)
                    (hV2 x) (hV0 x)
                    (hx.of_nonneg_of_le (fun i => integral_nonneg fun ω => sq_nonneg _) (hVvar x))
                apply (Measure.ae_ae_comm ?_).mp hxw
                apply measurableSet_exists_tendsto
                intro n
                apply Finset.measurable_sum
                intro i hi
                exact ((hJmeas i).comp
                  (((hS_meas i).comp measurable_snd).prodMk measurable_fst)).sub
                  (((hJmeas i).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable.comp measurable_fst)
              have htruncfluct : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ.fst,
                  Tendsto (fun N => (∑ i ∈ Finset.range N,
                    (a x (i + 1) * J i (S i ω,x) - a x (i + 1) * ∫ p, J i (p,x) ∂μ)) / a x N)
                    atTop (𝓝 0) := by
                filter_upwards [hVseries] with ω hω
                filter_upwards [hω, hdenatTop, μ.fst.support_mem_ae] with x hx hden hsup
                have hvpos : ∀ i, 0 < ∫ p, k x i p ∂μ := by
                  intro i
                  rw [hES]
                  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
                  exact ((Measure.mem_support_iff_forall x).mp hsup _
                    (Metric.closedBall_mem_nhds _ (hbpos i))).ne'
                have hapos : ∀ i, 0 < a x (i + 1) := by
                  intro i
                  have ha : a x (i + 1) = a x i + ∫ p, k x i p ∂μ := Finset.sum_range_succ _ _
                  rw [ha]
                  exact add_pos_of_nonneg_of_pos (hanonneg _ _) (hvpos i)
                apply hkronecker (a x)
                  (fun i => a x (i + 1) * J i (S i ω,x) - a x (i + 1) * ∫ p, J i (p,x) ∂μ)
                  (by simp [a])
                  (fun i => by dsimp [a]; rw [Finset.sum_range_succ]; exact lt_add_of_pos_right _ (hvpos i)) hden
                obtain ⟨l, hl⟩ := hx
                refine ⟨l, hl.congr' (Filter.Eventually.of_forall fun n => ?_)⟩
                apply Finset.sum_congr rfl
                intro i hi
                dsimp [V]
                rw [← mul_sub, mul_div_cancel_left₀ _ (hapos i).ne']
              have hJrecover : ∀ x i p, a x (i + 1) * J i (p,x) =
                  if |H p| ≤ a x (i + 1) then k x i p * H p else 0 := by
                intro x i p
                dsimp [J]
                split_ifs with ht
                · by_cases ha : a x (i + 1) = 0
                  · have hH0 : H p = 0 := abs_eq_zero.mp (le_antisymm (ha ▸ ht) (abs_nonneg _))
                    simp only [hH0, mul_zero, zero_div]
                  · rw [mul_div_assoc']
                    exact mul_div_cancel_left₀ _ ha
                · simp
              let R := fun (M : ℕ) p => if (M : ℝ) < |H p| then |H p| else 0
              have hRm : ∀ M, Measurable (R M) := by
                intro M
                exact hHmeas.abs.ite (measurableSet_lt measurable_const hHmeas.abs) measurable_const
              have hRnn : ∀ M p, 0 ≤ R M p := by
                intro M p
                dsimp [R]
                split
                · exact abs_nonneg _
                · exact le_rfl
              have hRle : ∀ M p, |R M p| ≤ |H p| := by
                intro M p
                dsimp [R]
                split <;> simp [abs_nonneg]
              have hRI : ∀ M, Integrable (R M) μ := by
                intro M
                exact hHint.abs.mono' (hRm M).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hRle M p)
              have hRmean : ∀ᵐ x ∂μ.fst, ∀ M : ℕ,
                  Tendsto (fun N => (∑ i ∈ Finset.range N, ∫ p, k x i p * R M p ∂μ) / a x N)
                    atTop (𝓝 (∫ y, R M (x,y) ∂μ.condKernel x)) :=
                ae_all_iff.mpr fun M => hmeanall (R M) (hRI M)
              have hRlim : ∀ᵐ x ∂μ.fst,
                  Tendsto (fun M => ∫ y, R M (x,y) ∂μ.condKernel x) atTop (𝓝 0) := by
                filter_upwards [hHint.condKernel_ae] with x hx
                have ht := tendsto_integral_of_dominated_convergence
                  (F := fun M y => R M (x,y)) (f := fun _ => (0 : ℝ))
                  (fun y => |H (x,y)|)
                  (fun M => ((hRm M).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
                  hx.abs (fun M => Filter.Eventually.of_forall fun y => by
                    simpa only [Real.norm_eq_abs] using hRle M (x,y))
                  (Filter.Eventually.of_forall fun y => by
                    apply tendsto_const_nhds.congr'
                    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop).eventually
                      (eventually_ge_atTop |H (x,y)|)] with M hM
                    simp [R, not_lt.mpr hM])
                simpa only [integral_zero] using ht
              have hRIki : ∀ M x i, Integrable (fun p => k x i p * R M p) μ := by
                intro M x i
                exact (hRI M).bdd_mul (hkmeas x i).aestronglyMeasurable
                  (Filter.Eventually.of_forall fun p => by
                    rw [Real.norm_eq_abs, abs_of_nonneg (hk01 x i p).1]
                    exact (hk01 x i p).2)
              have hEbias : ∀ x i (M : ℕ), (M : ℝ) ≤ a x (i + 1) →
                  |(∫ p, k x i p * h p.2 ∂μ) - a x (i + 1) * ∫ p, J i (p,x) ∂μ| ≤
                    ∫ p, k x i p * R M p ∂μ := by
                intro x i M hM
                rw [← integral_const_mul, ← integral_sub (hki x i) (((hJ2 x i).integrable (by norm_num)).const_mul _)]
                rw [← Real.norm_eq_abs]
                apply (norm_integral_le_integral_norm _).trans
                apply integral_mono_ae
                  ((hki x i).sub (((hJ2 x i).integrable (by norm_num)).const_mul _)).norm (hRIki M x i)
                filter_upwards [hHeq] with p hp
                change ‖k x i p * h p.2 - a x (i + 1) * J i (p,x)‖ ≤ k x i p * R M p
                rw [hp, hJrecover, Real.norm_eq_abs]
                by_cases ht : |H p| ≤ a x (i + 1)
                · rw [if_pos ht, sub_self, abs_zero]
                  exact mul_nonneg (hk01 x i p).1 (hRnn _ _)
                · rw [if_neg ht, sub_zero, abs_mul, abs_of_nonneg (hk01 x i p).1]
                  have hMt : (M : ℝ) < |H p| := lt_of_le_of_lt hM (lt_of_not_ge ht)
                  simp only [R, if_pos hMt, le_refl]
              have hbias : ∀ᵐ x ∂μ.fst,
                  Tendsto (fun N => (∑ i ∈ Finset.range N,
                    ((∫ p, k x i p * h p.2 ∂μ) - a x (i + 1) * ∫ p, J i (p,x) ∂μ)) / a x N)
                    atTop (𝓝 0) := by
                filter_upwards [hRmean, hRlim, hdenatTop] with x hm hl ha
                apply hdominatedAverage (a x)
                  (fun i => (∫ p, k x i p * h p.2 ∂μ) - a x (i + 1) * ∫ p, J i (p,x) ∂μ)
                  (fun M i => ∫ p, k x i p * R M p ∂μ)
                  (fun M => ∫ y, R M (x,y) ∂μ.condKernel x) ha hl
                  (fun M i => integral_nonneg fun p => mul_nonneg (hk01 x i p).1 (hRnn _ _)) hm
                intro M
                have hh := (ha.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop (M : ℝ))
                filter_upwards [hh] with i hi
                exact hEbias x i M hi
              have hsamplediff : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ.fst,
                  Tendsto (fun N => ((∑ i ∈ Finset.range N, k x i (S i ω) * h (S i ω).2) -
                    ∑ i ∈ Finset.range N, a x (i + 1) * J i (S i ω,x)) / a x N) atTop (𝓝 0) := by
                filter_upwards [htailae, hHeqS] with ω hω heq
                filter_upwards [hω, hdenatTop] with x hx ha
                apply hfiniteChange _ _ _ ha
                filter_upwards [hx] with i hi
                rw [hJrecover, ← heq i]
                by_cases hk : dist (S i ω).1 x ≤ bandwidth C δ (i + 1)
                · rw [if_pos (hi hk)]
                · simp only [hkball, if_neg hk, zero_mul, ite_self]
              filter_upwards [hsamplediff, htruncfluct] with ω hω ht
              filter_upwards [hω, ht, hbias] with x hx ht hb
              have hh := (hx.add ht).sub hb
              simp only [zero_add, sub_zero] at hh
              convert hh using 1
              funext N
              simp only [Finset.sum_sub_distrib, sub_div]
              ring

            filter_upwards [hfluct] with ω hω
            filter_upwards [hω, hmeanlimit] with x hx hm
            have ht := hx.add hm
            simp only [zero_add] at ht
            convert ht using 1
            funext N
            ring
          intro h hh
          have hlinh := hlinear h hh
          have hlinone := hlinear (fun _ => 1) (integrable_const 1)
          filter_upwards [hlinh, hlinone] with ω hω hωone
          filter_upwards [hω, hωone] with x hx hxone
          have hden : Tendsto (fun N => (∑ i ∈ Finset.range N, k x i (S i ω)) / a x N)
              atTop (𝓝 1) := by simpa using hxone
          have hquot := hx.div hden (by norm_num : (1 : ℝ) ≠ 0)
          simp only [div_one] at hquot
          apply hquot.congr'
          filter_upwards [hden.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)] with N hN
          have ha : a x N ≠ 0 := by
            intro ha
            simp only [ha, div_zero] at hN
            exact hN rfl
          change ((∑ i ∈ Finset.range N, k x i (S i ω) * h (S i ω).2) / a x N) /
            ((∑ i ∈ Finset.range N, k x i (S i ω)) / a x N) = _
          rw [div_div_div_cancel_right₀ ha]
          unfold KNN.weightedMean
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          dsimp only [wt]
          rw [recursiveWeight, if_pos (Finset.mem_range.mp hi)]
          change _ = k x i (S i ω) / (∑ j ∈ Finset.range N, k x j (S j ω)) * h (S i ω).2
          ring
        have hnormae : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            ∀ᶠ N in atTop, ∑ i ∈ Finset.range N,
              wt ω x N i = 1 := by
          have hconst := hregression (fun _ => 1) (integrable_const 1)
          filter_upwards [hconst] with ω hω
          filter_upwards [hω] with x hx
          have ht : Tendsto
              (fun N => ∑ i ∈ Finset.range N,
                wt ω x N i) atTop (𝓝 1) := by
            simpa [KNN.weightedMean] using hx
          have he := ht.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
          filter_upwards [he] with N hN
          apply hsum
          intro hzero
          have hsumzero : ∑ i ∈ Finset.range N,
              wt ω x N i = 0 := by
            simp [wt, recursiveWeight, hzero]
          rw [hsumzero] at hN
          norm_num at hN
        have hconvae : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), ∀ z ∈ Z,
            Tendsto
              (fun N => obj ω x N z)
              atTop (𝓝 (KNN.condCost μ c z x)) := by
          have hdconv : ∀ n, ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
              Tendsto
                (fun N => KNN.weightedCost c
                  (wt ω x) (fun i => (S i ω).2) N (d n).val)
                atTop (𝓝 (KNN.condCost μ c (d n).val x)) := by
            intro n
            exact hregression (c (d n).val) (h3.1 (d n).val (d n).property)
          filter_upwards [hys, hnormae, ae_all_iff.mpr hdconv] with ω hω hw hD
          filter_upwards [hw, hcondcont, ae_all_iff.mpr hD] with x hx hc hdC
          exact hpointall ω hω x hc hx hdC
        have hDconv : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), ∀ n m,
            Tendsto
              (fun N => KNN.weightedMeasure
                (wt ω x) (fun i => (S i ω).2) N (D n m))
              atTop (𝓝 ((μ.condKernel x) (D n m)).toReal) := by
          have hc := fun n m => hregression ((D n m).indicator (fun _ => 1)) (hDint n m)
          filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hc n))] with ω hω
          filter_upwards [hDnullcond, ae_all_iff.mpr (fun n => ae_all_iff.mpr (hω n))] with x hnull hx
          intro n m
          simpa only [KNN.weightedMeasure, integral_indicator₀ (hnull n m),
            integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one,
            measureReal_def, Measure.restrict_apply_univ, Pi.one_def] using hx n m
        have hopt := h3.2
        have hdata : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            ∃ K : Set (EuclideanSpace ℝ (Fin dz)), IsCompact K ∧ K ⊆ Z ∧
              (∃ zstar ∈ K, zstar ∈ KNN.optSet μ c Z x) ∧
              ContinuousOn (fun z => KNN.condCost μ c z x) K ∧
              TendstoUniformlyOn
                (fun N z => obj ω x N z)
                (fun z => KNN.condCost μ c z x) atTop K ∧
              ∀ᶠ N in atTop, ∀ z ∈ Z, z ∉ K → ∀ zstar ∈ K,
                zstar ∈ KNN.optSet μ c Z x →
                obj ω x N zstar <
                obj ω x N z := by
          filter_upwards [hys, hnormae, hconvae, hDconv] with ω hω hw hp hDC
          filter_upwards [hopt, hcondcont, hw, hp, hDC, hYcond, hintall, hXcond] with x hx hc hW hP hD hY hI hxX
          rcases h5.2.2 with hbounded | hcoercive
          · refine ⟨Z, Metric.isCompact_iff_isClosed_bounded.mpr ⟨h5.1, hbounded⟩,
              Set.Subset.rfl, ?_, ?_, ?_, ?_⟩
            · obtain ⟨z, hz⟩ := hx
              exact ⟨z, hz.1, hz⟩
            · exact hc
            · exact huniform ω hω x hc hW hP Z
                (Metric.isCompact_iff_isClosed_bounded.mpr ⟨h5.1, hbounded⟩) Set.Subset.rfl
            · exact Filter.Eventually.of_forall fun N z hz hnz => (hnz hz).elim
          · obtain ⟨hbelow, hcoerce⟩ := hcoercive
            obtain ⟨B, R0, hB⟩ := hbelow
            obtain ⟨E, hEYs, hEmeas, hEpos, hEcoerce⟩ := hcoerce x hxX
            obtain ⟨zstar, hzstar⟩ := hx
            let v := KNN.condCost μ c zstar x
            let p := ((μ.condKernel x) E).toReal
            have hp : 0 < p := ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ _)
            have hp2 : 0 < p / 2 := by positivity
            obtain ⟨m, hm⟩ := exists_nat_gt (max B ((v + 3 - B) / (p / 2) + B))
            have hmB : B ≤ (m : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hm).le
            have hbig : v + 3 < B + ((m : ℝ) - B) * (p / 2) := by
              have hh : (v + 3 - B) / (p / 2) < (m : ℝ) - B := by
                have := lt_of_le_of_lt (le_max_right _ _) hm
                linarith
              have hh' := (div_lt_iff₀ hp2).mp hh
              linarith
            obtain ⟨Rm, hRm⟩ := hEcoerce (m : ℝ)
            obtain ⟨n, hn⟩ := exists_nat_gt Rm
            have hED : E ⊆ D n m := by
              intro y hy k hk
              exact hRm (d k).val (d k).property (le_trans hn.le hk) y hy
            have hpD : p ≤ ((μ.condKernel x) (D n m)).toReal :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hED)
            have hmass : ∀ᶠ N in atTop, p / 2 < KNN.weightedMeasure
                (wt ω x) (fun i => (S i ω).2) N (D n m) :=
              (hD n m).eventually (lt_mem_nhds (by linarith))
            let R := max (max R0 ((n : ℝ) + 1)) ‖zstar‖
            let K := Z ∩ Metric.closedBall 0 R
            have hK : IsCompact K := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin dz)) R).inter_left h5.1
            have hKZ : K ⊆ Z := Set.inter_subset_left
            have hzK : zstar ∈ K := by
              exact ⟨hzstar.1, by simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_right _ ‖zstar‖⟩
            have hu := huniform ω hω x hc hW hP K hK hKZ
            refine ⟨K, hK, hKZ, ⟨zstar, hzK, hzstar⟩, hc.mono hKZ, hu, ?_⟩
            have herror := Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one
            filter_upwards [hmass, hW, herror] with N hmassN hWN herrorN
            intro z hz hznot zstar' hzstar'K hzstar'opt
            have hR : R < ‖z‖ := by
              have hout : z ∉ Metric.closedBall 0 R := fun h => hznot ⟨hz, h⟩
              simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hout
            have hR0 : R0 ≤ ‖z‖ :=
              (le_trans (le_max_left R0 ((n : ℝ) + 1)) (le_max_left _ _)).trans hR.le
            have hnz : (n : ℝ) + 1 ≤ ‖z‖ :=
              (le_trans (le_max_right R0 ((n : ℝ) + 1)) (le_max_left _ _)).trans hR.le
            let w := wt ω x
            have hlower : B + ((m : ℝ) - B) * KNN.weightedMeasure w
                (fun i => (S i ω).2) N (D n m) ≤
                KNN.weightedCost c w (fun i => (S i ω).2) N z := by
              have hi : ∀ i ∈ Finset.range N,
                  w N i * (B + ((m : ℝ) - B) * (D n m).indicator (fun _ => (1 : ℝ)) (S i ω).2) ≤
                  w N i * c z (S i ω).2 := by
                intro i hi
                apply mul_le_mul_of_nonneg_left _ (hweight _ _ _ _)
                by_cases hyD : (S i ω).2 ∈ D n m
                · simp only [Set.indicator_of_mem hyD, mul_one]
                  have hh := hDbound n m (S i ω).2 (hω i) hyD z hz hnz
                  linarith
                · simp only [Set.indicator_of_notMem hyD, mul_zero, add_zero]
                  exact hB z hz hR0 (S i ω).2 (hω i)
              have hsumle := Finset.sum_le_sum hi
              have heq : (∑ i ∈ Finset.range N,
                  w N i * (B + ((m : ℝ) - B) * (D n m).indicator (fun _ => (1 : ℝ)) (S i ω).2)) =
                  B + ((m : ℝ) - B) * KNN.weightedMeasure w
                    (fun i => (S i ω).2) N (D n m) := by
                simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
                unfold KNN.weightedMeasure KNN.weightedMean
                rw [hWN, one_mul, Finset.mul_sum]
                congr 1
                apply Finset.sum_congr rfl
                intro i hi
                simp only [Pi.one_def]
                ring
              rw [heq] at hsumle
              exact hsumle
            have htail : v + 3 < KNN.weightedCost c w (fun i => (S i ω).2) N z := by
              have hmul := mul_le_mul_of_nonneg_left hmassN.le (sub_nonneg.mpr hmB)
              linarith
            have hvaleq : KNN.condCost μ c zstar' x = v :=
              le_antisymm (hzstar'opt.2 zstar hzstar.1) (hzstar.2 zstar' hzstar'opt.1)
            have hnear := herrorN zstar' hzstar'K
            rw [Real.dist_eq, hvaleq] at hnear
            have hupper := (abs_lt.mp hnear).1
            change _ < KNN.weightedCost c w (fun i => (S i ω).2) N z
            linarith
        have hboth : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
            (KNN.optSet μ c Z x).Nonempty ∧
            (∀ᶠ N in atTop, (prescription (.recursive) C δ c Z S N ω x).Nonempty) ∧
            ∀ zN : ℕ → EuclideanSpace ℝ (Fin dz),
              (∀ᶠ N in atTop, zN N ∈ prescription (.recursive) C δ c Z S N ω x) →
              (∀ zstar ∈ KNN.optSet μ c Z x,
                Tendsto (fun N => KNN.condCost μ c (zN N) x) atTop
                  (𝓝 (KNN.condCost μ c zstar x))) ∧
              Tendsto (fun N => Metric.infDist (zN N) (KNN.optSet μ c Z x))
                atTop (𝓝 0) := by
          filter_upwards [hys, hdata] with ω hω hD
          filter_upwards [hD] with x hx
          exact hpathwise ω hω x hx
        constructor
        · filter_upwards [hboth] with ω hω
          filter_upwards [hω] with x hx
          exact ⟨hx.1, hx.2.1, fun zN hzN => (hx.2.2 zN hzN).1⟩
        · filter_upwards [hboth] with ω hω
          filter_upwards [hω] with x hx
          exact ⟨hx.1, hx.2.1, fun zN hzN => (hx.2.2 zN hzN).2⟩
