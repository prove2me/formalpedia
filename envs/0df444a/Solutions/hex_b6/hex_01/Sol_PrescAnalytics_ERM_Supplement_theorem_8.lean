-- Prove2me | solution 1 for PrescAnalytics.ERM.Supplement.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:14.774888+00:00
-- url     : https://prove2.me/submissions/4a3cd6ae-3e9e-46c9-85db-5423577e48bc

import Mathlib
import Definitions.hex_c6.hex_55.Def_PrescAnalytics_ERM_Supplement_Prescription
import Definitions.hex_b2.hex_f7.Def_PrescAnalytics_ERM_Supplement_Mixing

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

open PrescAnalytics
open PrescAnalytics.ERM
open PrescAnalytics.ERM.Supplement

/-- Theorem 8, arXiv:1402.5481v4; both alternatives of Assumption 5 retained. -/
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
    (K : KernelKind) (hdensity : (∃ f : EuclideanSpace ℝ (Fin dx) → ℝ,
      Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      μ.map Prod.fst = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      ContDiffOn ℝ 2 f (μ.map Prod.fst).support ∧
      ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ (μ.map Prod.fst).support, a ≤ f x ∧ f x ≤ b))
    (hcost : ((∀ z ∈ Z, ∃ g : ℝ, ∀ y ∈ Ys, |c z y| ≤ g) ∧
      ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin dz) × EuclideanSpace ℝ (Fin dy) => c p.1 p.2)
        (Z ×ˢ Ys)))
    (hindep : iIndepFun S P)
    (hbandwidth : δ < 1 / (dx : ℝ)) :
    OptimalAndConsistent P μ c Z (prescription (.local K) C δ c Z S) := by
      classical
      have lemA : ∀ (Z D : Set (EuclideanSpace ℝ (Fin dz))) (hZ : IsClosed Z)
       (hDZ : D ⊆ Z) (hZD : Z ⊆ closure D)
       (fn : ℕ → EuclideanSpace ℝ (Fin dz) → ℝ) (F : EuclideanSpace ℝ (Fin dz) → ℝ)
       (H1 : ∀ z ∈ Z, ∀ ε > 0, ∃ δ > 0, ∀ z' ∈ Z, ‖z - z'‖ ≤ δ → |F z - F z'| ≤ ε)
       (H1' : ∀ z ∈ Z, ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in atTop, ∀ z' ∈ Z, ‖z - z'‖ ≤ δ → |fn N z - fn N z'| ≤ ε)
       (H2 : ∀ᶠ N in atTop, ContinuousOn (fn N) Z)
       (H3 : ∀ z ∈ D, Tendsto (fun N => fn N z) atTop (𝓝 (F z)))
       (H4 : ∀ v : ℝ, ∃ R : ℝ, ∀ᶠ N in atTop, ∀ z ∈ Z, R ≤ ‖z‖ → v ≤ fn N z)
       (O : Set (EuclideanSpace ℝ (Fin dz))) (hO : O = {z | z ∈ Z ∧ ∀ z' ∈ Z, F z ≤ F z'})
       (hne : O.Nonempty),

       (∀ᶠ N in atTop, {z | z ∈ Z ∧ ∀ z' ∈ Z, fn N z ≤ fn N z'}.Nonempty) ∧
       ∀ zN : ℕ → EuclideanSpace ℝ (Fin dz), (∀ᶠ N in atTop, zN N ∈ {z | z ∈ Z ∧ ∀ z' ∈ Z, fn N z ≤ fn N z'}) →
         (∀ zs ∈ O, Tendsto (fun N => F (zN N)) atTop (𝓝 (F zs))) ∧
         Tendsto (fun N => Metric.infDist (zN N) O) atTop (𝓝 0) := by
        intro Z D hZ hDZ hZD fn F H1 H1' H2 H3 H4 O hO hne
        clear hdensity hcost h3 h4 h5 hXs hYs hS_law hS_meas hindep hbandwidth
        have cF : ContinuousOn F Z := by
          intro z hz
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ, hδ, h⟩ := H1 z hz (ε/2) (by positivity)
          refine ⟨δ, hδ, fun {z'} hz' hd => ?_⟩
          have := h z' hz' (by rw [← dist_eq_norm, dist_comm]; exact hd.le)
          rw [Real.dist_eq, abs_sub_comm]; linarith only [this, hε]
        have P1 : ∀ z ∈ Z, Tendsto (fun N => fn N z) atTop (𝓝 (F z)) := by
          intro z hz
          rw [Metric.tendsto_atTop']
          intro ε hε
          obtain ⟨δ, hδ, h⟩ := H1 z hz (ε/4) (by positivity)
          obtain ⟨δ', hδ', h'⟩ := H1' z hz (ε/4) (by positivity)
          obtain ⟨d, hd, hdd⟩ := Metric.mem_closure_iff.1 (hZD hz) (min δ δ') (by positivity)
          have e1 := h d (hDZ hd) (by rw [← dist_eq_norm]; exact hdd.le.trans (min_le_left _ _))
          have e3 := (Metric.tendsto_nhds.1 (H3 d hd) (ε/4) (by positivity))
          have : ∀ᶠ N in atTop, dist (fn N z) (F z) < ε := by
            filter_upwards [h', e3] with N h1 h3
            have e2 := h1 d (hDZ hd) (by rw [← dist_eq_norm]; exact hdd.le.trans (min_le_right _ _))
            rw [Real.dist_eq] at h3 ⊢
            have t := abs_sub_le (fn N z) (fn N d) (F z)
            have t2 := abs_sub_le (fn N d) (F d) (F z)
            rw [abs_sub_comm (F d) (F z)] at t2
            linarith only [t, t2, e1, e2, h3, hε]
          obtain ⟨N0, hN0⟩ := eventually_atTop.1 this
          exact ⟨N0, fun n hn => hN0 n hn.le⟩
        have P2 : ∀ R : ℝ, TendstoUniformlyOn fn F atTop (Z ∩ Metric.closedBall 0 R) := by
          intro R
          have hc : IsCompact (Z ∩ Metric.closedBall 0 R) := (isCompact_closedBall _ _).inter_left hZ
          rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc]
          rw [Metric.tendstoLocallyUniformlyOn_iff]
          intro ε hε z hz
          obtain ⟨δ, hδ, h⟩ := H1 z hz.1 (ε/4) (by positivity)
          obtain ⟨δ', hδ', h'⟩ := H1' z hz.1 (ε/4) (by positivity)
          refine ⟨(Z ∩ Metric.closedBall 0 R) ∩ Metric.ball z (min δ δ'), inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity))), ?_⟩
          have e3 := (Metric.tendsto_nhds.1 (P1 z hz.1) (ε/4) (by positivity))
          filter_upwards [h', e3] with N h1 h3 y hy
          have hyy : ‖z - y‖ < min δ δ' := by rw [← dist_eq_norm, dist_comm]; exact hy.2
          have e1 := h y hy.1.1 (hyy.le.trans (min_le_left _ _))
          have e2 := h1 y hy.1.1 (hyy.le.trans (min_le_right _ _))
          rw [Real.dist_eq] at h3 ⊢
          have t := abs_sub_le (F y) (F z) (fn N y)
          have t2 := abs_sub_le (F z) (fn N z) (fn N y)
          rw [abs_sub_comm (F y) (F z)] at t
          rw [abs_sub_comm (F z) (fn N z)] at t2
          linarith only [t, t2, e1, e2, h3, hε]
        obtain ⟨z0, hz0⟩ := hne
        have hz0' := hz0
        rw [hO] at hz0'
        obtain ⟨hz0Z, hz0m⟩ := hz0'
        obtain ⟨R0, hR0⟩ := H4 (F z0 + 1)
        set R := max R0 ‖z0‖ with hR
        set KK := Z ∩ Metric.closedBall 0 R with hKK
        have hc : IsCompact KK := (isCompact_closedBall _ _).inter_left hZ
        have hz0K : z0 ∈ KK := ⟨hz0Z, by simp [hR]⟩
        have hlt : ∀ᶠ N in atTop, fn N z0 < F z0 + 1 :=
          (P1 z0 hz0Z).eventually_lt_const (lt_add_one _)
        have hout : ∀ᶠ N in atTop, ∀ z ∈ Z, z ∉ KK → fn N z0 < fn N z := by
          filter_upwards [hlt, hR0] with N h1 h2 z hz hzK
          have : R0 ≤ ‖z‖ := by
            by_contra hcon
            apply hzK
            refine ⟨hz, ?_⟩
            simp only [mem_closedBall_zero_iff, hR]
            exact le_max_of_le_left (not_le.1 hcon).le
          linarith only [h1, h2 z hz this]
        refine ⟨?_, ?_⟩
        · filter_upwards [hout, H2] with N h1 h2
          obtain ⟨zm, hzm, hmin⟩ := hc.exists_isMinOn ⟨z0, hz0K⟩ (h2.mono Set.inter_subset_left)
          refine ⟨zm, hzm.1, fun z' hz' => ?_⟩
          by_cases hz'K : z' ∈ KK
          · exact hmin hz'K
          · exact (hmin hz0K).trans (h1 z' hz' hz'K).le
        · intro zN hzN
          have hin : ∀ᶠ N in atTop, zN N ∈ KK := by
            filter_upwards [hout, hzN] with N h1 h2
            by_contra hcon
            have a1 := h1 _ h2.1 hcon
            have a2 := h2.2 z0 hz0Z
            linarith only [a1, a2]
          have hopt : Tendsto (fun N => F (zN N)) atTop (𝓝 (F z0)) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            have u1 := Metric.tendstoUniformlyOn_iff.1 (P2 R) (ε/2) (by positivity)
            filter_upwards [hin, hzN, u1] with N h1 h2 h3
            have a1 := h3 _ h1
            have a2 := h3 _ hz0K
            have a3 := h2.2 z0 hz0Z
            have a4 := hz0m _ h2.1
            rw [Real.dist_eq] at a1 a2 ⊢
            rw [abs_lt] at a1 a2 ⊢
            constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3, a4, hε]
          refine ⟨fun zs hzs => ?_, ?_⟩
          · have : F zs = F z0 := by
              rw [hO] at hzs
              exact le_antisymm (hzs.2 _ hz0Z) (hz0m _ hzs.1)
            rw [this]; exact hopt
          · rw [Metric.tendsto_nhds]
            intro ε hε
            by_contra hcon
            rw [not_eventually] at hcon
            have hcon2 := hcon.and_eventually hin
            obtain ⟨φ, hφ, hφ2⟩ := extraction_of_frequently_atTop hcon2
            obtain ⟨zl, hzl, ψ, hψ, hlim⟩ := hc.tendsto_subseq (x := fun n => zN (φ n)) (fun n => (hφ2 n).2)
            have t1 : Tendsto (fun n => F (zN (φ (ψ n)))) atTop (𝓝 (F z0)) :=
              hopt.comp ((hφ.comp hψ).tendsto_atTop)
            have t2 : Tendsto (fun n => F (zN (φ (ψ n)))) atTop (𝓝 (F zl)) := by
              have := (cF zl hzl.1).tendsto
              refine this.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hφ2 (ψ n)).2.1⟩)
            have heq := tendsto_nhds_unique t1 t2
            have hzlO : zl ∈ O := by
              rw [hO]
              refine ⟨hzl.1, fun z' hz' => ?_⟩
              rw [← heq]; exact hz0m z' hz'
            obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hlim ε hε).exists
            apply (hφ2 (ψ n)).1
            rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
            exact (Metric.infDist_le_dist_of_mem hzlO).trans_lt hn
      obtain ⟨f, hfm, hf0, hfμ, -, -⟩ := id hdensity
      have L : ∀ φ : EuclideanSpace ℝ (Fin dx) → ℝ, Measurable φ → (∀ u, |φ u| ≤ 1) → (∀ u, 1 < ‖u‖ → φ u = 0) →
          ∀ g : EuclideanSpace ℝ (Fin dy) → ℝ, Measurable g → ∀ G : ℝ, (∀ y, |g y| ≤ G) →
          ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst), Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N,
            φ ((bandwidth C δ N)⁻¹ • ((S i ω).1 - x)) * g (S i ω).2) / (N * (bandwidth C δ N)^dx)) atTop
            (𝓝 (f x * (∫ y, g y ∂(μ.condKernel x)) * ∫ u, φ u)) := by
        intro φ hφ hφ1 hφ0 g hg G hG
        clear lemA hdensity hcost h3 h4 h5 hXs hYs
        clear c Z Xs Ys K
        have lemB1 : ∀ {T : Type} [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
            (S : ℕ → Ω → T) (hS_meas : ∀ i, Measurable (S i)) (hS_law : ∀ i, P.map (S i) = μ)
            (hindep : iIndepFun S P)
            (ψ : ℕ → T → ℝ) (hψ : ∀ N, Measurable (ψ N)) (B : ℝ)
            (hB : 0 < B) (hψB : ∀ N p, |ψ N p| ≤ B)
            (v : ℕ → ℝ) (hv : ∀ᶠ N in atTop, 0 < v N) (A : ℝ) (hA : 0 < A)
            (hvar : ∀ᶠ N in atTop, ∫ p, (ψ N p)^2 ∂μ ≤ A * v N)
            (hsum : ∀ a > 0, Summable (fun N : ℕ => Real.exp (- a * (N * v N)))),
            ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, ψ N (S i ω) - N * ∫ p, ψ N p ∂μ) / (N * v N))
              atTop (𝓝 0) := by
          intro T _ μ _ S hS_meas hS_law hindep ψ hψ B hB hψB v hv A hA hvar hsum
          have mgfb : ∀ N, ∀ l : ℝ, |l| ≤ 1 / B → ∫ p, Real.exp (l * ψ N p) ∂μ ≤
              Real.exp (l * ∫ p, ψ N p ∂μ + l^2 * ∫ p, (ψ N p)^2 ∂μ) := by
            intro N l hl
            have i1 : Integrable (ψ N) μ := Integrable.of_bound (hψ N).aestronglyMeasurable B
              (Eventually.of_forall fun p => by simpa using hψB N p)
            have i2 : Integrable (fun p => (ψ N p)^2) μ := Integrable.of_bound ((hψ N).pow_const 2).aestronglyMeasurable (B^2)
              (Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hψB N p) 2)
            have hlB : ∀ p, |l * ψ N p| ≤ 1 := by
              intro p
              rw [abs_mul]
              calc |l| * |ψ N p| ≤ (1/B) * B := mul_le_mul hl (hψB N p) (abs_nonneg _) (by positivity)
                _ = 1 := by field_simp
            have i3 : Integrable (fun p => Real.exp (l * ψ N p)) μ :=
              Integrable.of_bound (by have := hψ N; fun_prop) (Real.exp 1)
                (Eventually.of_forall fun p => by
                  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
                  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hlB p)))
            calc ∫ p, Real.exp (l * ψ N p) ∂μ ≤ ∫ p, (1 + l * ψ N p + l^2 * (ψ N p)^2) ∂μ := by
                  apply integral_mono i3
                  · exact ((integrable_const 1).add (i1.const_mul l)).add (i2.const_mul (l^2))
                  · intro p
                    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hlB p))).2
                    simp only
                    rw [mul_pow] at this
                    linarith only [this]
              _ = 1 + l * ∫ p, ψ N p ∂μ + l^2 * ∫ p, (ψ N p)^2 ∂μ := by
                  have j1 : Integrable (fun p => 1 + l * ψ N p) μ := (integrable_const 1).add (i1.const_mul l)
                  have j2 : Integrable (fun p => l * ψ N p) μ := i1.const_mul l
                  rw [integral_add j1 (i2.const_mul (l^2)),
                    integral_add (integrable_const 1) j2, integral_const_mul, integral_const_mul]
                  simp
              _ ≤ _ := by
                  have := Real.add_one_le_exp (l * ∫ p, ψ N p ∂μ + l^2 * ∫ p, (ψ N p)^2 ∂μ)
                  linarith
          have cher : ∀ N, 0 < v N → (∫ p, (ψ N p)^2 ∂μ ≤ A * v N) → ∀ l : ℝ, |l| ≤ 1 / B → ∀ t : ℝ,
              P {ω | t ≤ l * (∑ i ∈ Finset.range N, ψ N (S i ω) - N * ∫ p, ψ N p ∂μ)} ≤
                ENNReal.ofReal (Real.exp (-t + l^2 * A * (N * v N))) := by
            intro N hvN hvarN l hl t
            have hind : iIndepFun (fun i ω => ψ N (S i ω)) P :=
              hindep.comp (fun _ => ψ N) (fun _ => hψ N)
            have hm : ∀ i, Measurable (fun ω => ψ N (S i ω)) := fun i => (hψ N).comp (hS_meas i)
            have hmgf : mgf (∑ i ∈ Finset.range N, fun ω => ψ N (S i ω)) P l ≤
               Real.exp (N * (l * ∫ p, ψ N p ∂μ + l^2 * ∫ p, (ψ N p)^2 ∂μ)) := by
              rw [hind.mgf_sum hm]
              have : ∀ i ∈ Finset.range N, mgf (fun ω => ψ N (S i ω)) P l ≤
                 Real.exp (l * ∫ p, ψ N p ∂μ + l^2 * ∫ p, (ψ N p)^2 ∂μ) := by
                intro i _
                refine le_trans (le_of_eq ?_) (mgfb N l hl)
                rw [mgf, ← hS_law i, integral_map (hS_meas i).aemeasurable]
                have := hψ N
                fun_prop
              refine (Finset.prod_le_prod (fun i _ => mgf_nonneg) this).trans ?_
              rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
            set X : Ω → ℝ := ∑ i ∈ Finset.range N, fun ω => ψ N (S i ω) with hX
            have hXm : Measurable X := by
              have : X = fun ω => ∑ i ∈ Finset.range N, ψ N (S i ω) := by
                funext ω; simp [hX]
              rw [this]; exact Finset.measurable_sum _ (fun i _ => hm i)
            have hXb : ∀ ω, |X ω| ≤ N * B := by
              intro ω
              rw [hX, Finset.sum_apply]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine (Finset.sum_le_sum (fun i _ => hψB N (S i ω))).trans ?_
              simp
            have hint : Integrable (fun ω => Real.exp (1 * (l * X ω))) P := by
              refine Integrable.of_bound (by fun_prop) (Real.exp (|l| * (N * B))) (Eventually.of_forall fun ω => ?_)
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
              apply Real.exp_le_exp.2
              refine (le_abs_self _).trans ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hXb ω) (abs_nonneg _)
            have h1 := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => l * X ω) (t := 1)
              (t + l * (N * ∫ p, ψ N p ∂μ)) zero_le_one hint
            have e1 : mgf (fun ω => l * X ω) P 1 = mgf X P l := by
              simp [mgf]
            rw [e1] at h1
            have h2 : P.real {ω | t + l * (N * ∫ p, ψ N p ∂μ) ≤ l * X ω} ≤ Real.exp (-t + l^2 * A * (N * v N)) := by
              refine h1.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_)
              rw [← Real.exp_add]
              apply Real.exp_le_exp.2
              have : (N:ℝ) * l^2 * ∫ p, (ψ N p)^2 ∂μ ≤ N * l^2 * (A * v N) :=
                mul_le_mul_of_nonneg_left hvarN (by positivity)
              linear_combination this
            have e2 : {ω | t ≤ l * (∑ i ∈ Finset.range N, ψ N (S i ω) - N * ∫ p, ψ N p ∂μ)} =
                {ω | t + l * (N * ∫ p, ψ N p ∂μ) ≤ l * X ω} := by
              ext ω
              simp only [Set.mem_setOf_eq, hX, Finset.sum_apply]
              constructor <;> intro h <;> linarith
            rw [e2, ← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal h2
          have key : ∀ ε > 0, ∀ σ : ℝ, |σ| = 1 → ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, 
              σ * (∑ i ∈ Finset.range N, ψ N (S i ω) - N * ∫ p, ψ N p ∂μ) < ε * (N * v N) := by
            intro ε hε σ hσ
            set l := min (1/B) (ε / (2 * A)) with hl
            have hl0 : 0 < l := by positivity
            have hl1 : l ≤ 1 / B := min_le_left _ _
            have hl2 : l * (2 * A) ≤ ε := by
              have : l ≤ ε / (2*A) := min_le_right _ _
              rwa [le_div_iff₀ (by positivity)] at this
            obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hv.and hvar)
            have hs := hsum (l * ε / 2) (by positivity)
            let s : ℕ → Set Ω := fun N => if N0 ≤ N then {ω | l * ε * (N * v N) ≤ (l * σ) * (∑ i ∈ Finset.range N, ψ N (S i ω) - N * ∫ p, ψ N p ∂μ)} else ∅
            have hsb : ∀ N, P (s N) ≤ ENNReal.ofReal (Real.exp (- (l * ε / 2) * (N * v N))) := by
              intro N
              by_cases hN : N0 ≤ N
              · simp only [s, if_pos hN]
                have hvv := (hN0 N hN)
                refine (cher N hvv.1 hvv.2 (l * σ) (by rw [abs_mul, hσ, abs_of_pos hl0, mul_one]; exact hl1) _).trans ?_
                apply ENNReal.ofReal_le_ofReal
                apply Real.exp_le_exp.2
                have hσ2 : σ^2 = 1 := by rw [← sq_abs, hσ]; norm_num
                have : 0 ≤ l * (N * v N) := by have := hvv.1; positivity
                rw [mul_pow, hσ2]
                have h5 := mul_le_mul_of_nonneg_right hl2 this
                linear_combination (1/2 : ℝ) * h5
              · simp [s, if_neg hN]
            have hfin : (∑' N, P (s N)) ≠ ∞ := by
              refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsb)
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs]
              exact ENNReal.ofReal_ne_top
            filter_upwards [ae_eventually_notMem hfin] with ω hω
            filter_upwards [hω, eventually_ge_atTop N0] with N h1 h2
            simp only [s, if_pos h2, Set.mem_setOf_eq, not_le] at h1
            have : l * (σ * (∑ i ∈ Finset.range N, ψ N (S i ω) - N * ∫ p, ψ N p ∂μ)) < l * (ε * (N * v N)) := by
              linarith
            exact lt_of_mul_lt_mul_left this hl0.le
          have key2 : ∀ᵐ ω ∂P, ∀ k : ℕ, (∀ᶠ N : ℕ in atTop, 
              1 * (∑ i ∈ Finset.range N, ψ N (S i ω) - N * ∫ p, ψ N p ∂μ) < (1/((k:ℝ)+1)) * (N * v N)) ∧ 
              (∀ᶠ N : ℕ in atTop, 
              (-1) * (∑ i ∈ Finset.range N, ψ N (S i ω) - N * ∫ p, ψ N p ∂μ) < (1/((k:ℝ)+1)) * (N * v N)) := by
            rw [ae_all_iff]
            intro k
            exact (key _ (by positivity) 1 (by simp)).and (key _ (by positivity) (-1) (by simp))
          filter_upwards [key2] with ω hω
          rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          filter_upwards [(hω k).1, (hω k).2, hv, eventually_gt_atTop 0] with N h1 h2 h3 h4
          have hp : 0 < (N:ℝ) * v N := by positivity
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
          refine lt_trans ?_ (mul_lt_mul_of_pos_right hk hp)
          rw [abs_lt]
          constructor <;> linarith
        have lemB2 : ∀ (f : EuclideanSpace ℝ (Fin dx) → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
            (hfμ : μ.map Prod.fst = volume.withDensity (fun x => ENNReal.ofReal (f x)))
            (φ : EuclideanSpace ℝ (Fin dx) → ℝ) (hφ : Measurable φ) (hφ1 : ∀ u, |φ u| ≤ 1) (hφ0 : ∀ u, 1 < ‖u‖ → φ u = 0)
            (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg : Measurable g) (G : ℝ) (hgG : ∀ y, |g y| ≤ G)
            (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝[>] 0)),
            ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin dx))),
              Tendsto (fun N => (∫ p, φ ((h N)⁻¹ • (p.1 - x)) * g p.2 ∂μ) / (h N)^dx) atTop
                (𝓝 (f x * (∫ y, g y ∂(μ.condKernel x)) * ∫ u, φ u)) := by
          intro f hf hf0 hfμ φ hφ hφ1 hφ0 g hg G hgG h hh
          clear lemB1
          set m : EuclideanSpace ℝ (Fin dx) → ℝ := fun x => ∫ y, g y ∂(μ.condKernel x) with hm
          have hmm : Measurable m := by
            have : StronglyMeasurable (fun x => ∫ y, g y ∂(μ.condKernel x)) :=
              MeasureTheory.StronglyMeasurable.integral_kernel hg.stronglyMeasurable
            exact this.measurable
          have hmG : ∀ x, |m x| ≤ G := by
            intro x
            have := norm_integral_le_of_norm_le_const (μ := μ.condKernel x) (f := g) (C := G)
              (Eventually.of_forall fun y => by simpa using hgG y)
            simpa using this
          have hfi : Integrable f volume := by
            refine ⟨hf.aestronglyMeasurable, ?_⟩
            rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)]
            have h1 : (μ.map Prod.fst) Set.univ = 1 := by
              rw [Measure.map_apply measurable_fst MeasurableSet.univ]; simp
            rw [hfμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
            rw [h1]; exact ENNReal.one_lt_top
          have hFi : Integrable (fun x => f x * m x) volume :=
            hfi.mul_bdd (c := G) hmm.aestronglyMeasurable (Eventually.of_forall fun x => by simpa using hmG x)
          have hφi : Integrable φ volume := by
            have : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin dx)) 1).indicator (fun _ => (1:ℝ))) volume := by
              refine (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 ?_
              refine integrableOn_const ?_
              exact (isCompact_closedBall _ _).measure_lt_top.ne
            refine this.mono' hφ.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
            by_cases hu : ‖u‖ ≤ 1
            · rw [Set.indicator_of_mem (by simpa using hu)]; simpa using hφ1 u
            · rw [hφ0 u (not_le.1 hu), norm_zero]
              exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
          have hE : ∀ N x, ∫ p, φ ((h N)⁻¹ • (p.1 - x)) * g p.2 ∂μ = ∫ u, φ ((h N)⁻¹ • (u - x)) * (f u * m u) := by
            intro N x
            have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => φ ((h N)⁻¹ • (p.1 - x)) * g p.2) := by
              fun_prop
            have hint : Integrable (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => φ ((h N)⁻¹ • (p.1 - x)) * g p.2) μ := by
              refine Integrable.of_bound hmeas.aestronglyMeasurable (1 * G) (Eventually.of_forall fun p => ?_)
              rw [norm_mul]
              exact mul_le_mul (hφ1 _) (hgG _) (norm_nonneg _) zero_le_one
            have hdis := μ.disintegrate μ.condKernel
            have hint2 := hint
            rw [← hdis] at hint2
            conv_lhs => rw [← hdis]
            rw [Measure.integral_compProd hint2]
            simp only [integral_const_mul]
            have e1 : μ.fst = volume.withDensity (fun x => ENNReal.ofReal (f x)) := hfμ
            rw [e1, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
            refine integral_congr_ae (Eventually.of_forall fun u => ?_)
            simp only [ENNReal.toReal_ofReal (hf0 u), smul_eq_mul, hm]
            ring
          have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure (EuclideanSpace ℝ (Fin dx)))) hFi.locallyIntegrable 1
          filter_upwards [hleb] with x hx
          have hav := hx (fun _ : ℕ => x) h hh (by
            filter_upwards [hh.eventually self_mem_nhdsWithin] with N hN
            simp only [one_mul]
            exact Metric.mem_closedBall_self (le_of_lt hN))
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hb := hav.mul_const (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin dx)) 1))
          rw [zero_mul] at hb
          refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
          filter_upwards [hh.eventually self_mem_nhdsWithin] with N hN
          have hN' : 0 < h N := hN
          have hpd : 0 < (h N)^dx := pow_pos hN' _
          have hI1 : ∫ u, φ ((h N)⁻¹ • (u - x)) = (h N)^dx * ∫ u, φ u := by
            rw [integral_sub_right_eq_self (fun u => φ ((h N)⁻¹ • u)) x]
            rw [Measure.integral_comp_inv_smul_of_nonneg _ _ hN'.le]
            simp
          have hφs : Integrable (fun u => φ ((h N)⁻¹ • (u - x))) volume := by
            have := (hφi.comp_smul (R := (h N)⁻¹) (inv_ne_zero hN'.ne')).comp_sub_right x
            exact this
          have hφF : Integrable (fun u => φ ((h N)⁻¹ • (u - x)) * (f u * m u)) volume := by
            have := hFi.bdd_mul (c := 1) (f := fun u => φ ((h N)⁻¹ • (u - x))) hφs.aestronglyMeasurable (Eventually.of_forall fun u => hφ1 _)
            exact this
          have hdiff : (∫ u, φ ((h N)⁻¹ • (u - x)) * (f u * m u)) / (h N)^dx - f x * m x * ∫ u, φ u =
              (∫ u, φ ((h N)⁻¹ • (u - x)) * (f u * m u - f x * m x)) / (h N)^dx := by
            simp only [mul_sub]
            rw [integral_sub hφF (hφs.mul_const _), integral_mul_const, hI1]
            field_simp
          rw [hE, hdiff, norm_div, Real.norm_of_nonneg hpd.le, div_le_iff₀ hpd]
          have hball : volume.real (Metric.closedBall x (h N)) = (h N)^dx * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin dx)) 1) := by
            have := Measure.addHaar_real_closedBall (volume : Measure (EuclideanSpace ℝ (Fin dx))) x hN'.le
            simpa using this
          have hdi : IntegrableOn (fun u => ‖f u * m u - f x * m x‖) (Metric.closedBall x (h N)) volume := by
            refine Integrable.norm ?_
            exact hFi.integrableOn.sub (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
          calc ‖∫ u, φ ((h N)⁻¹ • (u - x)) * (f u * m u - f x * m x)‖ 
              ≤ ∫ u, (Metric.closedBall x (h N)).indicator (fun u => ‖f u * m u - f x * m x‖) u := by
                refine norm_integral_le_of_norm_le ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 hdi) (Eventually.of_forall fun u => ?_)
                by_cases hu : u ∈ Metric.closedBall x (h N)
                · rw [Set.indicator_of_mem hu, norm_mul]
                  exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 _)
                · rw [Set.indicator_of_notMem hu, hφ0, zero_mul, norm_zero]
                  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hu
                  rw [norm_smul, norm_inv, Real.norm_of_nonneg hN'.le, ← div_eq_inv_mul, lt_div_iff₀ hN', one_mul]
                  exact hu
            _ = ∫ u in Metric.closedBall x (h N), ‖f u * m u - f x * m x‖ := 
                integral_indicator Metric.isClosed_closedBall.measurableSet
            _ = (⨍ u in Metric.closedBall x (h N), ‖f u * m u - f x * m x‖) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin dx)) 1) * (h N)^dx := by
                rw [setAverage_eq, hball, smul_eq_mul]
                have : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin dx)) 1) ≠ 0 := by
                  apply ne_of_gt
                  exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
                field_simp
        have lemB3 : ∀ (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) (hbw : δ < 1 / (dx:ℝ)) (h : ℕ → ℝ)
            (hhdef : ∀ N : ℕ, h N = C * (N:ℝ)^(-δ))
            (f : EuclideanSpace ℝ (Fin dx) → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
            (hfμ : μ.map Prod.fst = volume.withDensity (fun x => ENNReal.ofReal (f x)))
            (φ : EuclideanSpace ℝ (Fin dx) → ℝ) (hφ : Measurable φ) (hφ1 : ∀ u, |φ u| ≤ 1) (hφ0 : ∀ u, 1 < ‖u‖ → φ u = 0)
            (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg : Measurable g) (G : ℝ) (hgG : ∀ y, |g y| ≤ G),
            ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
              Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, φ ((h N)⁻¹ • ((S i ω).1 - x)) * g (S i ω).2) /
                (N * (h N)^dx)) atTop (𝓝 (f x * (∫ y, g y ∂(μ.condKernel x)) * ∫ u, φ u)) := by
          intro C δ hC hδ hbw h hhdef f hf hf0 hfμ φ hφ hφ1 hφ0 g hg G hgG
          have hdx' : (0:ℝ) < dx := by exact_mod_cast hdx
          have hpos : ∀ N : ℕ, 0 < N → 0 < h N := by
            intro N hN
            rw [hhdef]
            have : (0:ℝ) < N := by exact_mod_cast hN
            positivity
          have hh : Tendsto h atTop (𝓝[>] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, (eventually_gt_atTop 0).mono fun N hN => hpos N hN⟩
            have e : h = fun N : ℕ => C * (N:ℝ)^(-δ) := funext hhdef
            rw [e]
            have := ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul C
            simpa using this
          have hα : 0 < 1 - δ * dx := by
            rw [lt_div_iff₀ hdx'] at hbw; linarith
          have hsum : ∀ a > 0, Summable (fun N : ℕ => Real.exp (- a * (N * (h N)^dx))) := by
            intro a ha
            have e1 : ∀ N : ℕ, 0 < N → (N:ℝ) * (h N)^dx = C^dx * (N:ℝ)^(1 - δ * dx) := by
              intro N hN
              have hN' : (0:ℝ) < N := by exact_mod_cast hN
              rw [hhdef, mul_pow, ← Real.rpow_natCast ((N:ℝ)^(-δ)), ← Real.rpow_mul hN'.le, sub_eq_add_neg, Real.rpow_add hN', Real.rpow_one]
              rw [neg_mul]; ring
            have l1 := (isLittleO_exp_neg_mul_rpow_atTop (a := a * C^dx) (by positivity) (-2 / (1 - δ * dx))).comp_tendsto
              ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop)
            have hs2 : Summable (fun N : ℕ => (N:ℝ)^(-2:ℝ)) := Real.summable_nat_rpow.2 (by norm_num)
            refine summable_of_isBigO_nat hs2 ?_
            refine (l1.isBigO.congr' ?_ ?_)
            · filter_upwards [eventually_gt_atTop 0] with N hN
              simp only [Function.comp]
              rw [e1 N hN]; ring_nf
            · filter_upwards [eventually_gt_atTop 0] with N hN
              simp only [Function.comp]
              rw [← Real.rpow_mul (by positivity)]
              congr 1
              field_simp
          have hGn : 0 ≤ G := (abs_nonneg _).trans (hgG 0)
          set m : EuclideanSpace ℝ (Fin dx) → ℝ := fun x => ∫ y, g y ∂(μ.condKernel x) with hm
          have hmm : Measurable m := by
            have : StronglyMeasurable (fun x => ∫ y, g y ∂(μ.condKernel x)) :=
              MeasureTheory.StronglyMeasurable.integral_kernel hg.stronglyMeasurable
            exact this.measurable
          have hac : μ.map Prod.fst ≪ volume := by
            rw [hfμ]; exact withDensity_absolutelyContinuous _ _
          have hfst : IsProbabilityMeasure (μ.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
          have main : ∀ᵐ x ∂(μ.map Prod.fst), ∀ᵐ ω ∂P, 
            Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, φ ((h N)⁻¹ • ((S i ω).1 - x)) * g (S i ω).2) / (N * (h N)^dx)) atTop
              (𝓝 (f x * m x * ∫ u, φ u)) := by
            have b1 := hac.ae_le (lemB2 f hf hf0 hfμ φ hφ hφ1 hφ0 g hg G hgG h hh)
            have b2 := hac.ae_le (lemB2 f hf hf0 hfμ (fun u => φ u ^ 2) (hφ.pow_const 2) 
              (fun u => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hφ1 u)) (fun u hu => by simp [hφ0 u hu])
              (fun y => g y ^ 2) (hg.pow_const 2) (G^2) (fun y => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgG y) 2) h hh)
            filter_upwards [b1, b2] with x h1 h2
            set A := f x * (∫ y, g y ^ 2 ∂(μ.condKernel x)) * (∫ u, φ u ^ 2) + 1 with hA
            have hA0 : 0 < A := by
              have a1 : 0 ≤ ∫ y, g y ^ 2 ∂(μ.condKernel x) := integral_nonneg fun _ => sq_nonneg _
              have a2 : 0 ≤ ∫ u, φ u ^ 2 := integral_nonneg fun _ => sq_nonneg _
              have := hf0 x
              exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg this a1) a2) one_pos
            have b := lemB1 μ S hS_meas hS_law hindep (fun N p => φ ((h N)⁻¹ • (p.1 - x)) * g p.2)
              (fun N => by fun_prop) (G + 1) (by positivity) (fun N p => by
                rw [abs_mul]
                calc _ ≤ 1 * G := mul_le_mul (hφ1 _) (hgG _) (abs_nonneg _) zero_le_one
                  _ ≤ _ := by linarith) (fun N => (h N)^dx)
              ((eventually_gt_atTop 0).mono fun N hN => pow_pos (hpos N hN) _) A hA0
              (by
                filter_upwards [h2.eventually_lt_const (show _ < A by rw [hA]; exact lt_add_one _), eventually_gt_atTop 0] with N hN hN0
                rw [div_lt_iff₀ (pow_pos (hpos N hN0) _)] at hN
                simp only [mul_pow]
                exact hN.le) hsum
            filter_upwards [b] with ω hω
            have hadd := hω.add h1
            rw [zero_add] at hadd
            refine hadd.congr' ?_
            filter_upwards [eventually_gt_atTop 0] with N hN
            have p1 := pow_pos (hpos N hN) dx
            have p2 : (0:ℝ) < N := by exact_mod_cast hN
            field_simp
            ring
          rw [Measure.ae_ae_comm]
          · exact main
          · refine measurableSet_tendsto_fun (f := fun N (q : Ω × EuclideanSpace ℝ (Fin dx)) => (∑ i ∈ Finset.range N, φ ((h N)⁻¹ • ((S i q.1).1 - q.2)) * g (S i q.1).2) / (N * (h N)^dx))
              (g := fun q => f q.2 * m q.2 * ∫ u, φ u) (fun N => ?_) (by fun_prop)
            refine Measurable.div_const ?_ _
            refine Finset.measurable_sum _ fun i _ => ?_
            have := hS_meas i
            fun_prop
        exact lemB3 C δ hC hδ hbandwidth (bandwidth C δ) (fun N => rfl)
          f hfm hf0 hfμ φ hφ hφ1 hφ0 g hg G hG
      have hKm : Measurable (fun u : EuclideanSpace ℝ (Fin dx) => kernel K u) := by
        unfold kernel
        refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
        cases K <;> simp only <;> fun_prop
      have hKb : ∀ u : EuclideanSpace ℝ (Fin dx), 0 ≤ kernel K u ∧ kernel K u ≤ 1 := by
        intro u
        unfold kernel
        split_ifs with h
        · have h0 := norm_nonneg u
          cases K
          · simp
          · simp only
            exact ⟨by linarith only [pow_le_one₀ (n := 2) h0 h], by linarith only [sq_nonneg ‖u‖]⟩
          · simp only
            have a1 : ‖u‖ ^ 3 ≤ 1 := pow_le_one₀ h0 h
            have a2 : 0 ≤ 1 - ‖u‖ ^ 3 := by linarith
            have a3 : 1 - ‖u‖ ^ 3 ≤ 1 := by have := pow_nonneg h0 3; linarith
            exact ⟨pow_nonneg a2 3, pow_le_one₀ a2 a3⟩
        · simp
      have hK0 : ∀ u : EuclideanSpace ℝ (Fin dx), 1 < ‖u‖ → kernel K u = 0 := by
        intro u hu; unfold kernel; rw [if_neg (not_le.2 hu)]
      have hKpos : ∀ u : EuclideanSpace ℝ (Fin dx), ‖u‖ < 1 → 0 < kernel K u := by
        intro u hu
        unfold kernel
        rw [if_pos hu.le]
        have h0 := norm_nonneg u
        cases K
        · simp
        · simp only
          linarith only [pow_lt_one₀ (n := 2) h0 hu two_ne_zero]
        · simp only
          have a1 : ‖u‖ ^ 3 < 1 := pow_lt_one₀ h0 hu (by norm_num)
          exact pow_pos (by linarith) 3
      -- integrability of bounded compactly supported
      have hInt : ∀ φ : EuclideanSpace ℝ (Fin dx) → ℝ, Measurable φ → (∀ u, |φ u| ≤ 1) →
          (∀ u, 1 < ‖u‖ → φ u = 0) → Integrable φ := by
        intro φ hφ hb h0
        have hsupp : Function.support φ ⊆ Metric.closedBall 0 1 := by
          intro u hu
          by_contra hc
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hc
          exact hu (h0 u hc)
        rw [← integrableOn_iff_integrable_of_support_subset hsupp]
        refine Measure.integrableOn_of_bounded (M := 1) ?_ hφ.aestronglyMeasurable ?_
        · exact (measure_closedBall_lt_top).ne
        · exact Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hb u
      -- reflections
      let R : Fin dx → (EuclideanSpace ℝ (Fin dx) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dx)) := fun a =>
        LinearIsometryEquiv.piLpCongrRight 2 (fun i => if i = a then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
      have hR : ∀ a (u : EuclideanSpace ℝ (Fin dx)) i, (R a u) i = if i = a then - u i else u i := by
        intro a u i
        simp only [R, LinearIsometryEquiv.piLpCongrRight_apply, PiLp.toLp_apply]
        by_cases h : i = a
        · subst h; simp
        · simp [h]
      have hRn : ∀ a (u : EuclideanSpace ℝ (Fin dx)), ‖R a u‖ = ‖u‖ := fun a u => (R a).norm_map u
      have hKR : ∀ a u, kernel K (R a u) = kernel K u := by
        intro a u; unfold kernel; rw [hRn]
      have hsym : ∀ a (φ : EuclideanSpace ℝ (Fin dx) → ℝ), (∀ u, φ (R a u) = - φ u) → ∫ u, φ u = 0 := by
        intro a φ hφ
        have e : ∫ u, φ (R a u) = ∫ u, φ u :=
          (R a).measurePreserving.integral_comp (R a).toHomeomorph.measurableEmbedding φ
        simp only [hφ, integral_neg] at e
        linarith
      have hmom1 : ∀ a, ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u * u a = 0 := by
        intro a
        refine hsym a _ fun u => ?_
        rw [hKR, hR]; simp
      have hmom2 : ∀ a b, a ≠ b → ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u * (u a * u b) = 0 := by
        intro a b hab
        refine hsym a _ fun u => ?_
        rw [hKR, hR, hR, if_pos rfl, if_neg (Ne.symm hab)]; ring
      have hcomp : ∀ (u : EuclideanSpace ℝ (Fin dx)) i, |u i| ≤ ‖u‖ := fun u i => by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
      have hφ1b : ∀ a (u : EuclideanSpace ℝ (Fin dx)), |kernel K u * u a| ≤ 1 := by
        intro a u
        by_cases hu : ‖u‖ ≤ 1
        · rw [abs_mul, abs_of_nonneg (hKb u).1]
          exact mul_le_one₀ (hKb u).2 (abs_nonneg _) ((hcomp u a).trans hu)
        · rw [hK0 u (not_le.1 hu)]; simp
      have hφ2b : ∀ a b (u : EuclideanSpace ℝ (Fin dx)), |kernel K u * (u a * u b)| ≤ 1 := by
        intro a b u
        by_cases hu : ‖u‖ ≤ 1
        · rw [abs_mul, abs_of_nonneg (hKb u).1, abs_mul]
          exact mul_le_one₀ (hKb u).2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_le_one₀ ((hcomp u a).trans hu) (abs_nonneg _) ((hcomp u b).trans hu))
        · rw [hK0 u (not_le.1 hu)]; simp
      have hK1b : ∀ u : EuclideanSpace ℝ (Fin dx), |kernel K u| ≤ 1 := fun u => by
        rw [abs_of_nonneg (hKb u).1]; exact (hKb u).2
      have hpos_of : ∀ (φ : EuclideanSpace ℝ (Fin dx) → ℝ) (c : EuclideanSpace ℝ (Fin dx)),
          Measurable φ → (∀ u, |φ u| ≤ 1) → (∀ u, 1 < ‖u‖ → φ u = 0) → 0 ≤ φ →
          (∀ u ∈ Metric.ball c (1/4), 0 < φ u) → 0 < ∫ u, φ u := by
        intro φ c hφ hb h0 hnn hp
        rw [integral_pos_iff_support_of_nonneg hnn (hInt φ hφ hb h0)]
        refine lt_of_lt_of_le (Metric.measure_ball_pos volume c (by norm_num : (0:ℝ) < 1/4)) ?_
        exact measure_mono fun u hu => (hp u hu).ne'
      have hκ0 : 0 < ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u := by
        refine hpos_of _ 0 hKm (fun u => by rw [abs_le]; constructor <;> linarith [hKb u]) hK0
          (fun u => (hKb u).1) fun u hu => hKpos u ?_
        rw [mem_ball_zero_iff] at hu; linarith
      have hκ2 : ∀ a, 0 < ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u * (u a * u a) := by
        intro a
        have hb := hφ2b a a
        refine hpos_of _ (EuclideanSpace.single a (1/2)) (by fun_prop) hb
          (fun u hu => by rw [hK0 u hu, zero_mul]) (fun u => mul_nonneg (hKb u).1 (mul_self_nonneg _)) ?_
        intro u hu
        rw [Metric.mem_ball, dist_eq_norm] at hu
        have h1 := hcomp (u - EuclideanSpace.single a (1/2)) a
        simp only [PiLp.sub_apply, EuclideanSpace.single_apply, if_pos rfl, if_true] at h1
        have h2 : ‖u‖ < 1 := by
          have := norm_le_norm_add_norm_sub' u (EuclideanSpace.single a (1/2) : EuclideanSpace ℝ (Fin dx))
          rw [EuclideanSpace.norm_single] at this
          norm_num at this; linarith
        have h3 : 0 < u a := by
          have := (abs_lt.1 (h1.trans_lt hu)).1; linarith
        exact mul_pos (hKpos u h2) (mul_pos h3 h3)
      have det : ∀ (xs : ℕ → EuclideanSpace ℝ (Fin dx)) (x : EuclideanSpace ℝ (Fin dx))
          (gs : ℕ → ℝ) (fx Eg κ0 : ℝ) (M0 : Matrix (Fin dx) (Fin dx) ℝ) (L1 : Fin dx → ℝ),
          0 < fx * κ0 → M0.det ≠ 0 →
          Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, kernel K ((bandwidth C δ N)⁻¹ • (xs i - x))) /
            ((N:ℝ) * (bandwidth C δ N)^dx)) atTop (𝓝 (fx * κ0)) →
          (∀ a, Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, kernel K ((bandwidth C δ N)⁻¹ • (xs i - x)) *
            ((bandwidth C δ N)⁻¹ • (xs i - x)) a) / ((N:ℝ) * (bandwidth C δ N)^dx)) atTop (𝓝 0)) →
          (∀ a b, Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, kernel K ((bandwidth C δ N)⁻¹ • (xs i - x)) *
            (((bandwidth C δ N)⁻¹ • (xs i - x)) a * ((bandwidth C δ N)⁻¹ • (xs i - x)) b)) /
            ((N:ℝ) * (bandwidth C δ N)^dx)) atTop (𝓝 (M0 a b))) →
          Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, kernel K ((bandwidth C δ N)⁻¹ • (xs i - x)) * gs i) /
            ((N:ℝ) * (bandwidth C δ N)^dx)) atTop (𝓝 (fx * Eg * κ0)) →
          (∀ b, Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, kernel K ((bandwidth C δ N)⁻¹ • (xs i - x)) *
            ((bandwidth C δ N)⁻¹ • (xs i - x)) b * gs i) / ((N:ℝ) * (bandwidth C δ N)^dx)) atTop (𝓝 (L1 b))) →
          (∀ᶠ N in atTop, (∀ i < N, 0 ≤ localWeight false K C δ xs x N i) ∧
              ∑ i ∈ Finset.range N, localWeight false K C δ xs x N i = 1) ∧
            Tendsto (fun N => ∑ i ∈ Finset.range N, localWeight false K C δ xs x N i * gs i) atTop (𝓝 Eg) := by
        have alg1 : ∀ (b s k p q X : ℝ), b ≠ 0 → s ≠ 0 →
            k * (b * p * ((b ^ 2 * s)⁻¹ * X) * (b * q)) = k * p / s * X * q := by
          intro b s k p q X hb hs
          have hb2 : b * b * (b ^ 2)⁻¹ = 1 := by rw [← sq]; exact mul_inv_cancel₀ (pow_ne_zero 2 hb)
          rw [mul_inv, div_eq_mul_inv]
          linear_combination (k * p * s⁻¹ * X * q) * hb2
        have alg2 : ∀ (b s k p q : ℝ), s ≠ 0 → k * (b * p) * (b * q) = b ^ 2 * s * (k * (p * q)) / s := by
          intro b s k p q hs
          rw [mul_div_right_comm, mul_div_cancel_right₀ _ hs]
          ring
        intro xs x gs fx Eg κ0 M0 L1 hfκ hM0 c0 c1 c2 c3 c4
        clear lemA L hdensity hcost h3 h4 h5 hXs hYs hS_law hS_meas hindep hbandwidth hKR hRn hR hsym hmom1 hmom2 R hInt hpos_of hκ0 hκ2 hKm hKpos hφ1b hφ2b hK1b
        set hN : ℕ → ℝ := fun N => bandwidth C δ N with hhN
        set u : ℕ → ℕ → EuclideanSpace ℝ (Fin dx) := fun N i => (hN N)⁻¹ • (xs i - x) with hu
        set s : ℕ → ℝ := fun N => (N:ℝ) * (hN N)^dx with hs
        have hNpos : ∀ N : ℕ, 1 ≤ N → 0 < hN N := by
          intro N hN1
          simp only [hhN, bandwidth]
          exact mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast hN1) _)
        have hspos : ∀ N : ℕ, 1 ≤ N → 0 < s N := by
          intro N hN1
          exact mul_pos (by exact_mod_cast hN1) (pow_pos (hNpos N hN1) _)
        set Xi : ℕ → Matrix (Fin dx) (Fin dx) ℝ := fun N => Matrix.of fun a b =>
          (∑ i ∈ Finset.range N, kernel K (u N i) * ((u N i) a * (u N i) b)) / s N with hXi
        set m : ℕ → Fin dx → ℝ := fun N a => (∑ i ∈ Finset.range N, kernel K (u N i) * (u N i) a) / s N with hm
        have tXi : Tendsto Xi atTop (𝓝 M0) := by
          refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
          exact c2 a b
        have tXiI : Tendsto (fun N => (Xi N)⁻¹) atTop (𝓝 M0⁻¹) := by
          refine (continuousAt_matrix_inv M0 ?_).tendsto.comp tXi
          have : ContinuousAt (fun t : ℝ => t⁻¹) M0.det := continuousAt_inv₀ hM0
          refine this.congr (Eventually.of_forall fun t => ?_)
          simp [Ring.inverse_eq_inv']
        have tdet : ∀ᶠ N in atTop, (Xi N).det ≠ 0 :=
          ((continuous_id.matrix_det.tendsto M0).comp tXi).eventually_ne hM0
        set E : ℕ → ℝ := fun N => ∑ a, ∑ b, |m N a| * |(Xi N)⁻¹ a b| with hE
        have tE : Tendsto E atTop (𝓝 0) := by
          have : Tendsto E atTop (𝓝 (∑ a : Fin dx, ∑ b : Fin dx, |(0:ℝ)| * |M0⁻¹ a b|)) := by
            refine tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => ?_
            refine ((c1 a).abs).mul ?_
            exact ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 tXiI a) b)).abs
          simpa using this
        -- correction formula
        have hcorr : ∀ N : ℕ, 1 ≤ N → (Xi N).det ≠ 0 → ∀ i,
            localCorrection K C δ xs x N i = 1 - ∑ a, ∑ b, m N a * (Xi N)⁻¹ a b * (u N i) b := by
          intro N hN1 hdet i
          have h0 := hNpos N hN1
          have hs0 := hspos N hN1
          have hxu : ∀ j a, (xs j - x) a = bandwidth C δ N * ((bandwidth C δ N)⁻¹ • (xs j - x)) a := by
            intro j a
            simp only [PiLp.smul_apply, smul_eq_mul]
            exact (mul_inv_cancel_left₀ h0.ne' _).symm
          have hc : hN N ^ 2 * s N ≠ 0 := mul_ne_zero (pow_ne_zero 2 h0.ne') hs0.ne'
          have hLM : localMatrix K C δ xs x N = (hN N ^ 2 * s N) • Xi N := by
            ext a b
            simp only [localMatrix, kernelScore, Matrix.smul_apply, hXi, Matrix.of_apply, smul_eq_mul, hu, hhN]
            rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hxu i a, hxu i b]
            exact alg2 _ _ _ _ _ hs0.ne'
          have hinv : (localMatrix K C δ xs x N)⁻¹ = (hN N ^ 2 * s N)⁻¹ • (Xi N)⁻¹ := by
            rw [hLM]
            letI := invertibleOfNonzero hc
            rw [Matrix.inv_smul (k := hN N ^ 2 * s N) (h := isUnit_iff_ne_zero.2 hdet), invOf_eq_inv]
          simp only [localCorrection, hinv, Matrix.smul_apply, smul_eq_mul]
          congr 1
          simp only [hxu]
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [hm, hu, hhN, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact alg1 _ _ _ _ _ _ h0.ne' hs0.ne'
        have hscore : ∀ N : ℕ, 1 ≤ N → (Xi N).det ≠ 0 → ∀ i,
            localScore false K C δ xs x N i = kernel K (u N i) * (1 - ∑ a, ∑ b, m N a * (Xi N)⁻¹ a b * (u N i) b) := by
          intro N hN1 hdet i
          simp only [localScore, Bool.false_eq_true, if_false, hcorr N hN1 hdet i]
          rfl
        have hnum : ∀ N : ℕ, 1 ≤ N → (Xi N).det ≠ 0 → ∀ g : ℕ → ℝ,
            (∑ i ∈ Finset.range N, localScore false K C δ xs x N i * g i) / s N =
              (∑ i ∈ Finset.range N, kernel K (u N i) * g i) / s N -
              ∑ a, ∑ b, m N a * (Xi N)⁻¹ a b *
                ((∑ i ∈ Finset.range N, kernel K (u N i) * (u N i) b * g i) / s N) := by
          intro N hN1 hdet g
          simp only [hscore N hN1 hdet, mul_sub, mul_one, sub_mul, Finset.sum_sub_distrib, sub_div]
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        have numlim : ∀ (g : ℕ → ℝ) (Eg' : ℝ) (L1' : Fin dx → ℝ),
            Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, kernel K (u N i) * g i) / s N) atTop (𝓝 (fx * Eg' * κ0)) →
            (∀ b, Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, kernel K (u N i) * (u N i) b * g i) / s N) atTop (𝓝 (L1' b))) →
            Tendsto (fun N => (∑ i ∈ Finset.range N, localScore false K C δ xs x N i * g i) / s N) atTop
              (𝓝 (fx * Eg' * κ0)) := by
          intro g Eg' L1' d0 d1
          have ev : ∀ᶠ N in atTop, (∑ i ∈ Finset.range N, kernel K (u N i) * g i) / s N -
              ∑ a, ∑ b, m N a * (Xi N)⁻¹ a b *
                ((∑ i ∈ Finset.range N, kernel K (u N i) * (u N i) b * g i) / s N) =
              (∑ i ∈ Finset.range N, localScore false K C δ xs x N i * g i) / s N := by
            filter_upwards [tdet, eventually_ge_atTop 1] with N h1 h2
            rw [hnum N h2 h1 g]
          refine Tendsto.congr' ev ?_
          have : Tendsto (fun N => (∑ i ∈ Finset.range N, kernel K (u N i) * g i) / s N -
              ∑ a, ∑ b, m N a * (Xi N)⁻¹ a b *
                ((∑ i ∈ Finset.range N, kernel K (u N i) * (u N i) b * g i) / s N)) atTop
              (𝓝 (fx * Eg' * κ0 - ∑ a : Fin dx, ∑ b : Fin dx, (0:ℝ) * M0⁻¹ a b * L1' b)) := by
            refine d0.sub (tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => ?_)
            exact ((c1 a).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 tXiI a) b)).mul (d1 b)
          simp only [zero_mul, Finset.sum_const_zero, sub_zero] at this
          exact this
        have den : Tendsto (fun N => (∑ i ∈ Finset.range N, localScore false K C δ xs x N i) / s N) atTop
              (𝓝 (fx * κ0)) := by
          have := numlim (fun _ => 1) 1 (fun _ => 0) (by simpa only [mul_one] using c0)
            (fun b => by simpa only [mul_one] using c1 b)
          simpa only [mul_one] using this
        have evall : ∀ᶠ N in atTop, 1 ≤ N ∧ (Xi N).det ≠ 0 ∧ E N < 1/2 ∧
            0 < (∑ i ∈ Finset.range N, localScore false K C δ xs x N i) / s N := by
          filter_upwards [eventually_ge_atTop 1, tdet, tE.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
            den.eventually_const_lt hfκ] with N h1 h2 h3 h4
          exact ⟨h1, h2, h3, h4⟩
        have hDen : ∀ N : ℕ, 1 ≤ N → 0 < (∑ i ∈ Finset.range N, localScore false K C δ xs x N i) / s N →
            0 < ∑ i ∈ Finset.range N, localScore false K C δ xs x N i := by
          intro N h1 h2
          have := hspos N h1
          exact (div_pos_iff_of_pos_right this).1 h2
        have hWsum : ∀ N (g : ℕ → ℝ), ∑ i ∈ Finset.range N, localWeight false K C δ xs x N i * g i =
            (∑ i ∈ Finset.range N, localScore false K C δ xs x N i * g i) /
              ∑ i ∈ Finset.range N, localScore false K C δ xs x N i := by
          intro N g
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [localWeight, if_pos (Finset.mem_range.1 hi)]
          ring
        refine ⟨?_, ?_⟩
        · filter_upwards [evall] with N ⟨h1, h2, h3, h4⟩
          have hD := hDen N h1 h4
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [localWeight, if_pos hi]
            refine div_nonneg ?_ hD.le
            rw [hscore N h1 h2 i]
            by_cases hui : ‖u N i‖ ≤ 1
            · refine mul_nonneg (hKb _).1 ?_
              have hb : |∑ a, ∑ b, m N a * (Xi N)⁻¹ a b * (u N i) b| ≤ E N := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
                rw [abs_mul, abs_mul]
                have := (hcomp (u N i) b).trans hui
                exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) this
              have := (abs_le.1 hb).2
              linarith only [this, h3]
            · rw [hK0 _ (not_le.1 hui), zero_mul]
          · have := hWsum N (fun _ => 1)
            simp only [mul_one] at this
            rw [this, div_self hD.ne']
        · have ev : ∀ᶠ N in atTop,
              ((∑ i ∈ Finset.range N, localScore false K C δ xs x N i * gs i) / s N) /
                ((∑ i ∈ Finset.range N, localScore false K C δ xs x N i) / s N) =
              ∑ i ∈ Finset.range N, localWeight false K C δ xs x N i * gs i := by
            filter_upwards [evall] with N ⟨h1, h2, h3, h4⟩
            rw [hWsum, div_div_div_cancel_right₀ (hspos N h1).ne']
          refine Tendsto.congr' ev ?_
          have := (numlim gs Eg L1 c3 c4).div den hfκ.ne'
          have e : fx * Eg * κ0 / (fx * κ0) = Eg := by
            rw [show fx * Eg * κ0 = Eg * (fx * κ0) by ring, mul_div_assoc, div_self hfκ.ne', mul_one]
          rwa [e] at this
      obtain ⟨h3int, h3opt⟩ := h3
      obtain ⟨hZc, hZne, hZ⟩ := h5
      set μX := μ.map Prod.fst with hμX
      -- the prescription objective
      set fn : Ω → EuclideanSpace ℝ (Fin dx) → ℕ → EuclideanSpace ℝ (Fin dz) → ℝ :=
        fun ω x N z => PrescAnalytics.KNN.weightedCost c
          (localWeight false K C δ (fun i => (S i ω).1) x) (fun i => (S i ω).2) N z with hfn
      have hpre : ∀ N ω x, prescription (.local K) C δ c Z S N ω x =
          {z | z ∈ Z ∧ ∀ z' ∈ Z, fn ω x N z ≤ fn ω x N z'} := fun N ω x => rfl
      obtain ⟨D, hDZ, hDc, hZD⟩ :=
        (TopologicalSpace.IsSeparable.of_separableSpace Z).exists_countable_dense_subset
      set F : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dz) → ℝ :=
        fun x z => PrescAnalytics.KNN.condCost μ c z x with hF
      have hdis : μ.fst ⊗ₘ μ.condKernel = μ := by
        first
        | exact Measure.disintegrate μ μ.condKernel
        | exact Measure.compProd_fst_condKernel μ
      have hYk : ∀ᵐ x ∂μX, ∀ᵐ y ∂(μ.condKernel x), y ∈ Ys :=
        Measure.ae_ae_of_ae_compProd (μ := μ.fst) (κ := μ.condKernel)
          (p := fun p => p.2 ∈ Ys) (by rw [hdis]; exact hYs)
      have hH1 : ∀ᵐ x ∂μX, ∀ z ∈ Z, ∀ ε > 0, ∃ δ > 0, ∀ z' ∈ Z, ‖z - z'‖ ≤ δ →
          |F x z - F x z'| ≤ ε := by
        clear lemA L det hKm hKb hK0 hKpos hInt hKR hRn hR hsym hmom1 hmom2 R hcomp hφ1b hφ2b hK1b hpos_of hκ0 hκ2
        filter_upwards [hYk] with x hx
        have hint : ∀ z ∈ Z, Integrable (c z) (μ.condKernel x) := by
          intro z hz
          obtain ⟨T, hT1, hT2, hT3⟩ := exists_measurable_superset_of_null (ae_iff.1 hx)
          have hTc : Tᶜ ⊆ Ys := by
            intro y hy; by_contra hn; exact hy (hT1 hn)
          have hcont : ContinuousOn (c z) Tᶜ := by
            have := hcost.2.continuousOn
            refine (this.comp (Continuous.continuousOn (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin dy) => (z, y)))
              ?_)
            intro y hy; exact ⟨hz, hTc hy⟩
          have hmeas : AEStronglyMeasurable (c z) (μ.condKernel x) := by
            have := hcont.aestronglyMeasurable (μ := μ.condKernel x) hT2.compl
            rwa [Measure.restrict_eq_self_of_ae_mem] at this
            rw [ae_iff]; simpa using hT3
          obtain ⟨g, hg⟩ := hcost.1 z hz
          refine Integrable.of_bound hmeas g ?_
          filter_upwards [hx] with y hy
          simpa using hg y hy
        intro z hz ε hε
        obtain ⟨d, hd, hd'⟩ := h4 z hz ε hε
        refine ⟨d, hd, fun z' hz' hzz => ?_⟩
        simp only [hF, PrescAnalytics.KNN.condCost]
        rw [← integral_sub (hint z hz) (hint z' hz')]
        calc |∫ y, (c z y - c z' y) ∂(μ.condKernel x)|
            = ‖∫ y, (c z y - c z' y) ∂(μ.condKernel x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ε * (μ.condKernel x).real Set.univ := by
              apply norm_integral_le_of_norm_le_const
              filter_upwards [hx] with y hy
              simpa using hd' z' hz' hzz y hy
          _ = ε := by simp
      have hy : ∀ᵐ ω ∂P, ∀ i, (S i ω).2 ∈ Ys := by
        rw [ae_all_iff]
        intro i
        have := ae_of_ae_map (hS_meas i).aemeasurable (p := fun p => p.2 ∈ Ys) (by rw [hS_law i]; exact hYs)
        exact this
      have hH2 : ∀ᵐ ω ∂P, ∀ x, ∀ᶠ N in atTop, ContinuousOn (fn ω x N) Z := by
        clear lemA L det hH1 hKm hKb hK0 hKpos hInt hKR hRn hR hsym hmom1 hmom2 R hcomp hφ1b hφ2b hK1b hpos_of hκ0 hκ2
        filter_upwards [hy] with ω hω
        intro x
        refine Eventually.of_forall fun N => ?_
        simp only [hfn, PrescAnalytics.KNN.weightedCost, PrescAnalytics.KNN.weightedMean]
        refine continuousOn_finset_sum _ fun i _ => ContinuousOn.mul continuousOn_const ?_
        intro z hz
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨d, hd, hd'⟩ := h4 z hz (ε/2) (by positivity)
        refine ⟨d, hd, fun {z'} hz' hzz => ?_⟩
        have := hd' z' hz' (by rw [← dist_eq_norm, dist_comm]; exact hzz.le) _ (hω i)
        rw [Real.dist_eq, abs_sub_comm]; linarith only [this, hε]
      set W : Ω → EuclideanSpace ℝ (Fin dx) → ℕ → ℕ → ℝ :=
        fun ω x N i => localWeight false K C δ (fun i => (S i ω).1) x N i with hW
      have hfnW : ∀ ω x N z, fn ω x N z = ∑ i ∈ Finset.range N, W ω x N i * c z (S i ω).2 :=
        fun _ _ _ _ => rfl
      have hfpos : ∀ᵐ x ∂μX, 0 < f x := by
        rw [ae_iff]
        have hmeas : MeasurableSet {x | ¬ 0 < f x} := (measurableSet_lt measurable_const hfm).compl
        rw [hfμ, withDensity_apply _ hmeas]
        refine nonpos_iff_eq_zero.1 ?_
        calc ∫⁻ x in {x | ¬ 0 < f x}, ENNReal.ofReal (f x) ≤ ∫⁻ x in {x | ¬ 0 < f x}, 0 := by
              refine setLIntegral_mono measurable_const fun x hx => ?_
              simp [ENNReal.ofReal_eq_zero.2 (not_lt.1 hx)]
          _ = 0 := lintegral_zero
      have hCore : ∀ g : EuclideanSpace ℝ (Fin dy) → ℝ, Measurable g → (∃ G, ∀ y, |g y| ≤ G) →
          ∀ᵐ ω ∂P, ∀ᵐ x ∂μX, (∀ᶠ N in atTop, (∀ i < N, 0 ≤ W ω x N i) ∧ ∑ i ∈ Finset.range N, W ω x N i = 1) ∧
            Tendsto (fun N => ∑ i ∈ Finset.range N, W ω x N i * g (S i ω).2) atTop
              (𝓝 (∫ y, g y ∂(μ.condKernel x))) := by
        intro g hg ⟨G, hG⟩
        clear lemA hH1 hH2 hy hfnW hpre hdis hYk hKb hKpos hInt hKR hRn hR hsym R hcomp hpos_of
        have A0 := L (fun u => kernel K u) hKm hK1b hK0 (fun _ => 1) measurable_const 1 (fun _ => (abs_one).le)
        have A1 := ae_all_iff.2 fun a =>
          L (fun u => kernel K u * u a) (by fun_prop) (hφ1b a) (fun u hu => by rw [hK0 u hu, zero_mul])
            (fun _ => 1) measurable_const 1 (fun _ => (abs_one).le)
        have A2 := ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
          L (fun u => kernel K u * (u a * u b)) (by fun_prop) (hφ2b a b) (fun u hu => by rw [hK0 u hu, zero_mul])
            (fun _ => 1) measurable_const 1 (fun _ => (abs_one).le)
        have A3 := L (fun u => kernel K u) hKm hK1b hK0 g hg G hG
        have A4 := ae_all_iff.2 fun b =>
          L (fun u => kernel K u * u b) (by fun_prop) (hφ1b b) (fun u hu => by rw [hK0 u hu, zero_mul]) g hg G hG
        filter_upwards [A0, A1, A2, A3, A4] with ω a0 a1 a2 a3 a4
        filter_upwards [a0, ae_all_iff.2 a1, ae_all_iff.2 fun a => ae_all_iff.2 (a2 a), a3,
          ae_all_iff.2 a4, hfpos] with x b0 b1 b2 b3 b4 hfx
        have hone : ∫ y, (1:ℝ) ∂(μ.condKernel x) = 1 := by simp
        have hM0 : (Matrix.of fun a b => f x * (∫ y, (1:ℝ) ∂(μ.condKernel x)) *
            ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u * (u a * u b)).det ≠ 0 := by
          have : (Matrix.of fun a b => f x * (∫ y, (1:ℝ) ∂(μ.condKernel x)) *
              ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u * (u a * u b)) =
              Matrix.diagonal (fun a => f x * ∫ u : EuclideanSpace ℝ (Fin dx), kernel K u * (u a * u a)) := by
            ext a b
            by_cases hab : a = b
            · subst hab; simp [hone]
            · simp [hone, hmom2 a b hab, hab]
          rw [this, Matrix.det_diagonal]
          exact Finset.prod_ne_zero_iff.2 fun a _ => (mul_pos hfx (hκ2 a)).ne'
        exact det (fun i => (S i ω).1) x (fun i => g (S i ω).2) (f x) (∫ y, g y ∂(μ.condKernel x))
          (∫ u, kernel K u) _ _ (mul_pos hfx hκ0) hM0
          (by simpa only [mul_one, hone] using b0)
          (fun a => by simpa only [mul_one, hone, hmom1, mul_zero] using b1 a)
          (fun a b => by have := b2 a b; simp only [mul_one] at this; exact this) b3 b4
      have hCoreA : ∀ᵐ ω ∂P, ∀ᵐ x ∂μX, ∀ᶠ N in atTop,
          (∀ i < N, 0 ≤ W ω x N i) ∧ ∑ i ∈ Finset.range N, W ω x N i = 1 :=
        (hCore (fun _ => 0) measurable_const ⟨0, by simp⟩).mono fun ω h => h.mono fun x hx => hx.1
      have hCoreB : ∀ g : EuclideanSpace ℝ (Fin dy) → ℝ, Measurable g → (∃ G, ∀ y, |g y| ≤ G) →
          ∀ᵐ ω ∂P, ∀ᵐ x ∂μX, Tendsto (fun N => ∑ i ∈ Finset.range N, W ω x N i * g (S i ω).2)
            atTop (𝓝 (∫ y, g y ∂(μ.condKernel x))) := fun g hg hG =>
        (hCore g hg hG).mono fun ω h => h.mono fun x hx => hx.2
      have hH1' : ∀ᵐ ω ∂P, ∀ᵐ x ∂μX, ∀ z ∈ Z, ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in atTop, ∀ z' ∈ Z,
          ‖z - z'‖ ≤ δ → |fn ω x N z - fn ω x N z'| ≤ ε := by
        clear lemA L det hH1 hH2 hCore hCoreB hfpos hKm hKb hK0 hKpos hInt hKR hRn hR hsym hmom1 hmom2 R hcomp hφ1b hφ2b hK1b hpos_of hκ0 hκ2
        filter_upwards [hy, hCoreA] with ω hω ha
        filter_upwards [ha] with x hx
        intro z hz ε hε
        obtain ⟨d, hd, hd'⟩ := h4 z hz ε hε
        refine ⟨d, hd, ?_⟩
        filter_upwards [hx] with N hN z' hz' hzz
        obtain ⟨hpos, hsum⟩ := hN
        rw [hfnW, hfnW, ← Finset.sum_sub_distrib]
        calc |∑ i ∈ Finset.range N, (W ω x N i * c z (S i ω).2 - W ω x N i * c z' (S i ω).2)|
            ≤ ∑ i ∈ Finset.range N, |W ω x N i * c z (S i ω).2 - W ω x N i * c z' (S i ω).2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range N, W ω x N i * ε := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hp := hpos i (Finset.mem_range.1 hi)
              rw [← mul_sub, abs_mul, abs_of_nonneg hp]
              exact mul_le_mul_of_nonneg_left (hd' z' hz' hzz _ (hω i)) hp
          _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]
      have hXk : ∀ᵐ x ∂μX, x ∈ Xs := by
        have := Measure.ae_ae_of_ae_compProd (μ := μ.fst) (κ := μ.condKernel)
          (p := fun p => p.1 ∈ Xs) (by rw [hdis]; exact hXs)
        filter_upwards [this] with x hx
        exact hx.exists.elim fun _ h => h
      have hcz : ∀ z ∈ Z, ContinuousOn (c z) Ys := by
        intro z hz
        exact hcost.2.continuousOn.comp
          (Continuous.continuousOn (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin dy) => (z, y)))
          (fun y hy => ⟨hz, hy⟩)
      have hext : ∀ z ∈ Z, ∃ g : EuclideanSpace ℝ (Fin dy) → ℝ, Measurable g ∧ (∃ G, ∀ y, |g y| ≤ G) ∧
          ∀ y ∈ Ys, g y = c z y := by
        intro z hz
        clear lemA L det hH1 hH2 hCore hCoreA hCoreB hH1' hfpos hXk hYk hdis hy hfnW hpre hKm hKb hK0 hKpos hInt hKR hRn hR hsym hmom1 hmom2 R hcomp hφ1b hφ2b hK1b hpos_of hκ0 hκ2
        by_cases hYne : Ys.Nonempty
        swap
        · exact ⟨fun _ => 0, measurable_const, ⟨0, by simp⟩, fun y hy => absurd ⟨y, hy⟩ hYne⟩
        obtain ⟨T, hTY, hTc, hYT⟩ :=
          (TopologicalSpace.IsSeparable.of_separableSpace Ys).exists_countable_dense_subset
        have hTne : T.Nonempty := by
          obtain ⟨y0, hy0⟩ := hYne
          by_contra hT
          rw [Set.not_nonempty_iff_eq_empty] at hT
          have := hYT hy0
          rw [hT, closure_empty] at this
          exact this
        obtain ⟨d, hd⟩ := hTc.exists_eq_range hTne
        have hdY : ∀ k, d k ∈ Ys := fun k => hTY (by rw [hd]; exact ⟨k, rfl⟩)
        have hdense : ∀ y ∈ Ys, ∀ ε > 0, ∃ k, dist y (d k) < ε := by
          intro y hy ε hε
          have := hYT hy
          rw [hd] at this
          exact Metric.mem_closure_range_iff.1 this ε hε
        obtain ⟨G0, hG0⟩ := hcost.1 z hz
        set G := |G0| with hG
        have hGb : ∀ y ∈ Ys, |c z y| ≤ G := fun y hy => (hG0 y hy).trans (le_abs_self _)
        have hG0' : 0 ≤ G := abs_nonneg _
        set t : ℕ → ℕ → EuclideanSpace ℝ (Fin dy) → ℝ := fun n k y =>
          if dist (d k) y < 1 / ((n:ℝ) + 1) then c z (d k) else G with ht
        have htb : ∀ n k y, -G ≤ t n k y ∧ t n k y ≤ G := by
          intro n k y
          simp only [ht]
          split_ifs
          · exact abs_le.1 (hGb _ (hdY k))
          · exact ⟨by linarith only [hG0'], le_refl _⟩
        set gn : ℕ → EuclideanSpace ℝ (Fin dy) → ℝ := fun n y => ⨅ k, t n k y with hgn
        have hgnb : ∀ n y, -G ≤ gn n y ∧ gn n y ≤ G := by
          intro n y
          constructor
          · exact le_ciInf fun k => (htb n k y).1
          · exact (ciInf_le ⟨-G, by rintro _ ⟨k, rfl⟩; exact (htb n k y).1⟩ 0).trans (htb n 0 y).2
        refine ⟨fun y => ⨆ n, gn n y, ?_, ⟨G, fun y => ?_⟩, fun y hy => ?_⟩
        · refine Measurable.iSup fun n => Measurable.iInf fun k => ?_
          exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
        · rw [abs_le]
          constructor
          · exact ((hgnb 0 y).1).trans (le_ciSup ⟨G, by rintro _ ⟨n, rfl⟩; exact (hgnb n y).2⟩ 0)
          · exact ciSup_le fun n => (hgnb n y).2
        · have hcont := Metric.continuousOn_iff.1 (hcz z hz) y hy
          apply le_antisymm
          · refine ciSup_le fun n => ?_
            refine le_of_forall_pos_lt_add fun ε hε => ?_
            obtain ⟨r, hr, hr'⟩ := hcont ε hε
            obtain ⟨k, hk⟩ := hdense y hy (min r (1 / ((n:ℝ) + 1))) (lt_min hr Nat.one_div_pos_of_nat)
            have hk1 : dist (d k) y < r := by rw [dist_comm]; exact hk.trans_le (min_le_left _ _)
            have hk2 : dist (d k) y < 1 / ((n:ℝ) + 1) := by rw [dist_comm]; exact hk.trans_le (min_le_right _ _)
            have e1 := hr' (d k) (hdY k) hk1
            rw [Real.dist_eq] at e1
            calc gn n y ≤ t n k y := ciInf_le ⟨-G, by rintro _ ⟨k, rfl⟩; exact (htb n k y).1⟩ k
              _ = c z (d k) := by simp only [ht]; rw [if_pos hk2]
              _ < c z y + ε := by linarith only [(abs_lt.1 e1).2]
          · refine le_of_forall_pos_lt_add fun ε hε => ?_
            obtain ⟨r, hr, hr'⟩ := hcont (ε/2) (by positivity)
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
            have : c z y - ε / 2 ≤ gn n y := by
              refine le_ciInf fun k => ?_
              simp only [ht]
              split_ifs with hk
              · have e1 := hr' (d k) (hdY k) (hk.trans hn)
                rw [Real.dist_eq] at e1
                linarith only [(abs_lt.1 e1).1]
              · linarith only [(abs_le.1 (hGb y hy)).2, hε]
            have h2 : gn n y ≤ ⨆ n, gn n y := le_ciSup ⟨G, by rintro _ ⟨n, rfl⟩; exact (hgnb n y).2⟩ n
            linarith only [this, h2, hε]
      have hH3 : ∀ᵐ ω ∂P, ∀ᵐ x ∂μX, ∀ z ∈ D, Tendsto (fun N => fn ω x N z) atTop (𝓝 (F x z)) := by
        clear lemA L det hH1 hH2 hCore hCoreA hH1' hfpos hKm hKb hK0 hKpos hInt hKR hRn hR hsym hmom1 hmom2 R hcomp hφ1b hφ2b hK1b hpos_of hκ0 hκ2
        have : ∀ z ∈ D, ∀ᵐ ω ∂P, ∀ᵐ x ∂μX, Tendsto (fun N => fn ω x N z) atTop (𝓝 (F x z)) := by
          intro z hz
          obtain ⟨g, hgm, hgb, hgc⟩ := hext z (hDZ hz)
          filter_upwards [hCoreB g hgm hgb, hy] with ω hω hyω
          filter_upwards [hω, hYk] with x hx hxk
          have e1 : (fun N => fn ω x N z) = fun N => ∑ i ∈ Finset.range N, W ω x N i * g (S i ω).2 := by
            funext N
            rw [hfnW]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hgc _ (hyω i)]
          have e2 : F x z = ∫ y, g y ∂(μ.condKernel x) := by
            simp only [hF, PrescAnalytics.KNN.condCost]
            refine integral_congr_ae ?_
            filter_upwards [hxk] with y hy
            exact (hgc y hy).symm
          rw [e1, e2]; exact hx
        filter_upwards [(ae_ball_iff hDc).2 this] with ω hω
        exact (ae_ball_iff hDc).2 hω
      have hH4 : ∀ᵐ ω ∂P, ∀ᵐ x ∂μX, ∀ v : ℝ, ∃ R : ℝ, ∀ᶠ N in atTop, ∀ z ∈ Z, R ≤ ‖z‖ →
          v ≤ fn ω x N z := by
        clear lemA L det hH1 hH2 hCore hH1' hext hH3 hfpos hdis hYk hpre hKm hKb hK0 hKpos hInt hKR hRn hR hsym hmom1 hmom2 R hcomp hφ1b hφ2b hK1b hpos_of hκ0 hκ2
        rcases hZ with hZb | ⟨⟨B, R0, hB⟩, hDx⟩
        · obtain ⟨R, hR⟩ := hZb.subset_closedBall 0
          refine ae_of_all _ fun ω => ae_of_all _ fun x v => ⟨R + 1, Eventually.of_forall fun N z hz hzR => ?_⟩
          have := hR hz
          rw [Metric.mem_closedBall, dist_zero_right] at this
          linarith
        set A : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin dy)) :=
          fun M R => {y | y ∈ Ys ∧ ∀ z ∈ Z, R ≤ ‖z‖ → M ≤ c z y} with hAdef
        have hAcl : ∀ M R, ∀ y ∈ Ys, y ∈ closure (A M R) → ∀ z ∈ Z, R ≤ ‖z‖ → M ≤ c z y := by
          intro M R y hy hcl z hz hzR
          have hc := ((hcz z hz) y hy).mono (fun y' (hy' : y' ∈ A M R) => hy'.1)
          exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const hc (fun y' hy' => hy'.2 z hz hzR)
        have hI : ∀ᵐ ω ∂P, ∀ᵐ x ∂μX, ∀ M R : ℕ, Tendsto (fun N => ∑ i ∈ Finset.range N,
            W ω x N i * Set.indicator (closure (A M R)) (1 : EuclideanSpace ℝ (Fin dy) → ℝ) (S i ω).2) atTop
            (𝓝 (∫ y, Set.indicator (closure (A M R)) (1 : EuclideanSpace ℝ (Fin dy) → ℝ) y ∂(μ.condKernel x))) := by
          have : ∀ M R : ℕ, ∀ᵐ ω ∂P, ∀ᵐ x ∂μX, Tendsto (fun N => ∑ i ∈ Finset.range N,
              W ω x N i * Set.indicator (closure (A M R)) (1 : EuclideanSpace ℝ (Fin dy) → ℝ) (S i ω).2) atTop
              (𝓝 (∫ y, Set.indicator (closure (A M R)) (1 : EuclideanSpace ℝ (Fin dy) → ℝ) y ∂(μ.condKernel x))) :=
            fun M R => hCoreB _ (measurable_one.indicator isClosed_closure.measurableSet)
              ⟨1, fun y => by
                by_cases hy : y ∈ closure (A M R)
                · rw [Set.indicator_of_mem hy]; simp
                · rw [Set.indicator_of_notMem hy]; simp⟩
          filter_upwards [ae_all_iff.2 fun M => ae_all_iff.2 (this M)] with ω hω
          exact ae_all_iff.2 fun M => ae_all_iff.2 (hω M)
        filter_upwards [hI, hCoreA, hy] with ω hIω hAω hyω
        filter_upwards [hIω, hAω, hXk] with x hIx hAx hxX
        intro v
        obtain ⟨Dx, hDxY, hDxm, hDxpos, hcoer⟩ := hDx x hxX
        set p := (μ.condKernel x).real Dx with hp
        have hp0 : 0 < p := by
          rw [hp, measureReal_def]; exact ENNReal.toReal_pos hDxpos.ne' (measure_ne_top _ _)
        set M : ℕ := ⌈B + 2 * |v - B| / p⌉₊ with hM
        have hM1 : B + 2 * |v - B| / p ≤ (M:ℝ) := Nat.le_ceil _
        obtain ⟨R1, hR1⟩ := hcoer M
        set Rn : ℕ := ⌈R1⌉₊ with hRn
        have hDA : Dx ⊆ closure (A M Rn) := fun y hy =>
          subset_closure ⟨hDxY hy, fun z hz hzR => hR1 z hz ((Nat.le_ceil R1).trans hzR) y hy⟩
        have hL : p ≤ ∫ y, Set.indicator (closure (A M Rn)) (1 : EuclideanSpace ℝ (Fin dy) → ℝ) y
            ∂(μ.condKernel x) := by
          rw [integral_indicator_one isClosed_closure.measurableSet]
          exact measureReal_mono hDA
        have hev := (hIx M Rn).eventually (lt_mem_nhds (show p / 2 < _ from by linarith only [hL, hp0]))
        refine ⟨max R0 Rn, ?_⟩
        filter_upwards [hev, hAx] with N hN hAN z hz hzR
        obtain ⟨hpos, hsum⟩ := hAN
        have hR0 : R0 ≤ ‖z‖ := (le_max_left _ _).trans hzR
        have hRn' : ((Rn:ℕ):ℝ) ≤ ‖z‖ := (le_max_right _ _).trans hzR
        set w := ∑ i ∈ Finset.range N,
          W ω x N i * Set.indicator (closure (A M Rn)) (1 : EuclideanSpace ℝ (Fin dy) → ℝ) (S i ω).2 with hw
        have hMB : 2 * |v - B| / p ≤ (M:ℝ) - B := by linarith only [hM1]
        have hMB0 : 0 ≤ (M:ℝ) - B := le_trans (div_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hp0.le) hMB
        have hterm : ∀ i ∈ Finset.range N, W ω x N i * (B + ((M:ℝ) - B) *
            Set.indicator (closure (A M Rn)) (1 : EuclideanSpace ℝ (Fin dy) → ℝ) (S i ω).2) ≤
            W ω x N i * c z (S i ω).2 := by
          intro i hi
          refine mul_le_mul_of_nonneg_left ?_ (hpos i (Finset.mem_range.1 hi))
          by_cases hin : (S i ω).2 ∈ closure (A M Rn)
          · rw [Set.indicator_of_mem hin, Pi.one_apply, mul_one]
            have := hAcl M Rn _ (hyω i) hin z hz hRn'
            linarith only [this]
          · rw [Set.indicator_of_notMem hin, mul_zero, add_zero]
            exact hB z hz hR0 _ (hyω i)
        have hsum2 : ∑ i ∈ Finset.range N, W ω x N i * (B + ((M:ℝ) - B) *
            Set.indicator (closure (A M Rn)) (1 : EuclideanSpace ℝ (Fin dy) → ℝ) (S i ω).2) =
            B + ((M:ℝ) - B) * w := by
          rw [hw, Finset.mul_sum]
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, hsum, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hfnW]
        have key := Finset.sum_le_sum hterm
        rw [hsum2] at key
        have h1 : ((M:ℝ) - B) * (p / 2) ≤ ((M:ℝ) - B) * w := mul_le_mul_of_nonneg_left hN.le hMB0
        have h2 : |v - B| ≤ ((M:ℝ) - B) * (p / 2) := by
          have := mul_le_mul_of_nonneg_right hMB (show 0 ≤ p / 2 by positivity)
          have e : 2 * |v - B| / p * (p / 2) = |v - B| := by field_simp
          rw [e] at this; exact this
        linarith only [key, h1, h2, le_abs_self (v - B)]
      have hA : ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ.map Prod.fst),
          (∀ᶠ N in atTop, (prescription (.local K) C δ c Z S N ω x).Nonempty) ∧
          ∀ zN : ℕ → EuclideanSpace ℝ (Fin dz),
            (∀ᶠ N in atTop, zN N ∈ prescription (.local K) C δ c Z S N ω x) →
              (∀ zstar ∈ PrescAnalytics.KNN.optSet μ c Z x,
                Tendsto (fun N => PrescAnalytics.KNN.condCost μ c (zN N) x) atTop
                  (𝓝 (PrescAnalytics.KNN.condCost μ c zstar x))) ∧
              Tendsto (fun N => Metric.infDist (zN N) (PrescAnalytics.KNN.optSet μ c Z x))
                atTop (𝓝 0) := by
        filter_upwards [hH2, hH1', hH3, hH4] with ω h2 h1' h3' h4'
        filter_upwards [hH1, h1', h3', h4', h3opt] with x e1 e1' e3 e4 eopt
        simp only [hpre]
        exact lemA Z D hZc hDZ hZD (fn ω x) (F x) e1 e1' (h2 x) e3 e4 _ rfl eopt
      refine ⟨?_, ?_⟩
      · filter_upwards [hA] with ω hω
        filter_upwards [hω, h3opt] with x hx hopt
        exact ⟨hopt, hx.1, fun zN hzN => (hx.2 zN hzN).1⟩
      · filter_upwards [hA] with ω hω
        filter_upwards [hω, h3opt] with x hx hopt
        exact ⟨hopt, hx.1, fun zN hzN => (hx.2 zN hzN).2⟩
