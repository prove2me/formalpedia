-- Prove2me | solution 1 for StochApproxDyn.WeakAPT.Supplement.expansionRate_eq_sInf_lyapunovExponent
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:03.192251+00:00
-- url     : https://prove2.me/submissions/4fa86674-7061-4569-abfd-fcea61a0881b

import Mathlib
import Definitions.hex_fb.hex_2b.Def_StochApproxDyn_WeakAPT_InvariantMeasures
import Definitions.hex_a9.hex_e9.Def_StochApproxDyn_WeakAPT_Supplement_ExpansionRate

open scoped NNReal ENNReal Manifold
open Bundle MeasureTheory Filter

open StochApproxDyn
open StochApproxDyn.WeakAPT
open StochApproxDyn.WeakAPT.Supplement

/-- Theorem 8.12 (Benaïm 1999, p. 44; due to Schreiber 1997). Let `Φ` be a `C¹` flow on a
Riemannian manifold `M` (§8.2, p. 40) and `K ⊆ M` a compact positively invariant set. Then the
expansion rate `ℰ(Φ, K) = lim_{t → ∞} (1/t) log EC(Φ_t, K)` exists and equals
`inf_μ λ₁(μ)`, the infimum of the smallest Lyapounov exponent over all ergodic (continuous-time)
invariant probability measures `μ` with support in `K`. Both sides are taken in `EReal`, so that
`K = ∅` gives `+∞ = inf ∅`. -/
theorem solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    (Φ : Flow ℝ M) (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M => Φ p.1 p.2))
    (K : Set M) (hK : IsCompact K) (hKinv : ∀ t : ℝ, 0 ≤ t → Φ t '' K ⊆ K) :
    Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : EReal) * ENNReal.log (expansionConstant I Φ K t)) atTop
      (nhds (sInf {lam : EReal | ∃ μ : ProbabilityMeasure M,
        IsErgodicSupportedIn Φ K μ ∧ IsSmallestLyapunovExponent I Φ μ lam})) := by
          have A1 (X : Type u_3) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (T : X → X) (hT : Continuous T) (F : ℕ → X → ℝ) (hF : ∀ n, Continuous (F n)) (hsub : ∀ m n x, F (m+n) x ≤ F m x + F n (T^[m] x)) (hx : ∀ n, ∃ x, 0 ≤ F n x) : ∃ ν : ProbabilityMeasure X, MeasurePreserving T (ν : Measure X) (ν : Measure X) ∧ ∀ n, 0 ≤ ∫ x, F n x ∂(ν : Measure X) := by
            have emp : ∀ (n : ℕ) (x : X), ∃ ν : ProbabilityMeasure X, ∀ φ : X → ℝ, Continuous φ →
                ∫ y, φ y ∂(ν : Measure X) = ((n+1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), φ (T^[j] x) := by
              intro n x
              refine ⟨⟨(((n+1 : ℕ) : ℝ≥0)⁻¹) • ∑ j ∈ Finset.range (n+1), Measure.dirac (T^[j] x), ⟨?_⟩⟩, ?_⟩
              · simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ, Finset.sum_const, Finset.card_range]
                rw [ENNReal.smul_def, ENNReal.coe_inv (by positivity)]
                simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
                have : ((((n+1:ℕ) : ℝ≥0)) : ℝ≥0∞) = ((n+1 : ℕ) : ℝ≥0∞) := by norm_cast
                rw [this]
                exact ENNReal.inv_mul_cancel (by simp) (by exact ENNReal.natCast_ne_top _)
              · intro φ hφ
                simp only [ProbabilityMeasure.coe_mk]
                rw [integral_smul_nnreal_measure, integral_finsetSum_measure]
                · simp [NNReal.smul_def]
                · intro i _
                  exact (integrable_dirac (by simp))
            choose x hx using hx
            choose em hem using emp
            have hXne : Nonempty X := ⟨x 0⟩
            let U : Ultrafilter ℕ := hyperfilter ℕ
            have hUle : (U : Filter ℕ) ≤ atTop := by
              rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
            obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map (fun n => em n (x n))) (by simp)
            have hlim : ∀ φ : X → ℝ, Continuous φ → Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), φ (T^[j] (x n))) U (nhds (∫ y, φ y ∂(ν : Measure X))) := by
              intro φ hφ
              have h1 : Tendsto (fun n => em n (x n)) U (nhds ν) := hν
              have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1)
                (BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩)
              simpa [hem _ _ φ hφ] using h2
            have hbd : ∀ φ : X → ℝ, Continuous φ → ∃ C, 0 ≤ C ∧ ∀ y, |φ y| ≤ C := by
              intro φ hφ
              obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
              exact ⟨max C 0, le_max_right _ _, fun y => le_trans (hC y trivial) (le_max_left _ _)⟩
            have hzero : ∀ C : ℝ, Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹ * C) U (nhds 0) := by
              intro C
              have : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹ * C) atTop (nhds (0 * C)) := by
                refine Tendsto.mul_const C ?_
                have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
                simpa using this
              rw [zero_mul] at this
              exact this.mono_left hUle
            refine ⟨ν, ⟨hT.measurable, ?_⟩, ?_⟩
            · haveI : IsProbabilityMeasure ((ν : Measure X).map T) := Measure.isProbabilityMeasure_map hT.measurable.aemeasurable
              refine ext_of_forall_integral_eq_of_IsFiniteMeasure ?_
              intro f
              rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
              obtain ⟨C, hC0, hC⟩ := hbd f f.continuous
              have h1 := (hlim (fun y => f (T y)) (f.continuous.comp hT)).sub (hlim f f.continuous)
              have h2 := squeeze_zero_norm (t₀ := (U : Filter ℕ)) (f := fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), f (T (T^[j] (x n))) - ((n+1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), f (T^[j] (x n))) (a := fun n : ℕ => ((n+1 : ℕ) : ℝ)⁻¹ * (2 * C)) (by
                intro n
                rw [← mul_sub, ← Finset.sum_sub_distrib]
                have : ∑ j ∈ Finset.range (n+1), (f (T (T^[j] (x n))) - f (T^[j] (x n))) = f (T^[n+1] (x n)) - f (x n) := by
                  have := Finset.sum_range_sub (fun j => f (T^[j] (x n))) (n+1)
                  simpa [Function.iterate_succ_apply'] using this
                rw [this, norm_mul, Real.norm_of_nonneg (by positivity)]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [Real.norm_eq_abs]
                have a1 := abs_le.1 (hC (T^[n+1] (x n)))
                have a2 := abs_le.1 (hC (x n))
                rw [abs_le]; constructor <;> linarith) (hzero _)
              have h3 := tendsto_nhds_unique h1 h2
              linarith
            · intro m
              have hbd' : ∃ D, 0 ≤ D ∧ ∀ k ≤ m, ∀ y, |F k y| ≤ D := by
                choose C hC0 hC using fun k => hbd (F k) (hF k)
                refine ⟨∑ k ∈ Finset.range (m+1), C k, Finset.sum_nonneg (fun k _ => hC0 k), fun k hk y => (hC k y).trans ?_⟩
                exact Finset.single_le_sum (f := C) (fun k _ => hC0 k) (Finset.mem_range.2 (by omega))
              obtain ⟨D, hD0, hD⟩ := hbd'
              have key : ∀ n : ℕ, m ≤ n → -(3 * m * D) ≤ ∑ j ∈ Finset.range n, F m (T^[j] (x n)) := by
                intro n hmn
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hmn
                let a : ℕ → ℝ := fun j => F (p + m - j) (T^[j] (x (p+m)))
                have e1 : ∀ j ∈ Finset.range p, a j - a (m + j) ≤ F m (T^[j] (x (p+m))) := by
                  intro j hj
                  have hj := Finset.mem_range.1 hj
                  have := hsub m (p - j) (T^[j] (x (p+m)))
                  rw [← Function.iterate_add_apply] at this
                  have e2 : p + m - j = m + (p - j) := by omega
                  have e3 : p + m - (m + j) = p - j := by omega
                  simp only [a, e2, e3]
                  linarith
                have e4 := Finset.sum_le_sum e1
                rw [Finset.sum_sub_distrib] at e4
                have e5 := Finset.sum_range_add a p m
                have e6 := Finset.sum_range_add a m p
                rw [add_comm m p] at e6
                have e7 : ∑ j ∈ Finset.range m, (-D) ≤ ∑ j ∈ Finset.range m, a j := by
                  refine Finset.sum_le_sum (fun j hj => ?_)
                  have hj := Finset.mem_range.1 hj
                  have := hsub j (p + m - j) (x (p+m))
                  rw [show j + (p + m - j) = p + m by omega] at this
                  have h0 := hx (p+m)
                  have h1 := (abs_le.1 (hD j hj.le (x (p+m)))).2
                  simp only [a]; linarith
                have e8 : ∑ j ∈ Finset.range m, a (p + j) ≤ ∑ j ∈ Finset.range m, D := by
                  refine Finset.sum_le_sum (fun j hj => ?_)
                  exact (abs_le.1 (hD _ (by omega) _)).2
                have e9 : ∑ j ∈ Finset.range m, (-D) ≤ ∑ j ∈ Finset.range m, F m (T^[p + j] (x (p+m))) := by
                  refine Finset.sum_le_sum (fun j hj => ?_)
                  exact (abs_le.1 (hD _ le_rfl _)).1
                rw [Finset.sum_range_add]
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e7 e8 e9
                linarith
              -- shift to n+1
              have key2 : ∀ n : ℕ, m ≤ n → -(3 * m * D) - D ≤ ∑ j ∈ Finset.range (n+1), F m (T^[j] (x n)) := by
                intro n hmn
                rw [Finset.sum_range_succ]
                have := key n hmn
                have := (abs_le.1 (hD m le_rfl (T^[n] (x n)))).1
                linarith
              refine le_of_tendsto_of_tendsto (hzero (-(3 * m * D) - D)) (hlim (F m) (hF m)) ?_
              have : ∀ᶠ n in (U : Filter ℕ), m ≤ n := hUle (eventually_ge_atTop m)
              filter_upwards [this] with n hn
              exact mul_le_mul_of_nonneg_left (key2 n hn) (by positivity)
          have A2 (X : Type u_3) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (T : X → X) (hT : Continuous T) (F : ℕ → X → ℝ) (hF : ∀ n, Continuous (F n)) (hsub : ∀ m n x, F (m+n) x ≤ F m x + F n (T^[m] x)) (hup : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ x, F n x ≤ ε * n)
            (hex : ∃ ν : ProbabilityMeasure X, MeasurePreserving T (ν : Measure X) (ν : Measure X) ∧ ∀ n, 0 ≤ ∫ x, F n x ∂(ν : Measure X)) :
            ∃ ν : ProbabilityMeasure X, Ergodic T (ν : Measure X) ∧ ∀ n, 0 ≤ ∫ x, F n x ∂(ν : Measure X) := by
            clear A1
            let S : Set (ProbabilityMeasure X) := {ν | MeasurePreserving T (ν : Measure X) (ν : Measure X) ∧ ∀ n, 0 ≤ ∫ x, F n x ∂(ν : Measure X)}
            have hint : ∀ (ν : Measure X) [IsFiniteMeasure ν] (φ : X → ℝ), Continuous φ → Integrable φ ν := by
              intro ν _ φ hφ
              exact (BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩).integrable ν
            have hext : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν], (∀ φ : C(X, ℝ), ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) → μ = ν := by
              intro μ ν _ _ h
              exact ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => h f.toContinuousMap)
            have hcont : ∀ φ : X → ℝ, Continuous φ → Continuous (fun ν : ProbabilityMeasure X => ∫ x, φ x ∂(ν : Measure X)) := by
              intro φ hφ
              exact ProbabilityMeasure.continuous_integral_continuousMap (⟨φ, hφ⟩ : C(X, ℝ))
            have hSeq : S = (⋂ φ : C(X, ℝ), {ν : ProbabilityMeasure X | ∫ x, φ (T x) ∂(ν : Measure X) = ∫ x, φ x ∂(ν : Measure X)}) ∩ ⋂ n, {ν : ProbabilityMeasure X | 0 ≤ ∫ x, F n x ∂(ν : Measure X)} := by
              ext ν
              simp only [S, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
              refine and_congr_left (fun _ => ⟨fun h φ => ?_, fun h => ⟨hT.measurable, ?_⟩⟩)
              · conv_rhs => rw [← h.map_eq]
                rw [integral_map hT.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
              · have : IsProbabilityMeasure ((ν : Measure X).map T) := Measure.isProbabilityMeasure_map hT.measurable.aemeasurable
                refine hext _ _ fun φ => ?_
                rw [integral_map hT.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
                exact h φ
            have hScl : IsClosed S := by
              rw [hSeq]
              refine IsClosed.inter (isClosed_iInter fun φ => ?_) (isClosed_iInter fun n => ?_)
              · exact isClosed_eq (hcont _ (φ.continuous.comp hT)) (hcont _ φ.continuous)
              · exact isClosed_le continuous_const (hcont _ (hF n))
            have hScomp : IsCompact S := hScl.isCompact
            let L : ProbabilityMeasure X → (C(X, ℝ) → ℝ) := fun ν φ => ∫ x, φ x ∂(ν : Measure X)
            have hL : Continuous L := continuous_pi fun φ => hcont _ φ.continuous
            obtain ⟨ℓ, hℓ⟩ := (hScomp.image hL).extremePoints_nonempty (Set.Nonempty.image L hex)
            obtain ⟨⟨ν, hνS, rfl⟩, hextr⟩ := mem_extremePoints.1 hℓ
            refine ⟨ν, ⟨hνS.1, ⟨?_⟩⟩, hνS.2⟩
            intro B hB hTB
            by_contra hcon
            rw [eventuallyConst_set'] at hcon
            push Not at hcon
            obtain ⟨hne1, hne2⟩ := hcon
            have hB0 : (ν : Measure X) B ≠ 0 := fun h => hne1 (ae_eq_empty.2 h)
            have hBc0 : (ν : Measure X) Bᶜ ≠ 0 := fun h => hne2 (ae_eq_univ.2 h)
            -- conditional measures
            have cond_inv : ∀ A : Set X, MeasurableSet A → T ⁻¹' A = A → MeasurePreserving T (ProbabilityTheory.cond (ν : Measure X) A) (ProbabilityTheory.cond (ν : Measure X) A) := by
              intro A hA hTA
              refine MeasurePreserving.smul_measure ?_ _
              have := hνS.1.restrict_preimage hA
              rwa [hTA] at this
            let p : ℝ := (ν : Measure X).real B
            let q : ℝ := (ν : Measure X).real Bᶜ
            have hp : 0 < p := by
              simp only [p, measureReal_def]; exact ENNReal.toReal_pos hB0 (measure_ne_top _ _)
            have hq : 0 < q := by
              simp only [q, measureReal_def]; exact ENNReal.toReal_pos hBc0 (measure_ne_top _ _)
            have hpq : p + q = 1 := by
              simp only [p, q]; exact probReal_add_probReal_compl hB
            have hint2 : ∀ A : Set X, MeasurableSet A → ∀ φ : X → ℝ, ∫ x, φ x ∂(ProbabilityTheory.cond (ν : Measure X) A) = ((ν : Measure X).real A)⁻¹ * ∫ x in A, φ x ∂(ν : Measure X) := by
              intro A hA φ
              rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
            let ν1 : ProbabilityMeasure X := ⟨ProbabilityTheory.cond (ν : Measure X) B, ProbabilityTheory.cond_isProbabilityMeasure hB0⟩
            let ν2 : ProbabilityMeasure X := ⟨ProbabilityTheory.cond (ν : Measure X) Bᶜ, ProbabilityTheory.cond_isProbabilityMeasure hBc0⟩
            have hdec : ∀ φ : X → ℝ, Continuous φ → ∫ x, φ x ∂(ν : Measure X) = p * ∫ x, φ x ∂(ν1 : Measure X) + q * ∫ x, φ x ∂(ν2 : Measure X) := by
              intro φ hφ
              simp only [ν1, ν2, ProbabilityMeasure.coe_mk]
              rw [hint2 B hB, hint2 Bᶜ hB.compl]
              change _ = p * (p⁻¹ * _) + q * (q⁻¹ * _)
              rw [mul_inv_cancel_left₀ hp.ne', mul_inv_cancel_left₀ hq.ne']
              exact (integral_add_compl hB (hint _ _ hφ)).symm
            have hface : ∀ (a b : ℝ) (μ1 μ2 : ProbabilityMeasure X), 0 < a → 0 < b → MeasurePreserving T (μ1 : Measure X) (μ1 : Measure X) → (∀ φ : X → ℝ, Continuous φ → ∫ x, φ x ∂(ν : Measure X) = a * ∫ x, φ x ∂(μ1 : Measure X) + b * ∫ x, φ x ∂(μ2 : Measure X)) → ∀ m, 0 ≤ ∫ x, F m x ∂(μ1 : Measure X) := by
              intro a b μ1 μ2 ha hb hinv hd m
              have hiter : ∀ k : ℕ, ∫ x, F ((k+1) * m) x ∂(μ1 : Measure X) ≤ (k+1) * ∫ x, F m x ∂(μ1 : Measure X) := by
                intro k
                induction k with
                | zero => simp
                | succ k ih =>
                  have h1 : ∫ x, F ((k+1+1) * m) x ∂(μ1 : Measure X) ≤ ∫ x, (F ((k+1)*m) x + F m (T^[(k+1)*m] x)) ∂(μ1 : Measure X) := by
                    refine integral_mono (hint _ _ (hF _)) (hint _ _ ((hF _).add ((hF _).comp (hT.iterate _)))) (fun x => ?_)
                    have := hsub ((k+1)*m) m x
                    rwa [← Nat.succ_mul] at this
                  have h2 : ∫ x, F m (T^[(k+1)*m] x) ∂(μ1 : Measure X) = ∫ x, F m x ∂(μ1 : Measure X) := by
                    have h3 := hinv.iterate ((k+1)*m)
                    conv_rhs => rw [← h3.map_eq]
                    rw [integral_map h3.measurable.aemeasurable (hF m).aestronglyMeasurable]
                  have h4 : ∫ x, (F ((k+1)*m) x + F m (T^[(k+1)*m] x)) ∂(μ1 : Measure X) = ∫ x, F ((k+1)*m) x ∂(μ1 : Measure X) + ∫ x, F m (T^[(k+1)*m] x) ∂(μ1 : Measure X) :=
                    integral_add (hint _ _ (hF _)) (hint _ (fun x => F m (T^[(k+1)*m] x)) ((hF _).comp (hT.iterate _)))
                  rw [h4, h2] at h1
                  push_cast
                  linarith
              rcases Nat.eq_zero_or_pos m with hm | hm
              · have h1 := hiter 1
                subst hm
                simp only [mul_zero] at h1
                push_cast at h1
                linarith
              refine le_of_forall_pos_le_add (fun ε hε => ?_)
              have hm' : (0:ℝ) < m := by exact_mod_cast hm
              obtain ⟨n0, hn0⟩ := hup (ε * a / (b * m)) (by positivity)
              have h1 : n0 ≤ (n0+1)*m := by nlinarith
              have h2 : ∫ x, F ((n0+1)*m) x ∂(μ2 : Measure X) ≤ (ε * a / (b * m)) * (((n0+1)*m : ℕ) : ℝ) := by
                have : ∫ x, F ((n0+1)*m) x ∂(μ2 : Measure X) ≤ ∫ x, (ε * a / (b * m)) * (((n0+1)*m : ℕ) : ℝ) ∂(μ2 : Measure X) :=
                  integral_mono (hint _ _ (hF _)) (integrable_const _) (fun x => hn0 _ h1 x)
                simpa using this
              have h3 := hνS.2 ((n0+1)*m)
              rw [hd _ (hF _)] at h3
              have h4 := hiter n0
              have h5 : (ε * a / (b * m)) * (((n0+1)*m : ℕ) : ℝ) = ε * a / b * (n0+1) := by
                push_cast; field_simp
              rw [h5] at h2
              have h6 : b * ∫ x, F ((n0+1)*m) x ∂(μ2 : Measure X) ≤ ε * a * (n0+1) := by
                calc _ ≤ b * (ε * a / b * (n0+1)) := mul_le_mul_of_nonneg_left h2 hb.le
                  _ = _ := by field_simp
              have h7 := mul_le_mul_of_nonneg_left h4 ha.le
              have h8 : 0 ≤ (a * (n0+1)) * (∫ x, F m x ∂(μ1 : Measure X) + ε) := by nlinarith
              exact le_of_mul_le_mul_left (by simpa using h8) (by positivity : 0 < a * ((n0:ℝ)+1))
            have hν1S : ν1 ∈ S := ⟨cond_inv B hB hTB, hface p q ν1 ν2 hp hq (cond_inv B hB hTB) hdec⟩
            have hTBc : T ⁻¹' Bᶜ = Bᶜ := by rw [Set.preimage_compl, hTB]
            have hν2S : ν2 ∈ S := ⟨cond_inv Bᶜ hB.compl hTBc, hface q p ν2 ν1 hq hp (cond_inv Bᶜ hB.compl hTBc) (fun φ hφ => by rw [hdec φ hφ, add_comm])⟩
            have hseg : L ν ∈ openSegment ℝ (L ν1) (L ν2) := by
              refine ⟨p, q, hp, hq, hpq, ?_⟩
              ext φ
              simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact (hdec _ φ.continuous).symm
            have h1 := (hextr _ ⟨ν1, hν1S, rfl⟩ _ ⟨ν2, hν2S, rfl⟩ hseg)
            have h2 : (ν2 : Measure X) = (ν : Measure X) := hext _ _ (fun φ => congrFun h1.2 φ)
            apply hB0
            rw [← h2]
            simp only [ν2, ProbabilityMeasure.coe_mk]
            rw [ProbabilityTheory.cond_apply hB.compl]
            simp
          have A3 (X : Type u_3) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (T : X → X) (hT : Continuous T) (F : ℕ → X → ℝ) (hF : ∀ n, Continuous (F n)) (hsub : ∀ m n x, F (m+n) x ≤ F m x + F n (T^[m] x)) (hup : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ x, F n x ≤ ε * n)
            (ν : ProbabilityMeasure X) (herg : Ergodic T (ν : Measure X)) (hpos : ∀ n, 0 ≤ ∫ x, F n x ∂(ν : Measure X)) :
            ∀ᵐ x ∂(ν : Measure X), Tendsto (fun n : ℕ => F n x / n) atTop (nhds 0) := by
            clear A1 A2
            have hint : ∀ (ν : Measure X) [IsFiniteMeasure ν] (φ : X → ℝ), Continuous φ → Integrable φ ν := by
              intro ν _ φ hφ
              exact (BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩).integrable ν
            have hbd : ∀ φ : X → ℝ, Continuous φ → ∃ C, 0 ≤ C ∧ ∀ y, |φ y| ≤ C := by
              intro φ hφ
              obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
              exact ⟨max C 0, le_max_right _ _, fun y => le_trans (hC y trivial) (le_max_left _ _)⟩
            -- main claim
            have main : ∀ δ : ℝ, 0 < δ → ∀ᵐ x ∂(ν : Measure X), ¬ ∃ k : ℕ, ∃ᶠ n : ℕ in atTop, F n x ≤ -(δ + 1/((k:ℝ)+1)) * n := by
              intro δ hδ
              let A : Set X := {x | ∃ k : ℕ, ∃ᶠ n : ℕ in atTop, F n x ≤ -(δ + 1/((k:ℝ)+1)) * n}
              have hAeq : A = ⋃ k : ℕ, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), {x | F n x ≤ -(δ + 1/((k:ℝ)+1)) * n} := by
                ext x
                simp only [A, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, frequently_atTop, exists_prop, ge_iff_le]
              have hAm : MeasurableSet A := by
                rw [hAeq]
                refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => ?_
                exact measurableSet_le (hF n).measurable measurable_const
              obtain ⟨C1, hC10, hC1⟩ := hbd (F 1) (hF 1)
              have hTA : T ⁻¹' A ⊆ A := by
                rintro x ⟨k, hk⟩
                refine ⟨k+1, ?_⟩
                have hgap : (0:ℝ) < 1/((k:ℝ)+1) - 1/((k+1:ℕ)+1:ℝ) := by
                  push_cast
                  rw [sub_pos]
                  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
                obtain ⟨n0, hn0⟩ := exists_nat_gt ((C1 + (δ + 1/((k+1:ℕ)+1:ℝ))) / (1/((k:ℝ)+1) - 1/((k+1:ℕ)+1:ℝ)))
                rw [frequently_atTop] at hk ⊢
                intro N
                obtain ⟨n, hn, hle⟩ := hk (max N n0)
                refine ⟨n+1, by have := le_max_left N n0; omega, ?_⟩
                have h1 := hsub 1 n x
                rw [add_comm 1 n] at h1
                simp only [Function.iterate_one] at h1
                have h2 := (abs_le.1 (hC1 x)).2
                rw [div_lt_iff₀ hgap] at hn0
                have h3 : (n0:ℝ) ≤ n := by exact_mod_cast (le_max_right N n0).trans hn
                have h4 := mul_le_mul_of_nonneg_right h3 hgap.le
                push_cast at *
                nlinarith
              rcases herg.ae_empty_or_univ_of_preimage_ae_le hAm.nullMeasurableSet (Filter.Eventually.of_forall hTA) with h0 | h1
              · have : (ν : Measure X) A = 0 := ae_eq_empty.1 h0
                exact (measure_eq_zero_iff_ae_notMem.1 this)
              · exfalso
                let G : ℕ → Set X := fun N => {x | ∃ n, 1 ≤ n ∧ n ≤ N ∧ F n x ≤ -δ * n}
                have hGm : ∀ N, MeasurableSet (G N) := by
                  intro N
                  have : G N = ⋃ n : ℕ, ⋃ (_ : 1 ≤ n ∧ n ≤ N), {x | F n x ≤ -δ * n} := by
                    ext x; simp only [G, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, and_assoc]
                  rw [this]
                  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => measurableSet_le (hF n).measurable measurable_const
                have hGU : A ⊆ ⋃ N, G N := by
                  rintro x ⟨k, hk⟩
                  rw [frequently_atTop] at hk
                  obtain ⟨n, hn, hle⟩ := hk 1
                  refine Set.mem_iUnion.2 ⟨n, n, hn, le_rfl, hle.trans ?_⟩
                  have : (0:ℝ) ≤ 1/((k:ℝ)+1) := by positivity
                  have : (0:ℝ) ≤ n := by positivity
                  nlinarith
                have hGlim : Tendsto (fun N => (ν : Measure X).real (G N)ᶜ) atTop (nhds 0) := by
                  have hmono : Antitone (fun N => (G N)ᶜ) := by
                    intro a b hab
                    refine Set.compl_subset_compl.2 ?_
                    rintro x ⟨n, h1, h2, h3⟩
                    exact ⟨n, h1, h2.trans hab, h3⟩
                  have h2 := tendsto_measure_iInter_atTop (μ := (ν : Measure X)) (fun N => (hGm N).compl.nullMeasurableSet) hmono ⟨0, measure_ne_top _ _⟩
                  have h3 : (ν : Measure X) (⋂ N, (G N)ᶜ) = 0 := by
                    rw [← Set.compl_iUnion]
                    exact measure_mono_null (Set.compl_subset_compl.2 hGU) (ae_eq_univ.1 h1)
                  rw [h3] at h2
                  have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
                  simpa [measureReal_def, Function.comp_def] using h4
                have hcomb : ∀ N : ℕ, 1 ≤ N → δ ≤ (C1 + δ) * (ν : Measure X).real (G N)ᶜ := by
                  intro N hN
                  have hbd' : ∃ D, 0 ≤ D ∧ ∀ k ≤ N, ∀ y, F k y ≤ D := by
                    choose C hC0 hC using fun k => hbd (F k) (hF k)
                    refine ⟨∑ k ∈ Finset.range (N+1), C k, Finset.sum_nonneg (fun k _ => hC0 k), fun k hk y => ((abs_le.1 (hC k y)).2).trans ?_⟩
                    exact Finset.single_le_sum (f := C) (fun k _ => hC0 k) (Finset.mem_range.2 (by omega))
                  obtain ⟨D, hD0, hD⟩ := hbd'
                  let ind : X → ℝ := (G N)ᶜ.indicator (fun _ => 1)
                  have hind0 : ∀ y, 0 ≤ ind y := fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
                  have claim : ∀ m : ℕ, ∀ x, F m x ≤ D + δ * N - δ * m + (C1 + δ) * ∑ i ∈ Finset.range m, ind (T^[i] x) := by
                    intro m
                    induction m using Nat.strong_induction_on with
                    | _ m ih =>
                      intro x
                      have hs0 : ∀ m' : ℕ, ∀ y, 0 ≤ ∑ i ∈ Finset.range m', ind (T^[i] y) := fun m' y => Finset.sum_nonneg fun i _ => hind0 _
                      by_cases hmN : m ≤ N
                      · have h1 := hD m hmN x
                        have h2 := mul_nonneg (by linarith : 0 ≤ C1 + δ) (hs0 m x)
                        have h3 : (m:ℝ) ≤ N := by exact_mod_cast hmN
                        nlinarith
                      · by_cases hx : x ∈ G N
                        · obtain ⟨n, hn1, hnN, hle⟩ := hx
                          have h1 := hsub n (m - n) x
                          rw [show n + (m - n) = m by omega] at h1
                          have h2 := ih (m - n) (by omega) (T^[n] x)
                          have h3 : ∑ i ∈ Finset.range (m - n), ind (T^[i] (T^[n] x)) ≤ ∑ i ∈ Finset.range m, ind (T^[i] x) := by
                            have h4 := Finset.sum_range_add (fun i => ind (T^[i] x)) n (m-n)
                            rw [show n + (m - n) = m by omega] at h4
                            rw [h4]
                            have h5 : ∑ i ∈ Finset.range (m - n), ind (T^[i] (T^[n] x)) = ∑ i ∈ Finset.range (m - n), ind (T^[n + i] x) := by
                              refine Finset.sum_congr rfl fun i _ => ?_
                              rw [← Function.iterate_add_apply, add_comm]
                            rw [h5]
                            have := hs0 n x
                            linarith
                          have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ C1 + δ)
                          have h7 : ((m - n : ℕ) : ℝ) = m - n := by rw [Nat.cast_sub (by omega)]
                          rw [h7] at h2
                          nlinarith
                        · have hx1 : ind x = 1 := Set.indicator_of_mem (by exact hx) _
                          obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
                          have h1 := hsub 1 p x
                          rw [add_comm 1 p] at h1
                          have h2 := ih p (by omega) (T x)
                          have h3 := (abs_le.1 (hC1 x)).2
                          rw [Finset.sum_range_succ']
                          simp only [Function.iterate_one, Function.iterate_succ_apply, Function.iterate_zero, id] at h1 ⊢
                          rw [hx1]
                          push_cast
                          linarith
                  have hindint : Integrable ind (ν : Measure X) := (integrable_const (1:ℝ)).indicator (hGm N).compl
                  have hindT : ∀ i : ℕ, ∫ x, ind (T^[i] x) ∂(ν : Measure X) = (ν : Measure X).real (G N)ᶜ := by
                    intro i
                    have h3 := herg.toMeasurePreserving.iterate i
                    have h4 : ∫ x, ind x ∂(ν : Measure X) = (ν : Measure X).real (G N)ᶜ := by
                      simp only [ind]
                      rw [integral_indicator (hGm N).compl]; simp
                    rw [← h4]
                    conv_rhs => rw [← h3.map_eq]
                    rw [integral_map h3.measurable.aemeasurable]
                    rw [h3.map_eq]; exact hindint.aestronglyMeasurable
                  have hindTi : ∀ i : ℕ, Integrable (fun x => ind (T^[i] x)) (ν : Measure X) := by
                    intro i
                    exact (herg.toMeasurePreserving.iterate i).integrable_comp_of_integrable hindint
                  have hm : ∀ m : ℕ, 0 ≤ D + δ * N - δ * m + (C1 + δ) * (m * (ν : Measure X).real (G N)ᶜ) := by
                    intro m
                    have h1 : ∫ x, F m x ∂(ν : Measure X) ≤ ∫ x, (D + δ * N - δ * m + (C1 + δ) * ∑ i ∈ Finset.range m, ind (T^[i] x)) ∂(ν : Measure X) := by
                      refine integral_mono (hint _ _ (hF m)) ?_ (claim m)
                      exact (integrable_const _).add ((integrable_finset_sum _ fun i _ => hindTi i).const_mul _)
                    have h2 : ∫ x, (D + δ * N - δ * m + (C1 + δ) * ∑ i ∈ Finset.range m, ind (T^[i] x)) ∂(ν : Measure X) = D + δ * N - δ * m + (C1 + δ) * (m * (ν : Measure X).real (G N)ᶜ) := by
                      rw [integral_add (integrable_const _) ((integrable_finset_sum _ fun i _ => hindTi i).const_mul _), integral_const_mul, integral_finset_sum _ (fun i _ => hindTi i)]
                      simp [hindT]
                    rw [h2] at h1
                    exact (hpos m).trans h1
                  by_contra hcon
                  push Not at hcon
                  obtain ⟨m, hm'⟩ := exists_nat_gt ((D + δ * N) / (δ - (C1 + δ) * (ν : Measure X).real (G N)ᶜ))
                  rw [div_lt_iff₀ (by linarith)] at hm'
                  have := hm m
                  nlinarith
                have hl2 : Tendsto (fun N => (C1 + δ) * (ν : Measure X).real (G N)ᶜ) atTop (nhds ((C1 + δ) * 0)) := hGlim.const_mul _
                have := ge_of_tendsto hl2 (by filter_upwards [eventually_ge_atTop 1] with N hN using hcomb N hN)
                linarith
            have main2 : ∀ᵐ x ∂(ν : Measure X), ∀ j : ℕ, ¬ ∃ k : ℕ, ∃ᶠ n : ℕ in atTop, F n x ≤ -(1/((j:ℝ)+1) + 1/((k:ℝ)+1)) * n :=
              ae_all_iff.2 fun j => main _ (by positivity)
            filter_upwards [main2] with x hx
            rw [Metric.tendsto_atTop']
            intro ε hε
            obtain ⟨j, hj⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
            obtain ⟨n0, hn0⟩ := hup (ε/2) (by linarith)
            have h1 := hx j
            push Not at h1
            have h2 := h1 j
            obtain ⟨n1, hn1⟩ := eventually_atTop.1 h2
            refine ⟨max n0 n1, fun n hn => ?_⟩
            have hn' := max_lt_iff.1 hn
            have hnpos : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hn
            have h3 := hn0 n hn'.1.le x
            have h4 := hn1 n hn'.2.le
            rw [Real.dist_eq, sub_zero, abs_lt]
            constructor
            · rw [lt_div_iff₀ hnpos]; nlinarith
            · rw [div_lt_iff₀ hnpos]; nlinarith
          have B1
              {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
              {H : Type u_2} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
              {M : Type u_3} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
              [ChartedSpace H M] [IsManifold I 1 M]
              [RiemannianBundle (fun x : M => TangentSpace I x)]
              [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
              (Φ : Flow ℝ M) (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M => Φ p.1 p.2)) :
              Continuous (fun q : ℝ × TangentBundle I M => (⟨Φ q.1 q.2.1, mfderiv I I (Φ q.1) q.2.1 q.2.2⟩ : TangentBundle I M)) := by
            clear A1 A2 A3
            have h1 := hΦ.continuous_tangentMap le_rfl
            have h2 : Continuous (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ I M).symm :=
              (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
            have h3 : Continuous (fun q : ℝ × TangentBundle I M => ((⟨q.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ), q.2)) := by
              refine Continuous.prodMk ?_ continuous_snd
              have : Continuous (fun t : ℝ => (⟨t, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
                (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (n := 0) (IB := 𝓘(ℝ, ℝ))).continuous
              exact this.comp continuous_fst
            have h4 := h1.comp (h2.comp h3)
            refine h4.congr ?_
            rintro ⟨t, x, v⟩
            have hc : (Φ t : M → M) = (fun p : ℝ × M => Φ p.1 p.2) ∘ (fun x => (t, x)) := rfl
            have e1 : mfderiv I I (Φ t) x = (mfderiv (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M => Φ p.1 p.2) (t, x)).comp ((0 : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t).prod (ContinuousLinearMap.id ℝ (TangentSpace I x))) := by
              have hd : HasMFDerivAt I (𝓘(ℝ, ℝ).prod I) (fun x : M => (t, x)) x ((0 : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t).prod (ContinuousLinearMap.id ℝ (TangentSpace I x))) :=
                (hasMFDerivAt_const t x).prodMk (hasMFDerivAt_id x)
              exact (((hΦ.mdifferentiable one_ne_zero (t, x)).hasMFDerivAt).comp x hd).mfderiv
            simp only [e1]
            rfl
          have G1
              {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
              {H : Type u_2} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
              {M : Type u_3} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
              [ChartedSpace H M] [IsManifold I 1 M]
              [RiemannianBundle (fun x : M => TangentSpace I x)]
              [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] :
              ∀ (x y z : M) (L : TangentSpace I x →L[ℝ] TangentSpace I y) (L' : TangentSpace I y →L[ℝ] TangentSpace I z),
                minNorm L' * minNorm L ≤ minNorm (L'.comp L) := by
            clear A1 A2 A3 B1
            intro x y z L L'
            refine le_iInf fun v => le_iInf fun hv => ?_
            have h1 : minNorm L ≤ ‖L v‖ₑ := iInf_le_of_le v (iInf_le _ hv)
            by_cases h0 : L v = 0
            · rw [h0, enorm_zero, le_zero_iff] at h1
              rw [h1, mul_zero]; simp
            · have hn : ‖L v‖ ≠ 0 := norm_ne_zero_iff.2 h0
              have h2 : minNorm L' ≤ ‖L' (‖L v‖⁻¹ • L v)‖ₑ := iInf_le_of_le (‖L v‖⁻¹ • L v) (iInf_le _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]))
              refine (mul_le_mul' h2 h1).trans (le_of_eq ?_)
              rw [map_smul, enorm_smul, mul_comm, ← mul_assoc, ContinuousLinearMap.comp_apply]
              have : ‖L v‖ₑ * ‖‖L v‖⁻¹‖ₑ = 1 := by
                rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_inv, norm_norm, mul_inv_cancel₀ hn, ENNReal.ofReal_one]
              rw [this, one_mul]
          have G2
              {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
              {H : Type u_2} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
              {M : Type u_3} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
              [ChartedSpace H M] [IsManifold I 1 M]
              [RiemannianBundle (fun x : M => TangentSpace I x)]
              [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] :
              ∀ (x y : M) (L : TangentSpace I x →L[ℝ] TangentSpace I y) (σ : E ≃ₗ[ℝ] TangentSpace I x) (r : Metric.sphere (0:E) 1 → ℝ),
                (∀ w, r w = ‖L (σ (w:E))‖ / ‖σ (w:E)‖) → Continuous r → (∀ v, L v = 0 → v = 0) →
                0 < sInf (r '' Set.univ) ∧ minNorm L = ENNReal.ofReal (sInf (r '' Set.univ)) := by
            clear A1 A2 A3 B1 G1
            intro x y L σ r hr hrc hL
            have hne : (Set.univ : Set (Metric.sphere (0:E) 1)).Nonempty := by
              obtain ⟨w, hw⟩ := (NormedSpace.sphere_nonempty (x := (0:E)) (r := 1)).2 zero_le_one
              exact ⟨⟨w, hw⟩, trivial⟩
            have : CompactSpace (Metric.sphere (0:E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
            obtain ⟨w0, -, hw0, hmin⟩ := isCompact_univ.exists_sInf_image_eq_and_le hne hrc.continuousOn
            have hsne : ∀ w : Metric.sphere (0:E) 1, σ (w:E) ≠ 0 := by
              intro w h
              have h1 : (w:E) = 0 := by simpa using h
              have h2 := mem_sphere_zero_iff_norm.1 w.2
              rw [h1, norm_zero] at h2; exact zero_ne_one h2
            have hspos : ∀ w : Metric.sphere (0:E) 1, 0 < ‖σ (w:E)‖ := fun w => norm_pos_iff.2 (hsne w)
            rw [hw0]
            refine ⟨?_, le_antisymm ?_ ?_⟩
            · rw [hr]; exact div_pos (norm_pos_iff.2 fun h => hsne w0 (hL _ h)) (hspos w0)
            · refine iInf_le_of_le (‖σ (w0:E)‖⁻¹ • σ (w0:E)) (iInf_le_of_le ?_ ?_)
              · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hspos w0).ne']
              · rw [map_smul, ← ofReal_norm, norm_smul, norm_inv, norm_norm, hr, div_eq_inv_mul]
            · refine le_iInf fun v => le_iInf fun hv => ?_
              obtain ⟨u, rfl⟩ := σ.surjective v
              have hu : u ≠ 0 := by rintro rfl; rw [map_zero, norm_zero] at hv; exact zero_ne_one hv
              have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
              let w : Metric.sphere (0:E) 1 := ⟨‖u‖⁻¹ • u, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun]⟩
              have h1 := hmin w trivial
              have h2 : r w = ‖L (σ u)‖ := by
                rw [hr]
                simp only [w]
                rw [map_smul, map_smul, norm_smul, norm_smul, norm_inv, norm_norm, hv, mul_one, mul_comm, mul_div_assoc, div_self (inv_ne_zero hun), mul_one]
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (h1.trans h2.le)
          have G3
              {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
              {H : Type u_2} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
              {M : Type u_3} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
              [ChartedSpace H M] [IsManifold I 1 M]
              [RiemannianBundle (fun x : M => TangentSpace I x)]
              [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
              (Φ : Flow ℝ M) (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M => Φ p.1 p.2)) :
              (∀ (s t : ℝ) (x : M), mfderiv I I (Φ (s + t)) x = (mfderiv I I (Φ t) (Φ s x)).comp (mfderiv I I (Φ s) x)) ∧
              ∃ mm : ℝ × M → ℝ, Continuous mm ∧ (∀ p, 0 < mm p) ∧ ∀ p : ℝ × M, minNorm (mfderiv I I (Φ p.1) p.2) = ENNReal.ofReal (mm p) := by
            clear A1 A2 A3 G1
            have hdiff : ∀ t : ℝ, MDifferentiable I I (Φ t) := by
              intro t x
              have h := (hΦ.mdifferentiable one_ne_zero (t, x)).comp x ((mdifferentiableAt_const (c := t)).prodMk mdifferentiableAt_id)
              exact h
            have hchain : ∀ (s t : ℝ) (x : M), mfderiv I I (Φ (s + t)) x = (mfderiv I I (Φ t) (Φ s x)).comp (mfderiv I I (Φ s) x) := by
              intro s t x
              have h1 : (Φ (s+t) : M → M) = Φ t ∘ Φ s := by
                ext y; rw [add_comm]; exact Φ.map_add t s y
              rw [h1]
              exact mfderiv_comp x (hdiff t _) (hdiff s x)
            refine ⟨hchain, ?_⟩
            have hinj : ∀ (t : ℝ) (x : M) (v : TangentSpace I x), mfderiv I I (Φ t) x v = 0 → v = 0 := by
              intro t x v hv
              have h1 := hchain t (-t) x
              have h2 : (Φ (t + -t) : M → M) = id := by
                ext y; rw [add_neg_cancel]; exact Φ.map_zero_apply y
              have h3 : mfderiv I I (Φ (t + -t)) x v = 0 := by
                rw [h1]
                change (mfderiv I I (Φ (-t)) (Φ t x)) (mfderiv I I (Φ t) x v) = 0
                rw [hv]; exact map_zero _
              have h4 : HasMFDerivAt I I (Φ (t + -t)) x (ContinuousLinearMap.id ℝ (TangentSpace I x)) := by
                rw [h2]; exact hasMFDerivAt_id x
              rw [h4.mfderiv] at h3
              exact h3
            have hN : Continuous (fun w : TangentBundle I M => ‖w.2‖) := by
              have h1 : Continuous (fun w : TangentBundle I M => inner ℝ w.2 w.2) :=
                Continuous.inner_bundle (F := E) (E := fun x : M => TangentSpace I x) (b := fun w : TangentBundle I M => w.1) (v := fun w => w.2) (w := fun w => w.2) continuous_id continuous_id
              have h2 : (fun w : TangentBundle I M => ‖w.2‖) = fun w : TangentBundle I M => √(inner ℝ w.2 w.2) := by
                ext w; exact norm_eq_sqrt_real_inner w.2
              rw [h2]; exact Real.continuous_sqrt.comp h1
            have hB := B1 I Φ hΦ
            -- local description
            have hloc : ∀ x0 : M, ∃ f : {p : ℝ × M // p.2 ∈ (trivializationAt E (TangentSpace I) x0).baseSet} → Metric.sphere (0:E) 1 → ℝ, Continuous (Function.uncurry f) ∧ ∀ p, 0 < sInf (f p '' Set.univ) ∧ minNorm (mfderiv I I (Φ p.1.1) p.1.2) = ENNReal.ofReal (sInf (f p '' Set.univ)) := by
              intro x0
              let e := trivializationAt E (TangentSpace I) x0
              let σ : ∀ x : M, x ∈ e.baseSet → (E ≃ₗ[ℝ] TangentSpace I x) := fun x hx => (e.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv
              let Y := {p : ℝ × M // p.2 ∈ e.baseSet}
              have hσc : Continuous (fun z : Y × Metric.sphere (0:E) 1 => (⟨z.1.1.2, σ z.1.1.2 z.1.2 (z.2:E)⟩ : TangentBundle I M)) := by
                have h1 : ContinuousOn (fun z : M × E => (⟨z.1, e.symm z.1 z.2⟩ : TangentBundle I M)) (e.baseSet ×ˢ Set.univ) := e.continuousOn_symm
                have h2 : Continuous (fun z : Y × Metric.sphere (0:E) 1 => (z.1.1.2, (z.2:E))) := (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk (continuous_subtype_val.comp continuous_snd)
                exact h1.comp_continuous h2 (fun z => ⟨z.1.2, trivial⟩)
              have hσ0 : ∀ z : Y × Metric.sphere (0:E) 1, ‖σ z.1.1.2 z.1.2 (z.2:E)‖ ≠ 0 := by
                intro z h
                have h0 : σ z.1.1.2 z.1.2 (z.2:E) = 0 := norm_eq_zero.1 h
                have h1 : (z.2:E) = 0 := (LinearEquiv.map_eq_zero_iff _).1 h0
                have h2 := mem_sphere_zero_iff_norm.1 z.2.2
                rw [h1, norm_zero] at h2; exact zero_ne_one h2
              let f : Y → Metric.sphere (0:E) 1 → ℝ := fun p w => ‖mfderiv I I (Φ p.1.1) p.1.2 (σ p.1.2 p.2 (w:E))‖ / ‖σ p.1.2 p.2 (w:E)‖
              have hf : Continuous (Function.uncurry f) := by
                have h1 : Continuous (fun z : Y × Metric.sphere (0:E) 1 => ‖mfderiv I I (Φ z.1.1.1) z.1.1.2 (σ z.1.1.2 z.1.2 (z.2:E))‖) := by
                  have h2 : Continuous (fun z : Y × Metric.sphere (0:E) 1 => (z.1.1.1, (⟨z.1.1.2, σ z.1.1.2 z.1.2 (z.2:E)⟩ : TangentBundle I M))) :=
                    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst) : Continuous (fun z : Y × Metric.sphere (0:E) 1 => z.1.1.1)).prodMk hσc
                  exact hN.comp (hB.comp h2)
                exact h1.div (hN.comp hσc) hσ0
              refine ⟨f, hf, fun p => ?_⟩
              exact G2 I p.1.2 (Φ p.1.1 p.1.2) (mfderiv I I (Φ p.1.1) p.1.2) (σ p.1.2 p.2) (f p) (fun w => rfl) (show Continuous (f p) from (hf.comp (Continuous.prodMk_right p) : Continuous (Function.uncurry f ∘ (fun w => (p, w))))) (hinj _ _)
            refine ⟨fun p => (minNorm (mfderiv I I (Φ p.1) p.2)).toReal, ?_, ?_, ?_⟩
            · rw [continuous_iff_continuousAt]
              intro p0
              obtain ⟨f, hf, hfp⟩ := hloc p0.2
              have : CompactSpace (Metric.sphere (0:E) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
              have h1 : Continuous (fun p => sInf (f p '' Set.univ)) := isCompact_univ.continuous_sInf hf
              have hopen : IsOpen {p : ℝ × M | p.2 ∈ (trivializationAt E (TangentSpace I) p0.2).baseSet} :=
                (trivializationAt E (TangentSpace I) p0.2).open_baseSet.preimage continuous_snd
              have h2 : ContinuousOn (fun p : ℝ × M => (minNorm (mfderiv I I (Φ p.1) p.2)).toReal) {p : ℝ × M | p.2 ∈ (trivializationAt E (TangentSpace I) p0.2).baseSet} := by
                rw [continuousOn_iff_continuous_restrict]
                refine h1.congr fun p => ?_
                obtain ⟨h3, h4⟩ := hfp p
                change _ = (minNorm (mfderiv I I (Φ p.1.1) p.1.2)).toReal
                rw [h4, ENNReal.toReal_ofReal h3.le]
              exact h2.continuousAt (hopen.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p0.2))
            · intro p
              obtain ⟨f, hf, hfp⟩ := hloc p.2
              obtain ⟨h3, h4⟩ := hfp ⟨p, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.2⟩
              change 0 < (minNorm (mfderiv I I (Φ p.1) p.2)).toReal
              change minNorm (mfderiv I I (Φ p.1) p.2) = _ at h4
              rw [h4, ENNReal.toReal_ofReal h3.le]; exact h3
            · intro p
              obtain ⟨f, hf, hfp⟩ := hloc p.2
              obtain ⟨h3, h4⟩ := hfp ⟨p, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) p.2⟩
              change minNorm (mfderiv I I (Φ p.1) p.2) = _ at h4
              rw [ENNReal.ofReal_toReal]
              rw [h4]; exact ENNReal.ofReal_ne_top
          have A4 {M : Type u_3} [TopologicalSpace M] [SecondCountableTopology M] [TopologicalSpace.MetrizableSpace M] [MeasurableSpace M] [BorelSpace M]
              (Φ : Flow ℝ M) (K : Set M) (hK : IsCompact K) (hKinv : ∀ t : ℝ, 0 ≤ t → Φ t '' K ⊆ K) (C : Set M) (hC : MeasurableSet C)
              (hCinv : ∀ x ∈ K ∩ C, ∀ t ∈ Set.Ioc (0:ℝ) 1, Φ t x ∈ C)
              (ν : ProbabilityMeasure M) (hν : MeasurePreserving (Φ 1) (ν : Measure M) (ν : Measure M))
              (hνK : (ν : Measure M) Kᶜ = 0) (hνC : (ν : Measure M) Cᶜ = 0)
              (herg : ∀ A, MeasurableSet A → Φ 1 ⁻¹' A = A → (ν : Measure M) A = 0 ∨ (ν : Measure M) A = 1) :
              ∃ μ : ProbabilityMeasure M, IsErgodicSupportedIn Φ K μ ∧ (μ : Measure M) Cᶜ = 0 := by
            clear A1 A2 A3 B1 G1 G2 G3
            let m : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)
            have hm : IsProbabilityMeasure m := ⟨by simp [m]⟩
            let g : ℝ × M → M := fun p => Φ p.1 p.2
            have hgc : Continuous g := Φ.cont'
            have hgm : Measurable g := hgc.measurable
            have hprob : IsProbabilityMeasure ((m.prod (ν : Measure M)).map g) := Measure.isProbabilityMeasure_map hgm.aemeasurable
            let μ : ProbabilityMeasure M := ⟨(m.prod (ν : Measure M)).map g, hprob⟩
            have hsupp : ∀ D D0 : Set M, MeasurableSet D → (∀ x ∈ D0, ∀ t ∈ Set.Ioc (0:ℝ) 1, Φ t x ∈ D) → (ν : Measure M) D0ᶜ = 0 → (μ : Measure M) Dᶜ = 0 := by
              intro D D0 hD hDD h0
              simp only [μ, ProbabilityMeasure.coe_mk]
              rw [Measure.map_apply hgm hD.compl]
              have hsub : g ⁻¹' Dᶜ ⊆ ((Set.Ioc (0:ℝ) 1)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ D0ᶜ) := by
                rintro ⟨s, x⟩ hsx
                by_cases hs : s ∈ Set.Ioc (0:ℝ) 1
                · refine Or.inr ⟨trivial, fun hx => hsx (hDD x hx s hs)⟩
                · exact Or.inl ⟨hs, trivial⟩
              refine measure_mono_null hsub (measure_union_null ?_ ?_)
              · rw [Measure.prod_prod]
                have : m (Set.Ioc (0:ℝ) 1)ᶜ = 0 := by
                  simp only [m]
                  rw [Measure.restrict_apply measurableSet_Ioc.compl]; simp
                rw [this, zero_mul]
              · rw [Measure.prod_prod, h0, mul_zero]
            have hperiod : ∀ f : BoundedContinuousFunction M ℝ, Function.Periodic (fun s : ℝ => ∫ x, f (Φ s x) ∂(ν : Measure M)) 1 := by
              intro f s
              have hcs : Continuous (fun x => f (Φ s x)) := f.continuous.comp (Φ.continuous_toFun s)
              have h1 : ∀ x, Φ (s + 1) x = Φ s (Φ 1 x) := fun x => Φ.map_add s 1 x
              simp only [h1]
              have h2 : ∫ x, f (Φ s x) ∂(ν : Measure M) = ∫ x, f (Φ s x) ∂((ν : Measure M).map (Φ 1)) := by rw [hν.map_eq]
              rw [h2, integral_map hν.measurable.aemeasurable hcs.aestronglyMeasurable]
            have hintμ : ∀ f : BoundedContinuousFunction M ℝ, ∫ x, f x ∂(μ : Measure M) = ∫ s in (0:ℝ)..1, ∫ x, f (Φ s x) ∂(ν : Measure M) := by
              intro f
              simp only [μ, ProbabilityMeasure.coe_mk]
              rw [integral_map hgm.aemeasurable f.continuous.aestronglyMeasurable]
              have hi : Integrable (fun p : ℝ × M => f (g p)) (m.prod (ν : Measure M)) :=
                (f.compContinuous ⟨g, hgc⟩).integrable _
              rw [integral_prod _ hi, intervalIntegral.integral_of_le zero_le_one]
            refine ⟨μ, ⟨?_, ?_, ?_⟩, ?_⟩
            · intro t
              have hct : Continuous (Φ (t:ℝ)) := Φ.continuous_toFun _
              change (μ : Measure M).map (Φ (t:ℝ)) = μ
              have : IsProbabilityMeasure ((μ : Measure M).map (Φ (t:ℝ))) := Measure.isProbabilityMeasure_map hct.measurable.aemeasurable
              refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
              rw [integral_map hct.measurable.aemeasurable f.continuous.aestronglyMeasurable]
              have h1 := hintμ (f.compContinuous ⟨Φ (t:ℝ), hct⟩)
              simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h1
              rw [h1, hintμ f]
              have h2 : ∀ (s : ℝ) (x : M), Φ (t:ℝ) (Φ s x) = Φ (s + t) x := fun s x => by rw [add_comm]; exact (Φ.map_add _ _ _).symm
              simp only [h2]
              rw [intervalIntegral.integral_comp_add_right (fun s => ∫ x, f (Φ s x) ∂(ν : Measure M))]
              have h3 := (hperiod f).intervalIntegral_add_eq t 0
              rw [zero_add] at h3
              rw [zero_add, add_comm 1 (t:ℝ)]
              exact h3
            · intro A hA hAinv
              have hpre : ∀ t : ℝ, Φ t ⁻¹' A = A := by
                intro t
                ext x
                constructor
                · intro hx
                  rw [← hAinv (-t)]
                  refine ⟨Φ t x, hx, ?_⟩
                  rw [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply]
                · intro hx
                  change Φ t x ∈ A
                  rw [← hAinv t]; exact ⟨x, hx, rfl⟩
              have : (μ : Measure M) A = (ν : Measure M) A := by
                simp only [μ, ProbabilityMeasure.coe_mk]
                rw [Measure.map_apply hgm hA]
                have h1 : g ⁻¹' A = Set.univ ×ˢ A := by
                  ext ⟨s, x⟩
                  have := Set.ext_iff.1 (hpre s) x
                  simpa [g] using this
                rw [h1, Measure.prod_prod, measure_univ, one_mul]
              rw [this]
              exact herg A hA (hpre 1)
            · exact hsupp K K hK.measurableSet (fun x hx t ht => hKinv t ht.1.le ⟨x, hx, rfl⟩) hνK
            · refine hsupp C (K ∩ C) hC hCinv ?_
              rw [Set.compl_inter]
              exact measure_union_null hνK hνC
          have P1 (g : ℝ → ℝ) (D Λ : ℝ) (hg : ∀ t : ℝ, 0 ≤ t → |g t - g (⌊t⌋₊ : ℝ)| ≤ D)
              (h : Tendsto (fun n : ℕ => g n / n) atTop (nhds Λ)) : Tendsto (fun t : ℝ => t⁻¹ * g t) atTop (nhds Λ) := by
            clear A1 A2 A3 A4 B1 G1 G2 G3
            have h1 : Tendsto (fun t : ℝ => g (⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ)) atTop (nhds Λ) := h.comp tendsto_nat_floor_atTop
            have h2 := h1.mul (tendsto_nat_floor_div_atTop (R := ℝ))
            rw [mul_one] at h2
            have h3 : Tendsto (fun t : ℝ => t⁻¹ * (g t - g (⌊t⌋₊ : ℝ))) atTop (nhds 0) := by
              have h4 : Tendsto (fun t : ℝ => t⁻¹ * D) atTop (nhds 0) := by
                simpa using tendsto_inv_atTop_zero.mul_const D
              refine squeeze_zero_norm' ?_ h4
              filter_upwards [eventually_gt_atTop 0] with t ht
              rw [norm_mul, norm_inv, Real.norm_of_nonneg ht.le, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hg t ht.le) (by positivity)
            have h5 := h2.add h3
            rw [add_zero] at h5
            refine h5.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with t ht
            have hfl : (1:ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast (Nat.one_le_floor_iff t).2 ht
            have hfl0 : (⌊t⌋₊ : ℝ) ≠ 0 := by positivity
            have ht0 : t ≠ 0 := by positivity
            field_simp
            ring
          -- lower bound: every exponent dominates the limit of EC
          have hlower : ∀ (L lam : EReal), Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : EReal) * ENNReal.log (expansionConstant I Φ K t)) atTop (nhds L) →
              (∃ μ : ProbabilityMeasure M, IsErgodicSupportedIn Φ K μ ∧ IsSmallestLyapunovExponent I Φ μ lam) → L ≤ lam := by
            rintro L lam hL ⟨μ, ⟨-, -, hμK⟩, hlam⟩
            have hK' : ∀ᵐ x ∂(μ : Measure M), x ∈ K := by
              rw [ae_iff]; exact hμK
            obtain ⟨x, hx, hxK⟩ := (hlam.and hK').exists
            refine le_of_tendsto_of_tendsto hL hx ?_
            filter_upwards [eventually_gt_atTop 0] with t ht
            have h1 : ENNReal.log (expansionConstant I Φ K t) ≤ ENNReal.log (minNorm (mfderiv I I (Φ t) x)) := by
              refine ENNReal.log_monotone ?_
              exact iInf_le_of_le x (iInf_le _ hxK)
            exact mul_le_mul_of_nonneg_left h1 (by exact_mod_cast (inv_pos.2 ht).le)
          have htop : (∀ t, expansionConstant I Φ K t = ⊤) → Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : EReal) * ENNReal.log (expansionConstant I Φ K t)) atTop (nhds ⊤) := by
            intro h
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_gt_atTop 0] with t ht
            rw [h t, ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.2 ht)]
          have hfin : (∀ t, expansionConstant I Φ K t = ⊤) → Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : EReal) * ENNReal.log (expansionConstant I Φ K t)) atTop
              (nhds (sInf {lam : EReal | ∃ μ : ProbabilityMeasure M,
                IsErgodicSupportedIn Φ K μ ∧ IsSmallestLyapunovExponent I Φ μ lam})) := by
            intro h
            have h1 : sInf {lam : EReal | ∃ μ : ProbabilityMeasure M,
                IsErgodicSupportedIn Φ K μ ∧ IsSmallestLyapunovExponent I Φ μ lam} = ⊤ := by
              rw [sInf_eq_top]
              intro lam hlam
              exact top_le_iff.1 (hlower ⊤ lam (htop h) hlam)
            rw [h1]; exact htop h
          rcases K.eq_empty_or_nonempty with hKe | hKne
          · refine hfin fun t => ?_
            simp [expansionConstant, hKe]
          rcases subsingleton_or_nontrivial E with hE | hE
          · refine hfin fun t => ?_
            simp only [expansionConstant, minNorm]
            refine iInf_eq_top.2 fun x => iInf_eq_top.2 fun _ => iInf_eq_top.2 fun v => iInf_eq_top.2 fun hv => ?_
            exfalso
            have : v = 0 := Subsingleton.elim (α := E) v 0
            rw [this, norm_zero] at hv
            exact zero_ne_one hv
          obtain ⟨hchain, mm, hmmc, hmmpos, hmm⟩ := G3 I Φ hΦ
          clear G3 G2 B1 htop hfin
          have hlc : LocallyCompactSpace H := I.locallyCompactSpace
          have hlcM : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
          have hmet : TopologicalSpace.MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
          let F : ℝ → M → ℝ := fun t x => - Real.log (mm (t, x))
          have hFc : Continuous (fun p : ℝ × M => F p.1 p.2) := by
            have : Continuous (fun p : ℝ × M => - Real.log (mm p)) := (hmmc.log (fun p => (hmmpos p).ne')).neg
            exact this
          have hFt : ∀ t, Continuous (F t) := fun t => hFc.comp (Continuous.prodMk_right t)
          have hFsub : ∀ (s t : ℝ) (x : M), F (s + t) x ≤ F s x + F t (Φ s x) := by
            intro s t x
            have h1 := G1 I x (Φ s x) (Φ t (Φ s x)) (mfderiv I I (Φ s) x) (mfderiv I I (Φ t) (Φ s x))
            have h2 := hmm (s + t, x)
            have h3 : minNorm ((mfderiv I I (Φ t) (Φ s x)).comp (mfderiv I I (Φ s) x)) = ENNReal.ofReal (mm (s + t, x)) := by
              rw [← h2]
              change _ = minNorm (mfderiv I I (Φ (s + t)) x)
              have h4 := hchain s t x
              have h5 : (Φ (s+t) : M → M) x = Φ t (Φ s x) := by rw [add_comm]; exact Φ.map_add t s x
              simp only [minNorm]
              refine iInf_congr fun v => iInf_congr fun hv => ?_
              rw [h4]
              rw [← ofReal_norm, ← ofReal_norm]
              congr 1
              have h6 : ∀ (y z : M) (hyz : y = z) (w : E), ‖(show TangentSpace I y from w)‖ = ‖(show TangentSpace I z from w)‖ := by
                rintro y _ rfl w; rfl
              exact (h6 _ _ h5 _).symm
            have h4 : minNorm (mfderiv I I (Φ s) x) = ENNReal.ofReal (mm (s, x)) := hmm (s, x)
            have h5 : minNorm (mfderiv I I (Φ t) (Φ s x)) = ENNReal.ofReal (mm (t, Φ s x)) := hmm (t, Φ s x)
            rw [h3, h4, h5, ← ENNReal.ofReal_mul (hmmpos _).le, ENNReal.ofReal_le_ofReal_iff (hmmpos _).le] at h1
            have h6 := Real.log_le_log (mul_pos (hmmpos _) (hmmpos _)) h1
            rw [Real.log_mul (hmmpos _).ne' (hmmpos _).ne'] at h6
            simp only [F]
            linarith
          clear G1
          obtain ⟨D, hD⟩ : ∃ D, ∀ s ∈ Set.Icc (-1:ℝ) 1, ∀ x ∈ K, |F s x| ≤ D := by
            obtain ⟨D, hD⟩ := (isCompact_Icc.prod hK : IsCompact (Set.Icc (-1:ℝ) 1 ×ˢ K)).exists_bound_of_continuousOn hFc.continuousOn
            exact ⟨D, fun s hs x hx => hD (s, x) ⟨hs, hx⟩⟩
          have hD0 : 0 ≤ D := by
            obtain ⟨x, hx⟩ := hKne
            exact (abs_nonneg _).trans (hD 0 (by norm_num) x hx)
          have hKm : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, Φ t x ∈ K := fun t ht x hx => hKinv t ht ⟨x, hx, rfl⟩
          have hfl : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → |F t x - F (⌊t⌋₊ : ℝ) x| ≤ D := by
            intro x hx t ht
            have h1 := Nat.floor_le ht
            have h2 := Nat.lt_floor_add_one t
            have h3 := hFsub (⌊t⌋₊ : ℝ) (t - ⌊t⌋₊) x
            have h4 := hFsub t (⌊t⌋₊ - t) x
            rw [add_sub_cancel] at h3 h4
            have h5 := abs_le.1 (hD (t - ⌊t⌋₊) ⟨by linarith only [h1, h2], by linarith only [h1, h2]⟩ _ (hKm (⌊t⌋₊ : ℝ) (Nat.cast_nonneg _) x hx))
            have h6 := abs_le.1 (hD (⌊t⌋₊ - t) ⟨by linarith only [h1, h2], by linarith only [h1, h2]⟩ _ (hKm t ht x hx))
            rw [abs_le]; constructor <;> linarith only [h3, h4, h5.1, h5.2, h6.1, h6.2]
          -- maximizers
          have hmaxex : ∀ t, ∃ x ∈ K, ∀ y ∈ K, F t y ≤ F t x := fun t => by
            obtain ⟨x, hx, hxm⟩ := hK.exists_isMaxOn hKne (hFt t).continuousOn
            exact ⟨x, hx, fun y hy => hxm hy⟩
          choose xm hxmK hxm using hmaxex
          let u : ℝ → ℝ := fun t => F t (xm t)
          have hu : ∀ t, ∀ y ∈ K, F t y ≤ u t := hxm
          have hEC : ∀ t, expansionConstant I Φ K t = ENNReal.ofReal (mm (t, xm t)) := by
            intro t
            refine le_antisymm ?_ ?_
            · rw [← hmm (t, xm t)]
              exact iInf_le_of_le (xm t) (iInf_le _ (hxmK t))
            · refine le_iInf fun y => le_iInf fun hy => ?_
              have h1 := hmm (t, y)
              change minNorm (mfderiv I I (Φ t) y) = _ at h1
              rw [h1]
              refine ENNReal.ofReal_le_ofReal ?_
              have h2 := hu t y hy
              simp only [u, F] at h2
              exact (Real.log_le_log_iff (hmmpos _) (hmmpos _)).1 (by linarith)
          have hlogmm : ∀ p, ENNReal.log (ENNReal.ofReal (mm p)) = ((Real.log (mm p) : ℝ) : EReal) := fun p => ENNReal.log_ofReal_of_pos (hmmpos p)
          have hufl : ∀ t : ℝ, 0 ≤ t → |u t - u (⌊t⌋₊ : ℝ)| ≤ D := by
            intro t ht
            have h1 := abs_le.1 (hfl (xm t) (hxmK t) t ht)
            have h2 := abs_le.1 (hfl (xm (⌊t⌋₊ : ℝ)) (hxmK _) t ht)
            have h3 := hu (⌊t⌋₊ : ℝ) (xm t) (hxmK t)
            have h4 := hu t (xm (⌊t⌋₊ : ℝ)) (hxmK _)
            simp only [u] at h1 h2 h3 h4 ⊢
            rw [abs_le]; constructor <;> linarith
          have husub : Subadditive (fun n : ℕ => u n) := by
            intro m n
            have h1 := hFsub (m:ℝ) (n:ℝ) (xm ((m + n : ℕ) : ℝ))
            have h2 := hu m _ (hxmK ((m + n : ℕ) : ℝ))
            have h3 := hu n _ (hKm m (by positivity) _ (hxmK ((m + n : ℕ) : ℝ)))
            simp only [u] at h1 h2 h3 ⊢
            push_cast at h1 h2 h3 ⊢
            linarith
          have hFlow : ∀ n : ℕ, ∀ x ∈ K, -((n + 1 : ℝ) * D) ≤ F n x := by
            intro n
            induction n with
            | zero =>
              intro x hx
              have := abs_le.1 (hD 0 ⟨by norm_num, by norm_num⟩ x hx)
              simp only [Nat.cast_zero, zero_add, one_mul]
              exact this.1
            | succ n ih =>
              intro x hx
              have h1 := hFsub ((n + 1 : ℕ) : ℝ) (-1) x
              have h2 := ih x hx
              have h3 := abs_le.1 (hD (-1) ⟨le_rfl, by norm_num⟩ _ (hKm ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) x hx))
              rw [show ((n + 1 : ℕ) : ℝ) + -1 = n by push_cast; ring] at h1
              have h4 : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
              rw [h4] at h1 h3 ⊢
              linarith only [h1, h2, h3.1, h3.2]
          have hbdd : BddBelow (Set.range fun n : ℕ => u n / n) := by
            refine ⟨-(2 * D), ?_⟩
            rintro _ ⟨n, rfl⟩
            rcases Nat.eq_zero_or_pos n with hn | hn
            · subst hn; simp; exact hD0
            · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
              change -(2 * D) ≤ u n / n
              rw [le_div_iff₀ (by linarith)]
              have h1 := hFlow n _ (hxmK n)
              simp only [u]
              nlinarith
          let Λ : ℝ := husub.lim
          have hulim : Tendsto (fun n : ℕ => u n / n) atTop (nhds Λ) := husub.tendsto_lim hbdd
          have hule : ∀ n : ℕ, n * Λ ≤ u n := by
            intro n
            rcases Nat.eq_zero_or_pos n with hn | hn
            · subst hn
              have := hFsub 0 0 (xm 0)
              rw [add_zero, Φ.map_zero_apply] at this
              simp only [u, Nat.cast_zero, zero_mul]
              linarith
            · have hn' : (0:ℝ) < n := by exact_mod_cast hn
              have := husub.lim_le_div hbdd hn.ne'
              rw [le_div_iff₀ hn'] at this
              linarith
          -- the main limit
          have hmainlim : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : EReal) * ENNReal.log (expansionConstant I Φ K t)) atTop (nhds ((-Λ : ℝ) : EReal)) := by
            have h1 := (P1 u D Λ hufl hulim).neg
            have h2 := (continuous_coe_real_ereal.tendsto (-Λ)).comp h1
            refine h2.congr fun t => ?_
            rw [hEC t, hlogmm, ← EReal.coe_mul]
            simp only [Function.comp, u, F]
            congr 1; ring
          -- the ergodic measure
          have hex : ∃ μ : ProbabilityMeasure M, IsErgodicSupportedIn Φ K μ ∧ IsSmallestLyapunovExponent I Φ μ ((-Λ : ℝ) : EReal) := by
            let C : Set M := {x | Tendsto (fun n : ℕ => F n x / n) atTop (nhds Λ)}
            have hCm : MeasurableSet C := measurableSet_tendsto (nhds Λ) (fun n : ℕ => ((hFt n).div_const _).measurable)
            have hCinv : ∀ x ∈ K ∩ C, ∀ t ∈ Set.Ioc (0:ℝ) 1, Φ t x ∈ C := by
              rintro x ⟨hxK, hxC⟩ t ht
              have hxC' : Tendsto (fun n : ℕ => F n x / n) atTop (nhds Λ) := hxC
              change Tendsto (fun n : ℕ => F n (Φ t x) / n) atTop (nhds Λ)
              have h1 : ∀ n : ℕ, |F n (Φ t x) - F n x| ≤ 2 * D := by
                intro n
                have hb : ∀ s ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ K, -D ≤ F s y ∧ F s y ≤ D := fun s hs y hy => abs_le.1 (hD s hs y hy)
                have e1 := hFsub (-t) (n + t) (Φ t x)
                rw [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply, show -t + (n + t) = (n:ℝ) by ring] at e1
                have e2 := hFsub n t x
                have e3 := hFsub (n + t) (-t) x
                rw [show (n:ℝ) + t + -t = n by ring] at e3
                have e4 := hFsub t n x
                rw [add_comm t (n:ℝ)] at e4
                have hn0 : (0:ℝ) ≤ n := by positivity
                have ht1 : t ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith only [ht.1], ht.2⟩
                have ht2 : -t ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
                have b1 := hb (-t) ht2 _ (hKm t ht.1.le x hxK)
                have b2 := hb t ht1 _ (hKm n hn0 x hxK)
                have b3 := hb (-t) ht2 _ (hKm (n + t) (by linarith only [ht.1, hn0]) x hxK)
                have b4 := hb t ht1 x hxK
                rw [abs_le]; constructor <;> linarith only [e1, e2, e3, e4, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
              have h2 : Tendsto (fun n : ℕ => (F n (Φ t x) - F n x) / n) atTop (nhds 0) := by
                have h3 : Tendsto (fun n : ℕ => (2 * D) / (n:ℝ)) atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat _
                refine squeeze_zero_norm (fun n => ?_) h3
                rw [norm_div, Real.norm_eq_abs, Real.norm_natCast]
                exact div_le_div_of_nonneg_right (h1 n) (by positivity)
              have h3 := hxC'.add h2
              rw [add_zero] at h3
              refine h3.congr fun n => ?_
              ring
            have hKcs : CompactSpace K := isCompact_iff_compactSpace.1 hK
            let T : K → K := fun x => ⟨Φ 1 x.1, hKm 1 zero_le_one x.1 x.2⟩
            have hT : Continuous T := ((Φ.continuous_toFun 1).comp continuous_subtype_val).subtype_mk _
            have hTit : ∀ (n : ℕ) (x : K), ((T^[n] x : K) : M) = Φ (n:ℝ) x.1 := by
              intro n
              induction n with
              | zero => intro x; simp [Φ.map_zero_apply]
              | succ n ih =>
                intro x
                rw [Function.iterate_succ_apply', Nat.cast_succ, add_comm, Φ.map_add, ← ih x]
            let G : ℕ → K → ℝ := fun n x => F n x.1 - n * Λ
            have hG : ∀ n, Continuous (G n) := fun n => ((hFt n).comp continuous_subtype_val).sub continuous_const
            have hGsub : ∀ m n x, G (m+n) x ≤ G m x + G n (T^[m] x) := by
              intro m n x
              have h1 := hFsub m n x.1
              simp only [G]
              rw [hTit m x]
              push_cast
              linarith
            have hGx : ∀ n, ∃ x, 0 ≤ G n x := by
              intro n
              refine ⟨⟨xm n, hxmK n⟩, ?_⟩
              have := hule n
              simp only [G, u] at this ⊢
              linarith
            have hGup : ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ x, G n x ≤ ε * n := by
              intro ε hε
              have h1 := hulim.eventually (eventually_lt_nhds (show Λ < Λ + ε by linarith))
              obtain ⟨n0, hn0⟩ := eventually_atTop.1 h1
              refine ⟨max n0 1, fun n hn x => ?_⟩
              have hn1 : (0:ℝ) < n := by exact_mod_cast (le_max_right n0 1).trans hn
              have h2 := hn0 n ((le_max_left n0 1).trans hn)
              rw [div_lt_iff₀ hn1] at h2
              have h3 := hu n x.1 x.2
              simp only [G]
              linarith
            obtain ⟨ν, herg, hpos⟩ := A2 K T hT G hG hGsub hGup (A1 K T hT G hG hGsub hGx)
            have hae := A3 K T hT G hG hGsub hGup ν herg hpos
            have hval : Measurable (Subtype.val : K → M) := measurable_subtype_coe
            have hprob : IsProbabilityMeasure ((ν : Measure K).map Subtype.val) := Measure.isProbabilityMeasure_map hval.aemeasurable
            let ν' : ProbabilityMeasure M := ⟨(ν : Measure K).map Subtype.val, hprob⟩
            have hν' : (ν' : Measure M) = (ν : Measure K).map Subtype.val := rfl
            have hΦ1 : Measurable (Φ 1) := (Φ.continuous_toFun 1).measurable
            have hinv' : MeasurePreserving (Φ 1) (ν' : Measure M) (ν' : Measure M) := by
              refine ⟨hΦ1, ?_⟩
              rw [hν', Measure.map_map hΦ1 hval]
              have h1 : (Φ 1 : M → M) ∘ (Subtype.val : K → M) = Subtype.val ∘ T := rfl
              rw [h1, ← Measure.map_map hval hT.measurable, herg.toMeasurePreserving.map_eq]
            have hν'K : (ν' : Measure M) Kᶜ = 0 := by
              rw [hν', Measure.map_apply hval hK.measurableSet.compl]
              have : (Subtype.val : K → M) ⁻¹' Kᶜ = ∅ := by ext x; simp
              rw [this, measure_empty]
            have hν'C : (ν' : Measure M) Cᶜ = 0 := by
              rw [hν', Measure.map_apply hval hCm.compl]
              rw [ae_iff] at hae
              refine measure_mono_null (fun x hx => ?_) hae
              intro hlim
              apply hx
              change Tendsto (fun n : ℕ => F n x.1 / n) atTop (nhds Λ)
              have h1 := hlim.add_const Λ
              rw [zero_add] at h1
              refine h1.congr' ?_
              filter_upwards [eventually_gt_atTop 0] with n hn
              have hn1 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
              simp only [G]
              field_simp
              ring
            have herg' : ∀ A, MeasurableSet A → Φ 1 ⁻¹' A = A → (ν' : Measure M) A = 0 ∨ (ν' : Measure M) A = 1 := by
              intro A hA hAinv
              rw [hν', Measure.map_apply hval hA]
              refine herg.toPreErgodic.prob_eq_zero_or_one (hval hA) ?_
              ext x
              have := Set.ext_iff.1 hAinv x.1
              exact this
            obtain ⟨μ, hμ, hμC⟩ := A4 Φ K hK hKinv C hCm hCinv ν' hinv' hν'K hν'C herg'
            refine ⟨μ, hμ, ?_⟩
            have a1 : ∀ᵐ x ∂(μ : Measure M), x ∈ C := by rw [ae_iff]; exact hμC
            have a2 : ∀ᵐ x ∂(μ : Measure M), x ∈ K := by rw [ae_iff]; exact hμ.2.2
            unfold IsSmallestLyapunovExponent
            filter_upwards [a1, a2] with x hxC hxK
            have h1 := (P1 (fun t => F t x) D Λ (hfl x hxK) hxC).neg
            have h2 := (continuous_coe_real_ereal.tendsto (-Λ)).comp h1
            refine h2.congr fun t => ?_
            have h3 := hmm (t, x)
            change minNorm (mfderiv I I (Φ t) x) = _ at h3
            rw [h3, hlogmm, ← EReal.coe_mul]
            simp only [Function.comp, F]
            congr 1; ring
          clear A1 A2 A3 A4
          have hfinal : sInf {lam : EReal | ∃ μ : ProbabilityMeasure M,
                IsErgodicSupportedIn Φ K μ ∧ IsSmallestLyapunovExponent I Φ μ lam} = ((-Λ : ℝ) : EReal) := by
            refine le_antisymm (sInf_le hex) (le_sInf fun lam hlam => hlower _ lam hmainlim hlam)
          rw [hfinal]
          exact hmainlim
