-- Prove2me | solution 1 for VolunteerEngage.Thresholds.Supplement.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:11:19.500511+00:00
-- url     : https://prove2.me/submissions/8d90ff76-3d15-499f-9db7-dc47b531aac0

import Mathlib
import Definitions.hex_6c.hex_bb.Def_VolunteerEngage_Thresholds_Supplement_RelativeValue
import Definitions.hex_f9.hex_17.Def_VolunteerEngage_Thresholds_Supplement_Workload
import Definitions.hex_98.hex_a1.Def_EthierKurtz_HasBrownianItoIntegral

open VolunteerEngage
open VolunteerEngage.Thresholds
open VolunteerEngage.Thresholds.Supplement

open MeasureTheory Filter Topology
open scoped NNReal

/-- Lemma 1, Online Supplement p. 7. Z in §C is W. B = X/σ is standard.
Integrability is asserted, never assumed, for both expectations. -/
theorem solution (M : Model) (hM : M.Standing) (β : ℝ) (v v' : ℝ → ℝ)
    (hv : IsBellmanSol M β v v') {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝔽 : Filtration ℝ mΩ)
    (θ : ℝ → ℝ) (hθ : IsAdmissible M θ) (X W U : ℝ → Ω → ℝ)
    (hW : IsWorkload M P 𝔽 θ X W U) :
    (∀ J : ℝ≥0 → Ω → ℝ,
      EthierKurtz.HasBrownianItoIntegral P (fun t => 𝔽 (t : ℝ))
        (fun t ω => X t ω / M.σ) (fun t ω => v (W t ω) - M.p) J →
      ∀ t : ℝ≥0, Integrable (J t) P ∧ (∫ ω, J t ω ∂P) = 0) ∧
    (∀ t : ℝ, 0 ≤ t → Integrable (fun ω => relativeValue M v (W t ω)) P) ∧
    Tendsto (fun t : ℝ => (∫ ω, relativeValue M v (W t ω) ∂P) / t) atTop (𝓝 0) := by
      obtain ⟨hβ, hv'c, hvd, hbell, hv0, hvmono, hvlim⟩ := hv
      have hvcont : ContinuousOn v (Set.Ici 0) := fun x hx => (hvd x hx).continuousWithinAt
      have hvle : ∀ x, 0 ≤ x → v x < M.p := by
        intro x hx
        have h1 : v x < v (x + 1) := hvmono (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (by linarith)) (by linarith)
        have h2 : v (x + 1) ≤ M.p := by
          apply ge_of_tendsto hvlim
          filter_upwards [eventually_ge_atTop (x + 1)] with y hy
          rcases eq_or_lt_of_le hy with h | h
          · rw [h]
          · exact (hvmono (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) h).le
        linarith
      have hvge : ∀ x, 0 ≤ x → 0 ≤ v x := by
        intro x hx
        rcases eq_or_lt_of_le hx with h | h
        · rw [← h, hv0]
        · rw [← hv0]; exact (hvmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) h).le
      have hrv : ∀ z, 0 ≤ z → -M.p * z ≤ relativeValue M v z ∧ relativeValue M v z ≤ 0 := by
        intro z hz
        have hint : IntervalIntegrable v MeasureTheory.volume 0 z := by
          apply ContinuousOn.intervalIntegrable
          apply hvcont.mono
          intro s hs
          rw [Set.uIcc_of_le hz] at hs
          exact Set.mem_Ici.2 hs.1
        have heq : relativeValue M v z = ∫ s in (0:ℝ)..z, (v s - M.p) := by
          unfold relativeValue
          rw [intervalIntegral.integral_sub hint intervalIntegrable_const]
          simp; ring
        rw [heq]
        constructor
        · have := intervalIntegral.integral_mono_on hz (intervalIntegrable_const (c := -M.p)) (hint.sub (intervalIntegrable_const (c := M.p)))
            (fun s hs => by have := hvge s hs.1; linarith)
          simpa [mul_comm] using this
        · have := intervalIntegral.integral_mono_on hz (hint.sub (intervalIntegrable_const (c := M.p))) (intervalIntegrable_const (c := (0:ℝ)))
            (fun s hs => by have := hvle s hs.1; linarith)
          simpa using this
      have hpos : 0 < M.p := hM.2.2.2.2.2.2.1
      have hint : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable v MeasureTheory.volume a b := by
        intro a b ha hb
        apply ContinuousOn.intervalIntegrable
        apply hvcont.mono
        intro s hs
        exact Set.mem_Ici.2 (le_trans (le_min ha hb) hs.1)
      -- Lipschitz bound
      have hlip : ∀ a b, 0 ≤ a → 0 ≤ b → |relativeValue M v b - relativeValue M v a| ≤ M.p * |b - a| := by
        intro a b ha hb
        have heq : relativeValue M v b - relativeValue M v a = ∫ s in a..b, (v s - M.p) := by
          unfold relativeValue
          rw [intervalIntegral.integral_sub (hint a b ha hb) intervalIntegrable_const,
            ← intervalIntegral.integral_interval_sub_left (hint 0 b le_rfl hb) (hint 0 a le_rfl ha)]
          simp; ring
        rw [heq]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M.p)
          (f := fun s => v s - M.p) (fun s hs => by
            have hs0 : 0 ≤ s := le_trans (le_min ha hb) (Set.uIoc_subset_uIcc hs).1
            have h1 := hvle s hs0; have h2 := hvge s hs0
            rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
        simpa [Real.norm_eq_abs, mul_comm] using this
      have hrvc : Continuous (fun z => relativeValue M v (max z 0)) := by
        apply LipschitzWith.continuous (K := M.p.toNNReal)
        apply LipschitzWith.of_dist_le_mul
        intro a b
        rw [Real.dist_eq, Real.dist_eq]
        refine (hlip _ _ (le_max_right _ _) (le_max_right _ _)).trans ?_
        rw [abs_sub_comm]
        rw [Real.coe_toNNReal _ hpos.le]
        exact mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs b a 0).trans (abs_sub_comm b a).le) hpos.le
      -- sublinearity
      have hsub : ∀ ε > 0, ∃ C, ∀ z, 0 ≤ z → |relativeValue M v z| ≤ ε * z + C := by
        intro ε hε
        obtain ⟨Z, hZ⟩ := (Metric.tendsto_atTop.1 hvlim) ε hε
        refine ⟨M.p * max Z 0, fun z hz => ?_⟩
        rcases le_total z (max Z 0) with h | h
        · have := hrv z hz
          rw [abs_le]; constructor <;> linarith [mul_nonneg hpos.le (sub_nonneg.2 h), mul_nonneg hε.le hz, mul_nonneg hpos.le hz]
        · have h2 := hrv (max Z 0) (le_max_right _ _)
          have h3 := hrv z hz
          have heq : relativeValue M v z - relativeValue M v (max Z 0) = ∫ s in (max Z 0)..z, (v s - M.p) := by
            unfold relativeValue
            rw [intervalIntegral.integral_sub (hint _ z (le_max_right _ _) hz) intervalIntegrable_const,
              ← intervalIntegral.integral_interval_sub_left (hint 0 z le_rfl hz) (hint 0 _ le_rfl (le_max_right _ _))]
            simp; ring
          have h4 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := -ε))
            ((hint _ z (le_max_right _ _) hz).sub (intervalIntegrable_const (c := M.p)))
            (fun s hs => by
              have hs' : Z ≤ s := le_trans (le_max_left _ _) hs.1
              have := hZ s hs'
              rw [Real.dist_eq, abs_lt] at this
              linarith)
          simp at h4
          rw [abs_le]; constructor <;> nlinarith [le_max_right Z 0]
      -- moment facts about W (the stochastic core)
      have hWnn : ∀ t, 0 ≤ t → ∀ᵐ ω ∂P, 0 ≤ W t ω := by
        intro t ht
        filter_upwards [hW.2.2] with ω hω
        exact (hω.2.2.2 t ht).1
      have hWmeas : ∀ t, 0 ≤ t → StronglyMeasurable (W t) := fun t ht =>
        (hW.2.1 t ht).1.mono (𝔽.le t)
      have hpath : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∃ s ∈ Set.Icc 0 t,
          W t ω ≤ |X t ω - X s ω| + (|M.θ0| + |M.θ M.L|) * t := by
        filter_upwards [hW.2.2] with ω hω
        obtain ⟨hWc, hU0, ⟨R, hR, hRm⟩, hWeq⟩ := hω
        have hX0 : X 0 ω = 0 := hW.1.1 ω
        have hθb : ∀ z, 0 ≤ z → |θ z| ≤ |M.θ0| + |M.θ M.L| := by
          intro z hz
          have := hθ.1.2 z hz
          rw [abs_le]; constructor <;> cases' abs_cases M.θ0 with h h <;> cases' abs_cases (M.θ M.L) with h' h' <;> linarith [this.1, this.2]
        have hθint : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun u => θ (W u ω)) MeasureTheory.volume a b := by
          intro a b ha hb
          have hg : Continuous (fun u => max (W (max u 0) ω) 0) :=
            (hWc.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u 0)).max continuous_const
          have hf : Measurable (fun u => θ (max (W (max u 0) ω) 0)) :=
            hθ.1.1.comp (hg.measurable.subtype_mk (h := fun u => le_max_right _ _))
          have hfi : IntervalIntegrable (fun u => θ (max (W (max u 0) ω) 0)) MeasureTheory.volume a b := by
            refine (intervalIntegrable_const (c := |M.θ0| + |M.θ M.L|)).mono_fun' hf.aestronglyMeasurable ?_
            exact Filter.Eventually.of_forall (fun u => by
              show ‖θ (max (W (max u 0) ω) 0)‖ ≤ _; rw [Real.norm_eq_abs]; exact hθb _ (le_max_right _ _))
          rw [intervalIntegrable_iff] at hfi ⊢
          refine hfi.congr_fun (fun u hu => ?_) measurableSet_uIoc
          have hu0 : 0 ≤ u := le_trans (le_min ha hb) (Set.uIoc_subset_uIcc hu).1
          simp only [max_eq_left hu0, max_eq_left (hWeq u hu0).1]
        have hWint' : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun u => M.κ * W u ω) MeasureTheory.volume a b := by
          intro a b ha hb
          apply ContinuousOn.intervalIntegrable
          apply ContinuousOn.mul continuousOn_const
          apply hWc.mono
          intro u hu; exact Set.mem_Ici.2 (le_trans (le_min ha hb) hu.1)
        intro t ht
        set S := Set.Icc 0 t ∩ (fun u => W u ω) ⁻¹' {0} with hS
        have hW0 : W 0 ω = 0 := by
          have := (hWeq 0 le_rfl).2
          simpa [hX0, hU0] using this
        have hSc : IsClosed S := (hWc.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
        have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hW0⟩
        have hSb : BddAbove S := ⟨t, fun u hu => hu.1.2⟩
        have hsmem := hSc.csSup_mem hSne hSb
        set s := sSup S
        refine ⟨s, hsmem.1, ?_⟩
        have hs0 : 0 ≤ s := hsmem.1.1
        have hst : s ≤ t := hsmem.1.2
        have hWs : W s ω = 0 := hsmem.2
        -- U constant on [s,t]
        have hsub : Set.Ioc s t ⊆ {u : ℝ | u ∈ Set.Icc 0 t ∧ 0 < W u ω} := by
          intro u hu
          have hu0 : 0 ≤ u := by linarith [hu.1]
          refine ⟨⟨hu0, hu.2⟩, ?_⟩
          rcases lt_or_eq_of_le (hWeq u hu0).1 with h | h
          · exact h
          · exfalso
            have : u ≤ s := le_csSup hSb ⟨⟨hu0, hu.2⟩, h.symm⟩
            linarith [hu.1]
        have hmeas0 : R.measure (Set.Ioc s t) = 0 := measure_mono_null hsub (hRm t ht)
        rw [StieltjesFunction.measure_Ioc, ENNReal.ofReal_eq_zero, hR t, hR s] at hmeas0
        simp only [show ¬ t < 0 from not_lt.2 ht, show ¬ s < 0 from not_lt.2 hs0, if_false] at hmeas0
        have hUmono : U s ω ≤ U t ω := by
          have := R.mono hst
          rw [hR t, hR s] at this
          simpa [show ¬ t < 0 from not_lt.2 ht, show ¬ s < 0 from not_lt.2 hs0] using this
        have heqt := (hWeq t ht).2
        have heqs := (hWeq s hs0).2
        have hI1 := intervalIntegral.integral_interval_sub_left (hθint 0 t le_rfl ht) (hθint 0 s le_rfl hs0)
        have hI2 := intervalIntegral.integral_interval_sub_left (hWint' 0 t le_rfl ht) (hWint' 0 s le_rfl hs0)
        have hb1 : ∫ u in s..t, θ (W u ω) ≤ (|M.θ0| + |M.θ M.L|) * (t - s) := by
          have := intervalIntegral.integral_mono_on hst (hθint s t hs0 ht) (intervalIntegrable_const (c := |M.θ0| + |M.θ M.L|))
            (fun u hu => (le_abs_self _).trans (hθb _ (hWeq u (le_trans hs0 hu.1)).1))
          simp at this; linarith
        have hb2 : 0 ≤ ∫ u in s..t, M.κ * W u ω := by
          apply intervalIntegral.integral_nonneg hst
          intro u hu
          exact mul_nonneg hM.2.2.2.2.2.2.2.1.le (hWeq u (le_trans hs0 hu.1)).1
        have hK : 0 ≤ |M.θ0| + |M.θ M.L| := add_nonneg (abs_nonneg _) (abs_nonneg _)
        have : W t ω = X t ω - X s ω + (∫ u in s..t, θ (W u ω)) - (∫ u in s..t, M.κ * W u ω) + (U t ω - U s ω) := by
          rw [← hI1, ← hI2]; linarith
        linarith [le_abs_self (X t ω - X s ω), mul_nonneg hK hs0]
      obtain ⟨hX0, hXc, hXm, hXinc⟩ := hW.1
      have hXmeas : ∀ s, 0 ≤ s → Measurable (X s) := fun s hs => ((hXm s hs).mono (𝔽.le s)).measurable
      have hD : ∀ a b, 0 ≤ a → a ≤ b → MemLp (fun ω => X b ω - X a ω) 2 P ∧
          (∫ ω, (X b ω - X a ω) ∂P) = 0 ∧ (∫ ω, (X b ω - X a ω)^2 ∂P) = M.σ^2 * (b - a) := by
        intro a b ha hab
        have hm : AEMeasurable (fun ω => X b ω - X a ω) P :=
          ((hXmeas b (ha.trans hab)).sub (hXmeas a ha)).aemeasurable
        have hmap := (hXinc a b ha hab).2
        simp only [zero_mul] at hmap
        refine ⟨?_, ?_, ?_⟩
        · have := (memLp_map_measure_iff (g := id) (p := 2) (by rw [hmap]; exact measurable_id.aestronglyMeasurable) hm).1
            (by rw [hmap]; exact ProbabilityTheory.memLp_id_gaussianReal 2)
          exact this
        · have := integral_map (f := id) hm (by rw [hmap]; exact measurable_id.aestronglyMeasurable)
          have h0 : ∫ y, id y ∂(ProbabilityTheory.gaussianReal 0 (M.σ ^ 2 * (b - a)).toNNReal) = 0 := ProbabilityTheory.integral_id_gaussianReal
          rw [hmap, h0] at this; simpa using this.symm
        · have := integral_map (f := fun x : ℝ => x^2) hm (by rw [hmap]; exact (measurable_id.pow_const 2).aestronglyMeasurable)
          rw [← this, hmap]
          have hv := ProbabilityTheory.variance_of_integral_eq_zero (X := id) (μ := ProbabilityTheory.gaussianReal 0 ((M.σ ^ 2 * (b - a)).toNNReal))
            measurable_id.aemeasurable ProbabilityTheory.integral_id_gaussianReal
          rw [ProbabilityTheory.variance_id_gaussianReal] at hv
          simp only [id] at hv
          rw [← hv, Real.coe_toNNReal _ (by nlinarith [sq_nonneg M.σ])]
      have hXL2 : ∀ s, 0 ≤ s → MemLp (X s) 2 P := by
        intro s hs
        have := (hD 0 s le_rfl hs).1
        simpa [hX0] using this
      have hXsq : ∀ s, 0 ≤ s → (∫ ω, (X s ω)^2 ∂P) = M.σ^2 * s := by
        intro s hs
        have := (hD 0 s le_rfl hs).2.2
        simpa [hX0] using this
      have hdisc : ∀ t, 0 ≤ t → ∀ N : ℕ, 0 < N → ∀ m : ℕ,
          ((m:ENNReal))^2 * P {ω | ∃ k ∈ Finset.range (N+1), (m:ℝ) < |X ((k:ℝ) * t / N) ω|}
            ≤ ENNReal.ofReal (M.σ^2 * t) := by
        intro t ht N hN m
        have hNr : (0:ℝ) < N := by exact_mod_cast hN
        set τ : ℕ → ℝ := fun k => min ((k:ℝ) * t / N) t with hτdef
        have hτm : Monotone τ := by
          intro i j hij
          apply min_le_min_right
          apply div_le_div_of_nonneg_right _ hNr.le
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) ht
        have hτ0 : ∀ k, 0 ≤ τ k := fun k => le_min (div_nonneg (mul_nonneg (Nat.cast_nonneg k) ht) hNr.le) ht
        have hτN : τ N = t := by simp [hτdef, hNr.ne']
        have hτk : ∀ k ∈ Finset.range (N+1), τ k = (k:ℝ) * t / N := by
          intro k hk
          apply min_eq_left
          rw [div_le_iff₀ hNr]
          have : (k:ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          linarith [mul_le_mul_of_nonneg_right this ht]
        let G : Filtration ℕ mΩ := ⟨fun k => 𝔽 (τ k), fun i j hij => 𝔽.mono (hτm hij), fun k => 𝔽.le _⟩
        set f : ℕ → Ω → ℝ := fun k ω => X (τ k) ω ^ 2 with hfdef
        have hsub : Submartingale f G P := by
          apply submartingale_nat
          · intro k
            exact (hXm (τ k) (hτ0 k)).pow 2
          · intro k
            exact (hXL2 _ (hτ0 k)).integrable_sq
          · intro i
            set a := τ i
            set b := τ (i+1)
            have ha : 0 ≤ a := hτ0 i
            have hab : a ≤ b := hτm (Nat.le_succ i)
            obtain ⟨hDL2, hDmean, -⟩ := hD a b ha hab
            set D : Ω → ℝ := fun ω => X b ω - X a ω with hDdef
            have hDmeas : Measurable D := (hXmeas b (ha.trans hab)).sub (hXmeas a ha)
            have heq : f (i+1) = (fun ω => X a ω ^ 2) + ((fun ω => 2 * X a ω) * D) + (fun ω => D ω ^ 2) := by
              funext ω; simp only [hfdef, hDdef, Pi.add_apply, Pi.mul_apply]; ring
            have hi1 : Integrable (fun ω => X a ω ^ 2) P := (hXL2 a ha).integrable_sq
            have hi2 : Integrable ((fun ω => 2 * X a ω) * D) P :=
              ((hXL2 a ha).const_mul 2).integrable_mul hDL2
            have hi3 : Integrable (fun ω => D ω ^ 2) P := hDL2.integrable_sq
            have h1 : P[fun ω => X a ω ^ 2 | G i] = fun ω => X a ω ^ 2 :=
              condExp_of_stronglyMeasurable (G.le i) ((hXm a ha).pow 2) hi1
            have h2 : P[(fun ω => 2 * X a ω) * D | G i] =ᵐ[P] (fun ω => 2 * X a ω) * P[D | G i] :=
              condExp_mul_of_stronglyMeasurable_left ((hXm a ha).const_mul 2) hi2 (hDL2.integrable (by norm_num))
            have h3 : P[D | G i] =ᵐ[P] fun _ => ∫ ω, D ω ∂P :=
              condExp_indep_eq hDmeas.comap_le (G.le i)
                (Measurable.of_comap_le le_rfl).stronglyMeasurable (hXinc a b ha hab).1
            have h4 : 0 ≤ᵐ[P] P[fun ω => D ω ^ 2 | G i] :=
              condExp_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
            have h5 := condExp_add (hi1.add hi2) hi3 (G i)
            have h6 := condExp_add hi1 hi2 (G i)
            rw [heq]
            filter_upwards [h2, h3, h4, h5, h6] with ω e2 e3 e4 e5 e6
            rw [e5, Pi.add_apply, e6, Pi.add_apply, e2, h1, Pi.mul_apply, e3]
            simp only [hfdef, hDmean, mul_zero, add_zero]
            have e4' := e4
            simp only [Pi.zero_apply] at e4'
            linarith
        have hmax := maximal_ineq hsub (fun k ω => sq_nonneg (X (τ k) ω)) (ε := (m:NNReal)^2) N
        have hset : {ω | ∃ k ∈ Finset.range (N+1), (m:ℝ) < |X ((k:ℝ) * t / N) ω|} ⊆
            {ω | (((m:NNReal)^2 : NNReal) : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k => f k ω} := by
          intro ω ⟨k, hk, hlt⟩
          simp only [Set.mem_setOf_eq]
          refine le_trans ?_ (Finset.le_sup' (fun k => f k ω) hk)
          simp only [hfdef, hτk k hk]
          push_cast
          have h0 : (0:ℝ) ≤ m := by positivity
          rw [← sq_abs (X _ ω)]
          exact pow_le_pow_left₀ h0 hlt.le 2
        have hint : ∫ ω in {ω | (((m:NNReal)^2 : NNReal) : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k => f k ω}, f N ω ∂P ≤ M.σ^2 * t := by
          refine (setIntegral_le_integral ((hXL2 _ (hτ0 N)).integrable_sq) (Eventually.of_forall fun ω => sq_nonneg _)).trans ?_
          simp only [hfdef, hτN]
          rw [hXsq t ht]
        calc ((m:ENNReal))^2 * P {ω | ∃ k ∈ Finset.range (N+1), (m:ℝ) < |X ((k:ℝ) * t / N) ω|}
            ≤ (((m:NNReal)^2 : NNReal) : ENNReal) * P {ω | (((m:NNReal)^2 : NNReal) : ℝ) ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k => f k ω} := by
              push_cast
              gcongr
              exact fun h => hset h
          _ ≤ _ := hmax
          _ ≤ _ := ENNReal.ofReal_le_ofReal hint
      have hcont : ∀ t, 0 ≤ t → ∀ m : ℕ,
          MeasurableSet {ω | ∃ s ∈ Set.Icc 0 t, (m:ℝ) < |X s ω|} ∧
          ((m:ENNReal))^2 * P {ω | ∃ s ∈ Set.Icc 0 t, (m:ℝ) < |X s ω|} ≤ ENNReal.ofReal (M.σ^2 * t) := by
        intro t ht m
        set A : ℕ → Set Ω := fun n => {ω | ∃ k ∈ Finset.range (2^n+1), (m:ℝ) < |X ((k:ℝ) * t / ((2^n : ℕ) : ℝ)) ω|} with hAdef
        have hAmono : Monotone A := by
          apply monotone_nat_of_le_succ
          intro n ω ⟨k, hk, hlt⟩
          refine ⟨2 * k, ?_, ?_⟩
          · have := Finset.mem_range.1 hk
            rw [Finset.mem_range, pow_succ]; omega
          · have h2 : ((2*k : ℕ):ℝ) * t / ((2^(n+1) : ℕ):ℝ) = (k:ℝ) * t / ((2^n:ℕ):ℝ) := by
              push_cast; field_simp; ring
            show (m:ℝ) < |X (((2*k : ℕ):ℝ) * t / ((2^(n+1) : ℕ):ℝ)) ω|
            rw [h2]; exact hlt
        have hAmeas : ∀ n, MeasurableSet (A n) := by
          intro n
          have : A n = ⋃ k ∈ Finset.range (2^n+1), {ω | (m:ℝ) < |X ((k:ℝ) * t / ((2^n : ℕ) : ℝ)) ω|} := by
            ext ω; simp [hAdef]
          rw [this]
          refine Finset.measurableSet_biUnion _ (fun k _ => ?_)
          exact measurableSet_lt measurable_const ((hXmeas _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) (Nat.cast_nonneg _))).abs)
        have hEq : {ω | ∃ s ∈ Set.Icc 0 t, (m:ℝ) < |X s ω|} = ⋃ n, A n := by
          ext ω
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨s, hs, hlt⟩
            have hcw : ContinuousWithinAt (fun r => |X r ω|) (Set.Icc 0 t) s :=
              (((hXc ω).mono Set.Icc_subset_Ici_self) s hs).abs
            have hev := hcw.eventually (lt_mem_nhds hlt)
            rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
            obtain ⟨δ, hδ, hδp⟩ := hev
            rcases eq_or_lt_of_le ht with h0 | htpos
            · refine ⟨0, 0, by simp, ?_⟩
              have : s = 0 := le_antisymm (h0 ▸ hs.2) hs.1
              subst this; simpa [← h0] using hlt
            obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
            have h2n : (n:ℝ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
            have h2pos : (0:ℝ) < 2^n := by positivity
            set k := ⌊s * 2^n / t⌋₊ with hk
            have hk1 : (k:ℝ) ≤ s * 2^n / t := Nat.floor_le (div_nonneg (mul_nonneg hs.1 h2pos.le) ht)
            have hk2 : s * 2^n / t < k + 1 := Nat.lt_floor_add_one _
            have hst : s * 2^n / t ≤ 2^n := by rw [div_le_iff₀ htpos]; linarith [mul_le_mul_of_nonneg_right hs.2 h2pos.le]
            refine ⟨n, k, ?_, ?_⟩
            · rw [Finset.mem_range, Nat.lt_succ_iff]
              have : (k:ℝ) ≤ 2^n := hk1.trans hst
              exact_mod_cast this
            · push_cast
              have hr1 : (k:ℝ) * t / 2^n ≤ s := by
                rw [div_le_iff₀ h2pos]; rw [le_div_iff₀ htpos] at hk1; linarith
              have hr2 : s - t / 2^n < (k:ℝ) * t / 2^n := by
                rw [div_lt_iff₀ htpos] at hk2
                rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2pos]; linarith
              have htd : t / 2^n < δ := by
                rw [div_lt_iff₀ h2pos]; rw [div_lt_iff₀ hδ] at hn; linarith [mul_lt_mul_of_pos_right h2n hδ]
              apply hδp
              · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
              · exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) h2pos.le, hr1.trans hs.2⟩
          · rintro ⟨n, k, hk, hlt⟩
            refine ⟨_, ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht) (Nat.cast_nonneg _), ?_⟩, hlt⟩
            have : (k:ℝ) ≤ ((2^n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.two_pow_pos n))]; linarith [mul_le_mul_of_nonneg_right this ht]
        refine ⟨hEq ▸ MeasurableSet.iUnion hAmeas, ?_⟩
        rw [hEq, hAmono.measure_iUnion, ENNReal.mul_iSup]
        exact iSup_le fun n => hdisc t ht (2^n) (by positivity) m
      have hWbound : ∀ t, 0 ≤ t → Integrable (W t) P ∧
          ∫ ω, W t ω ∂P ≤ (|M.θ0| + |M.θ M.L|) * t + 2 + 4 * (M.σ^2 * t) := by
        intro t ht
        set K := |M.θ0| + |M.θ M.L| with hKdef
        have hK : 0 ≤ K := add_nonneg (abs_nonneg _) (abs_nonneg _)
        set E : ℕ → Set Ω := fun m => {ω | ∃ s ∈ Set.Icc 0 t, (m:ℝ) < |X s ω|} with hEdef
        have hEm : ∀ m, MeasurableSet (E m) := fun m => (hcont t ht m).1
        have hPE : ∀ m : ℕ, P (E m) ≤ (if m = 0 then 1 else 0) + ENNReal.ofReal (M.σ^2 * t * (1 / (m:ℝ)^2)) := by
          intro m
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h; simp [prob_le_one]
          · have h1 := (hcont t ht m).2
            have hm0 : (0:ℝ) < (m:ℝ)^2 := by positivity
            simp only [if_neg (Nat.pos_iff_ne_zero.1 h), zero_add]
            have : ENNReal.ofReal (M.σ^2 * t) = ((m:ENNReal))^2 * ENNReal.ofReal (M.σ^2 * t * (1 / (m:ℝ)^2)) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg m), ← ENNReal.ofReal_mul hm0.le]
              congr 1; field_simp
            rw [this] at h1
            have hne0 : ((m:ENNReal))^2 ≠ 0 := by positivity
            have hnet : ((m:ENNReal))^2 ≠ ⊤ := by simp
            exact (ENNReal.mul_le_mul_iff_right hne0 hnet).1 h1
        have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (W t ω) ≤ ENNReal.ofReal (K * t) + 2 * ∑' m : ℕ, (E m).indicator 1 ω := by
          filter_upwards [hpath] with ω hω
          obtain ⟨s, hs, hWs⟩ := hω t ht
          set y := max |X t ω| |X s ω| with hydef
          have hy0 : 0 ≤ y := le_max_of_le_left (abs_nonneg _)
          have hy : ∃ r ∈ Set.Icc 0 t, |X r ω| = y := by
            rcases le_total |X t ω| |X s ω| with h | h
            · exact ⟨s, hs, (max_eq_right h).symm⟩
            · exact ⟨t, ⟨ht, le_rfl⟩, (max_eq_left h).symm⟩
          obtain ⟨r, hr, hry⟩ := hy
          have hWy : W t ω ≤ K * t + 2 * y := by
            have := abs_sub (X t ω) (X s ω)
            have := le_max_left |X t ω| |X s ω|; have := le_max_right |X t ω| |X s ω|
            linarith
          have hcount : ((⌈y⌉₊ : ℕ) : ENNReal) ≤ ∑' m : ℕ, (E m).indicator 1 ω := by
            refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range ⌈y⌉₊))
            have : ∑ m ∈ Finset.range ⌈y⌉₊, (E m).indicator (1 : Ω → ENNReal) ω = ∑ m ∈ Finset.range ⌈y⌉₊, (1:ENNReal) := by
              refine Finset.sum_congr rfl (fun m hm => ?_)
              rw [Set.indicator_of_mem]
              · rfl
              · exact ⟨r, hr, by rw [hry]; exact Nat.lt_ceil.1 (Finset.mem_range.1 hm)⟩
            rw [this]; simp
          calc ENNReal.ofReal (W t ω) ≤ ENNReal.ofReal (K * t + 2 * y) := ENNReal.ofReal_le_ofReal hWy
            _ = ENNReal.ofReal (K*t) + 2 * ENNReal.ofReal y := by
                rw [ENNReal.ofReal_add (mul_nonneg hK ht) (mul_nonneg zero_le_two hy0), ENNReal.ofReal_mul (p := 2) (by norm_num)]; simp
            _ ≤ ENNReal.ofReal (K*t) + 2 * ((⌈y⌉₊ : ℕ) : ENNReal) := by
                gcongr
                rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.le_ceil y)
            _ ≤ _ := by gcongr
        have hsum : ∑' m : ℕ, P (E m) ≤ 1 + ENNReal.ofReal (2 * (M.σ^2 * t)) := by
          refine (ENNReal.tsum_le_tsum hPE).trans ?_
          rw [ENNReal.tsum_add, tsum_ite_eq]
          gcongr
          have hs : Summable (fun m : ℕ => M.σ^2 * t * (1 / (m:ℝ)^2)) := (hasSum_zeta_two.mul_left _).summable
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs, (hasSum_zeta_two.mul_left _).tsum_eq]
          apply ENNReal.ofReal_le_ofReal
          have := Real.pi_lt_d2; have := Real.pi_pos
          have h0 : 0 ≤ M.σ^2 * t := mul_nonneg (sq_nonneg _) ht
          have hpi2 : Real.pi^2 / 6 ≤ 2 := by nlinarith
          linarith [mul_le_mul_of_nonneg_left hpi2 h0]
        have hlint : ∫⁻ ω, ENNReal.ofReal (W t ω) ∂P ≤ ENNReal.ofReal (K * t + 2 + 4 * (M.σ^2 * t)) := by
          have hmi : ∀ m, Measurable ((E m).indicator (1 : Ω → ENNReal)) := fun m => measurable_one.indicator (hEm m)
          calc ∫⁻ ω, ENNReal.ofReal (W t ω) ∂P ≤ ∫⁻ ω, (ENNReal.ofReal (K * t) + 2 * ∑' m : ℕ, (E m).indicator 1 ω) ∂P := lintegral_mono_ae hpt
            _ = ENNReal.ofReal (K * t) + 2 * ∑' m : ℕ, P (E m) := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                lintegral_const_mul _ (Measurable.ennreal_tsum hmi), lintegral_tsum (fun m => (hmi m).aemeasurable)]
              simp_rw [lintegral_indicator_one (hEm _)]
            _ ≤ ENNReal.ofReal (K * t) + 2 * (1 + ENNReal.ofReal (2 * (M.σ^2 * t))) := by gcongr
            _ = _ := by
              rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hK ht) zero_le_two) (mul_nonneg zero_le_four (mul_nonneg (sq_nonneg _) ht)), ENNReal.ofReal_add (mul_nonneg hK ht) zero_le_two]
              rw [show (4:ℝ) * (M.σ^2*t) = 2 * (2 * (M.σ^2*t)) by ring, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
              simp; ring
        have hWm' : AEStronglyMeasurable (W t) P := (hWmeas t ht).aestronglyMeasurable
        have hne : ∫⁻ ω, ENNReal.ofReal (W t ω) ∂P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint
        have hI : Integrable (W t) P := by
          refine (integrable_toReal_of_lintegral_ne_top (hWmeas t ht).measurable.ennreal_ofReal.aemeasurable hne).congr ?_
          filter_upwards [hWnn t ht] with ω hω
          exact ENNReal.toReal_ofReal hω
        refine ⟨hI, ?_⟩
        rw [integral_eq_lintegral_of_nonneg_ae (hWnn t ht) hWm']
        exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (add_nonneg (mul_nonneg hK ht) zero_le_two) (mul_nonneg zero_le_four (mul_nonneg (sq_nonneg _) ht))) hlint
      have hWint : ∀ t, 0 ≤ t → Integrable (W t) P := fun t ht => (hWbound t ht).1
      have hWgrowth : ∃ C, 0 ≤ C ∧ ∀ t, 1 ≤ t → ∫ ω, W t ω ∂P ≤ C * t := by
        refine ⟨(|M.θ0| + |M.θ M.L|) + 2 + 4 * M.σ^2, add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_two) (mul_nonneg zero_le_four (sq_nonneg _)), fun t ht => ?_⟩
        refine ((hWbound t (by linarith)).2).trans ?_
        nlinarith [sq_nonneg M.σ]
      have hae : ∀ t, 0 ≤ t → (fun ω => relativeValue M v (W t ω)) =ᵐ[P]
          fun ω => relativeValue M v (max (W t ω) 0) := by
        intro t ht
        filter_upwards [hWnn t ht] with ω hω
        rw [max_eq_left hω]
      have hpart2 : ∀ t : ℝ, 0 ≤ t → Integrable (fun ω => relativeValue M v (W t ω)) P := by
        intro t ht
        refine (Integrable.congr ?_ (hae t ht).symm)
        refine Integrable.mono' ((hWint t ht).const_mul M.p)
          (hrvc.comp_stronglyMeasurable (hWmeas t ht)).aestronglyMeasurable ?_
        filter_upwards [hWnn t ht] with ω hω
        rw [max_eq_left hω, Real.norm_eq_abs]
        have := hrv _ hω
        rw [abs_le]; constructor <;> nlinarith
      refine ⟨?_, hpart2, ?_⟩
      · have hσ : 0 < M.σ := hM.2.2.2.2.2.2.2.2
        -- L² bounded, convergence in measure
        have hL1 : ∀ (T : ℕ → Ω → ℝ) (Y : Ω → ℝ) (K : ℝ), 0 ≤ K → (∀ n, MemLp (T n) 2 P) →
            (∀ n, ∫ ω, T n ω ∂P = 0) → (∀ n, ∫ ω, (T n ω)^2 ∂P ≤ K) →
            TendstoInMeasure P T atTop Y → Integrable Y P ∧ ∫ ω, Y ω ∂P = 0 := by
          intro T Y K hK hT2 hT0 hTK hTY
          obtain ⟨ns, hns, hae⟩ := hTY.exists_seq_tendsto_ae
          have hYm : AEStronglyMeasurable Y P :=
            aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hT2 (ns i)).1) hae
          have hlin : ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P ≤ ENNReal.ofReal K := by
            calc ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P
                = ∫⁻ ω, liminf (fun i => ENNReal.ofReal (T (ns i) ω ^ 2)) atTop ∂P := by
                  apply lintegral_congr_ae
                  filter_upwards [hae] with ω hω
                  exact (((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq).symm
              _ ≤ liminf (fun i => ∫⁻ ω, ENNReal.ofReal (T (ns i) ω ^ 2) ∂P) atTop := by
                  apply lintegral_liminf_le'
                  intro i
                  exact ((hT2 (ns i)).1.aemeasurable.pow_const 2).ennreal_ofReal
              _ ≤ liminf (fun i : ℕ => ENNReal.ofReal K) atTop := by
                  refine liminf_le_liminf (Eventually.of_forall (fun i => ?_))
                  show ∫⁻ ω, ENNReal.ofReal (T (ns i) ω ^ 2) ∂P ≤ ENNReal.ofReal K
                  rw [← ofReal_integral_eq_lintegral_ofReal (hT2 (ns i)).integrable_sq
                    (Eventually.of_forall fun ω => sq_nonneg _)]
                  exact ENNReal.ofReal_le_ofReal (hTK _)
              _ = ENNReal.ofReal K := by simp
          have hYsqm : AEStronglyMeasurable (fun ω => Y ω ^ 2) P := hYm.pow 2
          have hYsq : Integrable (fun ω => Y ω ^ 2) P := by
            refine ⟨hYsqm, ?_⟩
            rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
            exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
          have hYK : ∫ ω, Y ω ^ 2 ∂P ≤ K := by
            rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _) hYsqm]
            exact ENNReal.toReal_le_of_le_ofReal hK hlin
          have hY2 : MemLp Y 2 P := (memLp_two_iff_integrable_sq hYm).2 hYsq
          have hYi : Integrable Y P := hY2.integrable (by norm_num)
          refine ⟨hYi, ?_⟩
          have key : ∀ ε : ℝ, 0 < ε → |∫ ω, Y ω ∂P| ≤ ε * (1 + 4 * K) := by
            intro ε hε
            have hm := (tendstoInMeasure_iff_norm.1 hTY) ε hε
            have hm' : Tendsto (fun n => ε + ε * (4 * K) + (1 / (4 * ε)) * (P {x | ε ≤ ‖T n x - Y x‖}).toReal)
                atTop (𝓝 (ε + ε * (4 * K) + (1 / (4 * ε)) * 0)) := by
              have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
              exact tendsto_const_nhds.add (this.const_mul _)
            have : |∫ ω, Y ω ∂P| ≤ ε + ε * (4 * K) + (1 / (4 * ε)) * 0 := by
              refine ge_of_tendsto' hm' (fun n => ?_)
              have hTi : Integrable (T n) P := (hT2 n).integrable (by norm_num)
              have e1 : ∫ ω, Y ω ∂P = ∫ ω, (Y ω - T n ω) ∂P := by
                rw [integral_sub hYi hTi, hT0 n, sub_zero]
              set A := toMeasurable P {x | ε ≤ ‖T n x - Y x‖} with hA
              have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
              have hAP : P A = P {x | ε ≤ ‖T n x - Y x‖} := measure_toMeasurable _
              have hi1 : Integrable (fun ω => ε * (2 * T n ω ^ 2 + 2 * Y ω ^ 2)) P :=
                (((hT2 n).integrable_sq.const_mul 2).add (hYsq.const_mul 2)).const_mul ε
              have hi2 : Integrable (A.indicator (fun _ => 1 / (4 * ε))) P :=
                (integrable_const _).indicator hAm
              have hi3 : Integrable (fun ω => ε + ε * (2 * T n ω ^ 2 + 2 * Y ω ^ 2)) P :=
                (integrable_const ε).add hi1
              rw [e1]
              refine (abs_integral_le_integral_abs).trans ?_
              calc ∫ ω, |Y ω - T n ω| ∂P
                  ≤ ∫ ω, ((ε + ε * (2 * T n ω ^ 2 + 2 * Y ω ^ 2)) + A.indicator (fun _ => 1 / (4 * ε)) ω) ∂P := by
                    refine integral_mono (hYi.sub hTi).abs (hi3.add hi2) (fun ω => ?_)
                    show |Y ω - T n ω| ≤ (ε + ε * (2 * T n ω ^ 2 + 2 * Y ω ^ 2)) + A.indicator (fun _ => 1 / (4 * ε)) ω
                    have hnn : 0 ≤ ε * (2 * T n ω ^ 2 + 2 * Y ω ^ 2) := mul_nonneg hε.le (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (mul_nonneg zero_le_two (sq_nonneg _)))
                    by_cases hω : ω ∈ A
                    · rw [Set.indicator_of_mem hω]
                      have h1 : |Y ω - T n ω| ≤ ε * |Y ω - T n ω| ^ 2 + 1 / (4 * ε) := by
                        have h2 : ε * |Y ω - T n ω| ^ 2 + 1 / (4 * ε) - |Y ω - T n ω|
                            = (2 * ε * |Y ω - T n ω| - 1) ^ 2 / (4 * ε) := by
                          field_simp; ring
                        have h3 : 0 ≤ (2 * ε * |Y ω - T n ω| - 1) ^ 2 / (4 * ε) := div_nonneg (sq_nonneg _) (mul_nonneg zero_le_four hε.le)
                        linarith
                      have h4 : |Y ω - T n ω| ^ 2 ≤ 2 * T n ω ^ 2 + 2 * Y ω ^ 2 := by
                        rw [sq_abs]; linarith [sq_nonneg (Y ω + T n ω)]
                      linarith [mul_le_mul_of_nonneg_left h4 hε.le]
                    · rw [Set.indicator_of_notMem hω]
                      have : ¬ (ε ≤ ‖T n ω - Y ω‖) := fun h => hω (subset_toMeasurable _ _ h)
                      rw [Real.norm_eq_abs, abs_sub_comm] at this
                      linarith [not_le.1 this]
                _ = ε + ε * (2 * ∫ ω, T n ω ^ 2 ∂P + 2 * ∫ ω, Y ω ^ 2 ∂P) + (1 / (4 * ε)) * (P {x | ε ≤ ‖T n x - Y x‖}).toReal := by
                    rw [integral_add hi3 hi2, integral_add (integrable_const ε) hi1, integral_const_mul,
                      integral_add ((hT2 n).integrable_sq.const_mul 2) (hYsq.const_mul 2),
                      integral_const_mul, integral_const_mul, integral_indicator hAm, setIntegral_const,
                      ← hAP]
                    simp [Measure.real, mul_comm]
                _ ≤ _ := by
                    have h1 := hTK n
                    have : ε * (2 * ∫ ω, T n ω ^ 2 ∂P + 2 * ∫ ω, Y ω ^ 2 ∂P) ≤ ε * (4 * K) := by
                      apply mul_le_mul_of_nonneg_left _ hε.le
                      linarith
                    linarith
            linarith
          by_contra hne
          have hpos' : 0 < |∫ ω, Y ω ∂P| := abs_pos.2 hne
          have hk4 : 0 < 1 + 4 * K := by linarith
          have := key (|∫ ω, Y ω ∂P| / (2 * (1 + 4 * K))) (div_pos hpos' (mul_pos two_pos hk4))
          have h2 : |∫ ω, Y ω ∂P| / (2 * (1 + 4 * K)) * (1 + 4 * K) = |∫ ω, Y ω ∂P| / 2 := by
            field_simp
          linarith
        -- independence factorisation
        have hind : ∀ (g : Ω → ℝ) (a b : ℝ), 0 ≤ a → a ≤ b → StronglyMeasurable[𝔽 a] g →
            (∫ ω, g ω * (X b ω - X a ω) ∂P = 0) ∧
            (∫ ω, g ω * (X b ω - X a ω)^2 ∂P = (∫ ω, g ω ∂P) * (M.σ^2 * (b - a))) := by
          intro g a b ha hab hg
          have hDm : Measurable (fun ω => X b ω - X a ω) := (hXmeas b (ha.trans hab)).sub (hXmeas a ha)
          have hgm : Measurable g := (hg.mono (𝔽.le a)).measurable
          have hI : ProbabilityTheory.IndepFun g (fun ω => X b ω - X a ω) P := by
            rw [ProbabilityTheory.IndepFun_iff_Indep]
            exact ProbabilityTheory.indep_of_indep_of_le_left (hXinc a b ha hab).1.symm hg.measurable.comap_le
          have hI2 : ProbabilityTheory.IndepFun g (fun ω => (X b ω - X a ω)^2) P :=
            hI.comp (φ := id) (ψ := fun x : ℝ => x^2) measurable_id (measurable_id.pow_const 2)
          constructor
          · rw [hI.integral_fun_mul_eq_mul_integral hgm.aestronglyMeasurable hDm.aestronglyMeasurable,
              (hD a b ha hab).2.1, mul_zero]
          · rw [hI2.integral_fun_mul_eq_mul_integral hgm.aestronglyMeasurable (hDm.pow_const 2).aestronglyMeasurable,
              (hD a b ha hab).2.2]
        -- Ito isometry for elementary sums
        have hiso : ∀ (τ : ℕ → ℝ), (∀ k, 0 ≤ τ k) → Monotone τ → ∀ (N : ℕ) (b : ℕ → Ω → ℝ) (C : ℝ),
            (∀ k < N, StronglyMeasurable[𝔽 (τ k)] (b k)) → (∀ k < N, ∀ ω, |b k ω| ≤ C) →
            ∀ m ≤ N, StronglyMeasurable[𝔽 (τ m)] (fun ω => ∑ k ∈ Finset.range m, b k ω * (X (τ (k+1)) ω - X (τ k) ω)) ∧
              MemLp (fun ω => ∑ k ∈ Finset.range m, b k ω * (X (τ (k+1)) ω - X (τ k) ω)) 2 P ∧
              (∫ ω, ∑ k ∈ Finset.range m, b k ω * (X (τ (k+1)) ω - X (τ k) ω) ∂P) = 0 ∧
              (∫ ω, (∑ k ∈ Finset.range m, b k ω * (X (τ (k+1)) ω - X (τ k) ω))^2 ∂P) =
                ∑ k ∈ Finset.range m, (∫ ω, b k ω ^ 2 ∂P) * (M.σ^2 * (τ (k+1) - τ k)) := by
          intro τ hτ0 hτm N b C hbm hbC m
          induction m with
          | zero =>
            intro _
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [Finset.range_zero, Finset.sum_empty]; exact stronglyMeasurable_const
            · simp only [Finset.range_zero, Finset.sum_empty]; exact MemLp.zero'
            · simp
            · simp
          | succ m ih =>
            intro hm
            obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
            have hmN : m < N := by omega
            have hle : τ m ≤ τ (m+1) := hτm (Nat.le_succ m)
            obtain ⟨d1, d2, d3⟩ := hD (τ m) (τ (m+1)) (hτ0 m) hle
            set S : Ω → ℝ := fun ω => ∑ k ∈ Finset.range m, b k ω * (X (τ (k+1)) ω - X (τ k) ω) with hS
            set D : Ω → ℝ := fun ω => X (τ (m+1)) ω - X (τ m) ω with hDdef
            have hb := hbm m hmN
            have hb' : AEStronglyMeasurable (b m) P := (hb.mono (𝔽.le _)).aestronglyMeasurable
            have hbD : MemLp (fun ω => b m ω * D ω) 2 P := by
              refine MemLp.of_le_mul (c := C) d1 (hb'.mul d1.1) (Eventually.of_forall fun ω => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hbC m hmN ω) (norm_nonneg _)
            have hSb : MemLp (fun ω => b m ω * S ω) 2 P := by
              refine MemLp.of_le_mul (c := C) i2 (hb'.mul i2.1) (Eventually.of_forall fun ω => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hbC m hmN ω) (norm_nonneg _)
            have hsum : (fun ω => ∑ k ∈ Finset.range (m+1), b k ω * (X (τ (k+1)) ω - X (τ k) ω)) =
                fun ω => S ω + b m ω * D ω := by
              funext ω; rw [Finset.sum_range_succ]
            have hsum' : ∀ ω, ∑ k ∈ Finset.range (m+1), b k ω * (X (τ (k+1)) ω - X (τ k) ω) =
                S ω + b m ω * D ω := fun ω => congrFun hsum ω
            have hSmem : MemLp S 2 P := i2
            have hSi : Integrable S P := i2.integrable (by norm_num)
            have hbDi : Integrable (fun ω => b m ω * D ω) P := hbD.integrable (by norm_num)
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [hsum]
              exact (i1.mono (𝔽.mono hle)).add ((hb.mono (𝔽.mono hle)).mul
                ((hXm _ (hτ0 _)).sub ((hXm _ (hτ0 _)).mono (𝔽.mono hle))))
            · rw [hsum]; exact i2.add hbD
            · simp only [hsum']
              rw [integral_add hSi hbDi, i3, (hind (b m) _ _ (hτ0 m) hle hb).1, add_zero]
            · simp only [hsum']
              have hexp : ∀ ω, (S ω + b m ω * D ω)^2 = S ω ^2 + (2 * ((b m ω * S ω) * D ω) + b m ω ^ 2 * D ω ^ 2) := by
                intro ω; ring
              simp only [hexp]
              have j1 : Integrable (fun ω => S ω ^ 2) P := i2.integrable_sq
              have j2 : Integrable (fun ω => 2 * ((b m ω * S ω) * D ω)) P := (hSb.integrable_mul d1).const_mul 2
              have j3 : Integrable (fun ω => b m ω ^ 2 * D ω ^ 2) P := by
                refine hbD.integrable_sq.congr (Eventually.of_forall fun ω => ?_)
                show (b m ω * D ω)^2 = _; ring
              have j23 : Integrable (fun ω => 2 * ((b m ω * S ω) * D ω) + b m ω ^ 2 * D ω ^ 2) P := j2.add j3
              rw [integral_add j1 j23, integral_add j2 j3, integral_const_mul,
                (hind (fun ω => b m ω * S ω) _ _ (hτ0 m) hle (hb.mul i1)).1,
                (hind (fun ω => b m ω ^ 2) _ _ (hτ0 m) hle (hb.pow 2)).2, Finset.sum_range_succ, i4]
              ring
        intro J hJ t
        obtain ⟨a, ham, hab, hconv, hsumconv⟩ := hJ.2 t
        set T : ℝ := (t : ℝ) with hTdef
        have hT0 : 0 ≤ T := t.2
        set K : ℝ := 2 + 2 * (M.p^2 * T) with hKdef
        have hK0 : 0 ≤ K := add_nonneg zero_le_two (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hT0))
        set τ : ℕ → ℕ → ℝ := fun n k => (k:ℝ) * T / 2^n with hτdef
        have hτ0 : ∀ n k, 0 ≤ τ n k := fun n k => div_nonneg (mul_nonneg (Nat.cast_nonneg k) hT0) (pow_nonneg zero_le_two n)
        have hτm : ∀ n, Monotone (τ n) := by
          intro n i j hij
          simp only [hτdef]
          have : (i:ℝ) ≤ j := by exact_mod_cast hij
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hT0) (pow_nonneg zero_le_two n)
        have hτd : ∀ n k, τ n (k+1) - τ n k = T / 2^n := by
          intro n k; simp only [hτdef]; push_cast; ring
        have hcoe1 : ∀ n k : ℕ, (((k:ℝ≥0) * t / (2:ℝ≥0)^n : ℝ≥0) : ℝ) = τ n k := by
          intro n k; simp [hτdef, hTdef]
        have hcoe2 : ∀ n k : ℕ, ((((k:ℝ≥0) + 1) * t / (2:ℝ≥0)^n : ℝ≥0) : ℝ) = τ n (k+1) := by
          intro n k; simp [hτdef, hTdef]
        set Δ : ℕ → ℝ := fun n => T / 2^n with hΔ
        have hΔ0 : ∀ n, 0 ≤ Δ n := fun n => div_nonneg hT0 (pow_nonneg zero_le_two n)
        -- truncated coefficients
        set Q : ℕ → ℕ → Ω → ℝ := fun n k ω => ∑ j ∈ Finset.range k, a n j ω ^ 2 * Δ n with hQ
        set b : ℕ → ℕ → Ω → ℝ := fun n k ω => if Q n (k+1) ω ≤ K then a n k ω / M.σ else 0 with hb
        have ham' : ∀ n k, k < 2^n → StronglyMeasurable[𝔽 (τ n k)] (a n k) := by
          intro n k hk
          rw [← hcoe1]
          exact (ham n k hk).stronglyMeasurable
        have hQmono : ∀ n ω, Monotone (fun k => Q n k ω) := by
          intro n ω
          apply monotone_nat_of_le_succ
          intro k
          simp only [hQ, Finset.sum_range_succ]
          have := mul_nonneg (sq_nonneg (a n k ω)) (hΔ0 n)
          linarith
        have hbm : ∀ n, ∀ k < 2^n, StronglyMeasurable[𝔽 (τ n k)] (b n k) := by
          intro n k hk
          have hQm : Measurable[𝔽 (τ n k)] (Q n (k+1)) := by
            simp only [hQ]
            refine Finset.measurable_sum _ (fun j hj => ?_)
            have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            exact (((ham' n j (by omega)).mono (𝔽.mono (hτm n hj'))).measurable.pow_const 2).mul_const _
          simp only [hb]
          have hset : MeasurableSet[𝔽 (τ n k)] {ω | Q n (k+1) ω ≤ K} := hQm measurableSet_Iic
          exact (Measurable.ite hset ((ham' n k hk).measurable.div_const _) measurable_const).stronglyMeasurable
        have hbC : ∀ n, ∃ C, ∀ k < 2^n, ∀ ω, |b n k ω| ≤ C := by
          intro n
          obtain ⟨C, hC⟩ := hab n
          refine ⟨C / M.σ, fun k hk ω => ?_⟩
          have h1 := hC k hk ω
          have h0 : 0 ≤ C := (abs_nonneg _).trans h1
          simp only [hb]
          split_ifs
          · rw [abs_div, abs_of_pos hσ]; exact div_le_div_of_nonneg_right h1 hσ.le
          · rw [abs_zero]; exact div_nonneg h0 hσ.le
        have hbK : ∀ n ω m, ∑ k ∈ Finset.range m, b n k ω ^ 2 * (M.σ^2 * Δ n) ≤ min K (Q n m ω) := by
          intro n ω m
          induction m with
          | zero => simp [hQ, hK0]
          | succ m ih =>
            rw [Finset.sum_range_succ]
            have ih1 := ih.trans (min_le_left _ _)
            have ih2 := ih.trans (min_le_right _ _)
            have hmono : Q n m ω ≤ Q n (m+1) ω := hQmono n ω (Nat.le_succ m)
            have hQs : Q n (m+1) ω = Q n m ω + a n m ω ^ 2 * Δ n := by
              simp only [hQ, Finset.sum_range_succ]
            by_cases h : Q n (m+1) ω ≤ K
            · have e : b n m ω ^ 2 * (M.σ^2 * Δ n) = a n m ω ^ 2 * Δ n := by
                simp only [hb, if_pos h]; field_simp
              rw [e]
              apply le_min <;> linarith
            · have e : b n m ω ^ 2 * (M.σ^2 * Δ n) = 0 := by
                simp only [hb, if_neg h]; ring
              rw [e]
              apply le_min <;> linarith
        set S : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range (2^n), b n k ω * (X (τ n (k+1)) ω - X (τ n k) ω) with hS
        have hSprop : ∀ n, MemLp (S n) 2 P ∧ (∫ ω, S n ω ∂P = 0) ∧ ∫ ω, (S n ω)^2 ∂P ≤ K := by
          intro n
          obtain ⟨C, hC⟩ := hbC n
          obtain ⟨-, h2, h3, h4⟩ := hiso (τ n) (hτ0 n) (hτm n) (2^n) (b n) C (hbm n) hC (2^n) le_rfl
          refine ⟨h2, h3, ?_⟩
          simp only [hS]
          rw [h4]
          have hbi : ∀ k ∈ Finset.range (2^n), Integrable (fun ω => b n k ω ^ 2 * (M.σ^2 * Δ n)) P := by
            intro k hk
            have hk' := Finset.mem_range.1 hk
            have hbmk : AEStronglyMeasurable (b n k) P := ((hbm n k hk').mono (𝔽.le _)).aestronglyMeasurable
            have : MemLp (b n k) 2 P := MemLp.of_bound hbmk C (Eventually.of_forall fun ω => hC k hk' ω)
            exact this.integrable_sq.mul_const _
          calc ∑ k ∈ Finset.range (2^n), (∫ ω, b n k ω ^ 2 ∂P) * (M.σ^2 * (τ n (k+1) - τ n k))
              = ∑ k ∈ Finset.range (2^n), ∫ ω, b n k ω ^ 2 * (M.σ^2 * Δ n) ∂P := by
                refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [integral_mul_const, hτd]
            _ = ∫ ω, ∑ k ∈ Finset.range (2^n), b n k ω ^ 2 * (M.σ^2 * Δ n) ∂P := (integral_finsetSum _ hbi).symm
            _ ≤ ∫ ω, K ∂P := by
                refine integral_mono (integrable_finsetSum _ hbi) (integrable_const K) (fun ω => ?_)
                exact (hbK n ω (2^n)).trans (min_le_left _ _)
            _ = K := by simp
        -- pathwise: small error forces no truncation
        have hgood : ∀ᵐ ω ∂P, ∀ n, (∫ u in (0 : ℝ)..t.val,
              (EthierKurtz.itoStepValue t n (a n) u ω - (v (W (u.toNNReal) ω) - M.p)) ^ 2) < 1 →
              S n ω = EthierKurtz.itoStepSum (fun t ω => X t ω / M.σ) t n (a n) ω := by
          filter_upwards [hW.2.2] with ω hω n hn
          obtain ⟨hWc, -, -, hWeq⟩ := hω
          have hWnn : ∀ u, 0 ≤ u → 0 ≤ W u ω := fun u hu => (hWeq u hu).1
          set H : ℝ → ℝ := fun u => v (W (u.toNNReal) ω) - M.p with hH
          have hHc : ContinuousOn H (Set.Ici 0) := by
            have h1 : ContinuousOn (fun u => v (W u ω) - M.p) (Set.Ici 0) :=
              (hvcont.comp hWc (fun u hu => Set.mem_Ici.2 (hWnn u hu))).sub continuousOn_const
            refine h1.congr (fun u hu => ?_)
            simp only [hH, Real.coe_toNNReal u hu]
          have hHb : ∀ u, 0 ≤ u → H u ^ 2 ≤ M.p ^ 2 := by
            intro u hu
            simp only [hH, Real.coe_toNNReal u hu]
            have h1 := hvle _ (hWnn u hu)
            have h2 := hvge _ (hWnn u hu)
            linarith [mul_nonneg h2 (show 0 ≤ 2 * M.p - v (W u ω) by linarith)]
          set f : ℝ → ℝ := fun u => (EthierKurtz.itoStepValue t n (a n) u ω - H u) ^ 2 with hf
          have hstep : ∀ k < 2^n, ∀ u ∈ Set.Ioc (τ n k) (τ n (k+1)), f u = (a n k ω - H u)^2 := by
            intro k hk u hu
            have : EthierKurtz.itoStepValue t n (a n) u ω = a n k ω := by
              unfold EthierKurtz.itoStepValue
              rw [Finset.sum_eq_single k]
              · rw [if_pos]
                have h2 := hu.2
                simp only [hτdef] at h2
                push_cast at h2
                exact ⟨hu.1, h2⟩
              · intro j hj hjk
                rw [if_neg]
                rintro ⟨h1, h2⟩
                have h1' : τ n j < u := h1
                have h2' : u ≤ τ n (j+1) := by simp only [hτdef]; push_cast; exact h2
                rcases lt_or_gt_of_ne hjk with h | h
                · have : τ n (j+1) ≤ τ n k := hτm n h
                  linarith [hu.1]
                · have : τ n (k+1) ≤ τ n j := hτm n h
                  linarith [hu.2]
              · intro h; exact absurd (Finset.mem_range.2 hk) h
            simp only [hf, this]
          have hcts : ∀ k, ContinuousOn (fun u => (a n k ω - H u)^2) (Set.uIcc (τ n k) (τ n (k+1))) := by
            intro k
            refine ((continuousOn_const.sub hHc).pow 2).mono ?_
            rw [Set.uIcc_of_le (hτm n (Nat.le_succ k))]
            exact fun u hu => Set.mem_Ici.2 ((hτ0 n k).trans hu.1)
          have hfi : ∀ k < 2^n, IntervalIntegrable f volume (τ n k) (τ n (k+1)) := by
            intro k hk
            refine ((hcts k).intervalIntegrable).congr ?_
            rw [Set.uIoc_of_le (hτm n (Nat.le_succ k))]
            exact fun u hu => (hstep k hk u hu).symm
          have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := τ n) (n := 2^n) hfi
          have e0 : τ n 0 = 0 := by simp [hτdef]
          have e1 : τ n (2^n) = t.val := by
            simp only [hτdef]; push_cast; field_simp; rfl
          rw [e0, e1] at hsplit
          have hlow : ∀ k ∈ Finset.range (2^n), Δ n * (a n k ω ^ 2 / 2 - M.p^2) ≤ ∫ u in (τ n k)..(τ n (k+1)), f u := by
            intro k hk
            have hk' := Finset.mem_range.1 hk
            have hle : τ n k ≤ τ n (k+1) := hτm n (Nat.le_succ k)
            have e2 : ∫ u in (τ n k)..(τ n (k+1)), f u = ∫ u in (τ n k)..(τ n (k+1)), (a n k ω - H u)^2 := by
              apply intervalIntegral.integral_congr_ae
              refine Eventually.of_forall (fun u hu => ?_)
              rw [Set.uIoc_of_le hle] at hu
              exact hstep k hk' u hu
            rw [e2]
            have h3 := intervalIntegral.integral_mono_on (μ := volume) hle (intervalIntegrable_const (c := a n k ω ^ 2 / 2 - M.p^2))
              ((hcts k).intervalIntegrable) (fun u hu => by
                have h4 := hHb u ((hτ0 n k).trans hu.1)
                show a n k ω ^ 2 / 2 - M.p^2 ≤ (a n k ω - H u)^2
                linarith [sq_nonneg (a n k ω - 2 * H u)])
            rw [intervalIntegral.integral_const, hτd, smul_eq_mul] at h3
            exact h3
          have hsumlow := Finset.sum_le_sum hlow
          rw [hsplit] at hsumlow
          have hQK : Q n (2^n) ω ≤ K := by
            have e3 : ∑ k ∈ Finset.range (2^n), Δ n * (a n k ω ^ 2 / 2 - M.p^2) = Q n (2^n) ω / 2 - M.p^2 * T := by
              simp only [mul_sub, Finset.sum_sub_distrib, hQ, Finset.sum_div]
              congr 1
              · exact Finset.sum_congr rfl (fun k _ => by ring)
              · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                simp only [hΔ]; push_cast; field_simp
            rw [e3] at hsumlow
            have : (∫ u in (0 : ℝ)..t.val, f u) < 1 := hn
            simp only [hKdef]
            linarith
          simp only [hS, EthierKurtz.itoStepSum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk' : k + 1 ≤ 2^n := Finset.mem_range.1 hk
          have : Q n (k+1) ω ≤ K := (hQmono n ω hk').trans hQK
          simp only [hb, if_pos this, hcoe1, hcoe2]
          ring
        have hSconv : TendstoInMeasure P S atTop (J t) := by
          intro ε hε
          have c1 := hsumconv ε hε
          have c2 := (tendstoInMeasure_iff_norm.1 hconv) 1 one_pos
          have c3 := c1.add c2
          rw [add_zero] at c3
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds c3 (fun n => zero_le) (fun n => ?_)
          refine (measure_mono_ae ?_).trans (measure_union_le _ _)
          filter_upwards [hgood] with ω hω hmem
          by_cases hlt : (∫ u in (0 : ℝ)..t.val,
              (EthierKurtz.itoStepValue t n (a n) u ω - (v (W (u.toNNReal) ω) - M.p)) ^ 2) < 1
          · left
            have := hω n hlt
            show ε ≤ edist _ _
            rw [← this]; exact hmem
          · right
            show (1:ℝ) ≤ ‖_ - _‖
            rw [sub_zero, Real.norm_eq_abs]
            exact (not_lt.1 hlt).trans (le_abs_self _)
        exact hL1 S (J t) K hK0 (fun n => (hSprop n).1) (fun n => (hSprop n).2.1) (fun n => (hSprop n).2.2) hSconv
      · obtain ⟨C, hC0, hC⟩ := hWgrowth
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨C', hC'⟩ := hsub (ε / (2 * (C + 1))) (by positivity)
        have hC'0 : 0 ≤ C' := by have := hC' 0 le_rfl; simp at this; linarith [abs_nonneg (relativeValue M v 0)]
        refine ⟨max 1 (2 * C' / ε + 1), fun t ht => ?_⟩
        have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
        have ht2 : 2 * C' / ε + 1 ≤ t := le_trans (le_max_right _ _) ht
        have htpos : 0 < t := by linarith
        have hbound : |∫ ω, relativeValue M v (W t ω) ∂P| ≤ ε / (2 * (C + 1)) * (C * t) + C' := by
          refine (abs_integral_le_integral_abs).trans ?_
          have hi : Integrable (fun ω => ε / (2 * (C + 1)) * W t ω + C') P :=
            ((hWint t htpos.le).const_mul _).add (integrable_const _)
          calc ∫ ω, |relativeValue M v (W t ω)| ∂P
              ≤ ∫ ω, (ε / (2 * (C + 1)) * W t ω + C') ∂P := by
                apply integral_mono_ae (hpart2 t htpos.le).abs hi
                filter_upwards [hWnn t htpos.le] with ω hω
                exact hC' _ hω
            _ = ε / (2 * (C + 1)) * ∫ ω, W t ω ∂P + C' := by
                rw [integral_add ((hWint t htpos.le).const_mul _) (integrable_const _), integral_const_mul]
                simp
            _ ≤ ε / (2 * (C + 1)) * (C * t) + C' := by
                gcongr
                exact hC t ht1
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htpos, div_lt_iff₀ htpos]
        have h1 : ε / (2 * (C + 1)) * (C * t) ≤ ε / 2 * t := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have : ε * (C * t) ≤ ε * ((C+1) * t) := by gcongr; linarith
          linarith
        have h2 : C' < ε / 2 * t := by
          have : 2 * C' / ε < t := by linarith
          rw [div_lt_iff₀ hε] at this
          linarith
        linarith
