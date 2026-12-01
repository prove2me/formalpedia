-- Prove2me | solution 1 for Kyprianou.Ch04.exercise49StoppedRectangleIicV7
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T04:10:33.935104+00:00
-- url     : https://prove2.me/submissions/cfdef762-ace4-4cfc-b016-713ed28fb14b

import Mathlib
import Theorems.hex_98.hex_34.Thm_Kyprianou_Ch04_exercise49StoppedPathProductLevelKV7
import Theorems.hex_e4.hex_23.Thm_Kyprianou_Ch04_exercise49StoppedDeficitFatouV7
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
    (a : Ω → NNReal) (ha : ∀ w, τ w ≠ ⊤ → τ w = (a w : WithTop NNReal))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hmA : Measurable a) (hProg : IsStronglyProgressive F X)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s+u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P)
    (τ' : ℕ → Ω → WithTop NNReal) (hτ' : ∀ k, IsStoppingTime F (τ' k))
    (hτ'ge : ∀ k w, τ w ≤ τ' k w)
    (hτ'cnt : ∀ k, (Set.range (τ' k)).Countable)
    (hτ'lim : ∀ w, Tendsto (fun k => τ' k w) atTop (nhds (τ w)))
    (r : ℝ) (s : Finset NNReal) (q : NNReal → ℝ) :
    (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic r ∧
        ∀ i ∈ s, (fun u => X (a w + u) w - X (a w) w) i ∈ Ici (q i)}
      = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic r}
        * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} := by
  -- The set `{τ ≠ ⊤}` is measurable: it is a countable union of sublevel sets.
  have hD : MeasurableSet {w | τ w ≠ ⊤} := by
    have hDeq : {w | τ w ≠ ⊤}
        = ⋃ n : ℕ, {w | τ w ≤ ((n : NNReal) : WithTop NNReal)} := by
      ext w
      simp only [mem_iUnion, mem_setOf_eq]
      constructor
      · intro hw
        obtain ⟨t, ht⟩ : ∃ t : NNReal, (t : WithTop NNReal) = τ w :=
          WithTop.ne_top_iff_exists.mp hw
        refine ⟨⌈t⌉₊, ?_⟩
        rw [← ht]
        exact_mod_cast Nat.le_ceil t
      · rintro ⟨n, hn⟩ htop
        rw [htop] at hn
        exact (lt_irrefl (⊤ : WithTop NNReal)) (lt_of_le_of_lt hn (WithTop.coe_lt_top _))
    rw [hDeq]
    exact MeasurableSet.iUnion (fun n => hτ.measurable' measurableSet_Iic)
  -- On `{τ ≠ ⊤}`, the stopped value at `τ` is `X (a w) w`.
  have htop : ∀ w ∈ {w | τ w ≠ ⊤}, (τ w).untopA = a w := by
    intro w hw
    rw [ha w hw, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  have hmeas : Measurable (stoppedValue X τ) :=
    (measurable_stoppedValue hProg hτ).mono hτ.measurableSpace_le le_rfl
  have hstop : ∀ w ∈ {w | τ w ≠ ⊤}, stoppedValue X τ w = X (a w) w := by
    intro w hw
    show X (τ w).untopA w = X (a w) w
    rw [htop w hw]
  have hEq : (fun w => -X (a w) w)
      =ᵐ[P.restrict {w | τ w ≠ ⊤}] (- stoppedValue X τ) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hD]
    exact Filter.Eventually.of_forall (fun w hw => by
      show -X (a w) w = -(stoppedValue X τ w)
      rw [hstop w hw])
  have hI : AEMeasurable (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤}) := by
    apply AEMeasurable.congr (hmeas.neg.aemeasurable)
    rw [Filter.EventuallyEq, ae_restrict_iff' hD]
    exact Filter.Eventually.of_forall (fun w hw => by
      show -(stoppedValue X τ w) = -X (a w) w
      rw [hstop w hw])
  -- Eventually `τ' k w ≠ ⊤` on `{τ ≠ ⊤}`.
  have hne : ∀ w, τ w ≠ ⊤ → ∀ᶠ k in atTop, τ' k w ≠ ⊤ := by
    intro w hw
    have hmem : ∀ᶠ k in atTop, τ' k w ∈ Iio ((a w + 1 : NNReal) : WithTop NNReal) :=
      (hτ'lim w).eventually (isOpen_Iio.mem_nhds (by
        rw [ha w hw]
        show (a w : WithTop NNReal) < ((a w + 1 : NNReal) : WithTop NNReal)
        exact_mod_cast lt_add_one (a w)))
    filter_upwards [hmem] with k hk htopk
    rw [htopk] at hk
    exact (lt_irrefl (⊤ : WithTop NNReal) (lt_of_lt_of_le hk le_top)).elim
  -- Measurability of `w ↦ X (b w) w` for any measurable time `b`:
  -- dyadic ceiling approximation of `b` from above + right-continuity.
  have hXa : ∀ b : Ω → NNReal, Measurable b →
      Measurable (fun w => X (b w) w) := by
    intro b hb
    set B : ℕ → Ω → NNReal := fun n w =>
      (⌈(2:ℝ)^n * (b w : ℝ)⌉₊ : NNReal) * ((2:NNReal)^n)⁻¹ with hBdef
    have hB : ∀ n w, B n w
        = (⌈(2:ℝ)^n * (b w : ℝ)⌉₊ : NNReal) * ((2:NNReal)^n)⁻¹ := fun n w => rfl
    have hcoe : ∀ n w, ((B n w : NNReal) : ℝ)
        = (⌈(2:ℝ)^n * (b w : ℝ)⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ := by
      intro n w
      simp only [hB n w, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_pow,
        NNReal.coe_natCast, NNReal.coe_ofNat]
    have hceil_ge : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
        x ≤ (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ := by
      intro n x hx
      have h2n : (0:ℝ) < (2:ℝ)^n := pow_pos (by norm_num) n
      calc x = ((2:ℝ)^n)⁻¹ * ((2:ℝ)^n * x) := by
              rw [inv_mul_cancel_left₀ (ne_of_gt h2n)]
        _ ≤ ((2:ℝ)^n)⁻¹ * (⌈(2:ℝ)^n * x⌉₊ : ℝ) :=
              mul_le_mul_of_nonneg_left (Nat.le_ceil _) (inv_nonneg.2 h2n.le)
        _ = (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ := mul_comm _ _
    have hceil_lim : ∀ (x : ℝ), 0 ≤ x →
        Tendsto (fun n => (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹) atTop (𝓝 x) := by
      intro x hx
      have h0 : ∀ n, 0 ≤ (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ - x :=
        fun n => sub_nonneg.2 (hceil_ge n x hx)
      have h1 : ∀ n, (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ - x ≤ (2⁻¹ : ℝ)^n := by
        intro n
        have h2n : (0:ℝ) < (2:ℝ)^n := pow_pos (by norm_num) n
        have hc : (⌈(2:ℝ)^n * x⌉₊ : ℝ) < (2:ℝ)^n * x + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg h2n.le hx)
        have hlt : (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ < x + ((2:ℝ)^n)⁻¹ := by
          have hmul := mul_lt_mul_of_pos_right hc (inv_pos.2 h2n)
          rw [add_mul] at hmul
          nth_rewrite 2 [mul_comm ((2:ℝ)^n) x] at hmul
          rw [mul_inv_cancel_right₀ (ne_of_gt h2n), one_mul] at hmul
          exact hmul
        have h2 : (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ - x ≤ ((2:ℝ)^n)⁻¹ := by
          linarith [hlt]
        nth_rewrite 2 [← inv_pow] at h2
        exact h2
      have hlim0 : Tendsto
          (fun n => (⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ - x) atTop (𝓝 0) :=
        squeeze_zero h0 h1
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      have hadd : Tendsto (fun n => x + ((⌈(2:ℝ)^n * x⌉₊ : ℝ) * ((2:ℝ)^n)⁻¹ - x))
          atTop (𝓝 (x + 0)) :=
        tendsto_const_nhds.add hlim0
      simpa using hadd
    have hBge : ∀ n w, b w ≤ B n w := by
      intro n w
      rw [← NNReal.coe_le_coe, hcoe n w]
      exact hceil_ge n (b w : ℝ) (b w).2
    have hBlim : ∀ w, Tendsto (fun n => B n w) atTop (𝓝 (b w)) := by
      intro w
      refine NNReal.tendsto_coe.1 ?_
      simp only [hcoe]
      exact hceil_lim (b w : ℝ) (b w).2
    have hBmeas : ∀ n, Measurable (B n) := by
      intro n
      have h1 : Measurable (fun w => (b w : ℝ)) := hb.coe_nnreal_real
      have h2 : Measurable (fun w => (2:ℝ)^n * (b w : ℝ)) := h1.const_mul _
      have h3 : Measurable (fun w => ⌈(2:ℝ)^n * (b w : ℝ)⌉₊) := by
        refine measurable_of_Iic (fun k => ?_)
        have heq : (fun w => ⌈(2:ℝ)^n * (b w : ℝ)⌉₊) ⁻¹' Set.Iic k
            = {w | (2:ℝ)^n * (b w : ℝ) ≤ (k : ℝ)} := by
          ext w
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_setOf_eq, Nat.ceil_le]
        rw [heq]
        exact h2 measurableSet_Iic
      have h4 : Measurable (fun w => ((⌈(2:ℝ)^n * (b w : ℝ)⌉₊ : ℕ) : NNReal)) :=
        (continuous_of_discreteTopology.measurable).comp h3
      exact h4.mul_const _
    have hBXmeas : ∀ n, Measurable (fun w => X (B n w) w) := by
      intro n
      have hcnt : (Set.range (B n)).Countable := by
        refine Set.Countable.mono ?_
          (Set.countable_range (fun k : ℕ => (k : NNReal) * ((2:NNReal)^n)⁻¹))
        rintro x ⟨w, rfl⟩
        exact ⟨⌈(2:ℝ)^n * (b w : ℝ)⌉₊, by rw [hB n w]⟩
      have hpre : ∀ S : Set ℝ, (fun w => X (B n w) w) ⁻¹' S
          = ⋃ t ∈ Set.range (B n), (B n ⁻¹' {t} ∩ (X t) ⁻¹' S) := by
        intro S
        ext w
        constructor
        · intro hw
          exact Set.mem_biUnion ⟨w, rfl⟩ ⟨Set.mem_singleton _, hw⟩
        · intro hw
          rw [Set.mem_iUnion₂] at hw
          obtain ⟨t, ⟨w', hw'⟩, h1, h2⟩ := hw
          have hBt : B n w = t := by simpa using h1
          show X (B n w) w ∈ S
          rw [hBt]
          exact h2
      have hkey : ∀ S : Set ℝ, MeasurableSet S →
          MeasurableSet ((fun w => X (B n w) w) ⁻¹' S) := by
        intro S hS
        rw [hpre S]
        exact MeasurableSet.biUnion hcnt
          (fun t _ => (hBmeas n (measurableSet_singleton t)).inter (hm t hS))
      exact hkey
    exact measurable_of_tendsto_metrizable hBXmeas
      (tendsto_pi_nhds.2 (fun w =>
        Filter.Tendsto.comp (hr w (b w))
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (hBlim w) (Filter.Eventually.of_forall (fun n => hBge n w)))))
  -- Measurability of the deficit, the increment path, and the joint sets.
  have hImeas : Measurable (fun w => -X (a w) w) := (hXa a hmA).neg
  have hZmeas : Measurable (fun w u => X (a w + u) w - X (a w) w) :=
    measurable_pi_lambda _ (fun u => (hXa _ (hmA.add_const u)).sub (hXa a hmA))
  have hCyl : MeasurableSet {f : NNReal → ℝ | ∀ i ∈ s, f i ∈ Ici (q i)} := by
    have heq : {f : NNReal → ℝ | ∀ i ∈ s, f i ∈ Ici (q i)}
        = ⋂ i ∈ (s : Set NNReal), (fun f => f i) ⁻¹' Ici (q i) := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iInter₂, Set.mem_preimage, Finset.mem_coe]
    rw [heq]
    exact MeasurableSet.biInter (Finset.finite_toSet s).countable
      (fun i _ => measurable_pi_apply i isClosed_Ici.measurableSet)
  have hCO : ∀ δ : ℝ,
      MeasurableSet {f : NNReal → ℝ | ∀ i ∈ s, f i ∈ Ioi (q i - δ)} := by
    intro δ
    have heq : {f : NNReal → ℝ | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}
        = ⋂ i ∈ (s : Set NNReal), (fun f => f i) ⁻¹' Ioi (q i - δ) := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iInter₂, Set.mem_preimage, Finset.mem_coe]
    rw [heq]
    exact MeasurableSet.biInter (Finset.finite_toSet s).countable
      (fun i _ => measurable_pi_apply i isOpen_Ioi.measurableSet)
  have hsetmeas : ∀ (A : Set ℝ) (C : Set (NNReal → ℝ)),
      MeasurableSet A → MeasurableSet C →
      MeasurableSet {w | -X (a w) w ∈ A ∧
        (fun u => X (a w + u) w - X (a w) w) ∈ C} :=
    fun A C hA hC => (hImeas hA).inter (hZmeas hC)
  -- Evaluation and finiteness of the two marginal laws.
  have hlam : ∀ A : Set ℝ, MeasurableSet A →
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
        = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A} :=
    fun A hA => Measure.map_apply_of_aemeasurable hI hA
  have hlamle : ∀ A : Set ℝ,
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A ≤ 1 := by
    intro A
    calc (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
        ≤ (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) Set.univ :=
          measure_mono (Set.subset_univ A)
      _ = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Set.univ} :=
          hlam _ MeasurableSet.univ
      _ = P {w | τ w ≠ ⊤} := by
          have huniv : {w | -X (a w) w ∈ (Set.univ : Set ℝ)} = (Set.univ : Set Ω) := by
            ext w
            simp
          rw [huniv, Measure.restrict_apply_univ]
      _ ≤ 1 := le_trans (measure_mono (Set.subset_univ _))
          (le_of_eq (measure_univ (μ := P)))
  have hfinX : ∀ C : Set (NNReal → ℝ),
      (Measure.map (fun w u => X u w) P) C ≤ 1 := by
    intro C
    have hX : AEMeasurable (fun w u => X u w) P :=
      (measurable_pi_lambda _ hm).aemeasurable
    calc (Measure.map (fun w u => X u w) P) C
        ≤ (Measure.map (fun w u => X u w) P) Set.univ :=
          measure_mono (Set.subset_univ C)
      _ = P Set.univ := by
          rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ]
      _ = 1 := measure_univ (μ := P)
  have hnetopΛ : ∀ A : Set ℝ, (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A ≤ 1 → (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A ≠ ⊤ :=
    fun A h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hnetopΧ : ∀ C : Set (NNReal → ℝ), (Measure.map (fun w u => X u w) P) C ≤ 1 → (Measure.map (fun w u => X u w) P) C ≠ ⊤ :=
    fun C h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hnetopR : ∀ S : Set Ω, (P.restrict {w | τ w ≠ ⊤}) S ≤ 1 →
      (P.restrict {w | τ w ≠ ⊤}) S ≠ ⊤ :=
    fun S h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  -- Pointwise convergence of the approximating deficits and increment paths.
  have htconv : ∀ w, τ w ≠ ⊤ →
      Tendsto (fun k => (τ' k w).untopA) atTop (𝓝 (a w)) := by
    intro w hw
    have h := (WithTop.tendsto_untopA hw).comp (hτ'lim w)
    rwa [htop w hw] at h
  have hevIci : ∀ w, τ w ≠ ⊤ → ∀ᶠ k in atTop, (τ' k w).untopA ∈ Ici (a w) := by
    intro w hw
    filter_upwards [hne w hw] with k hk
    exact (WithTop.le_untopA_iff hk).2 (ha w hw ▸ hτ'ge k w)
  have hconv : ∀ w, τ w ≠ ⊤ →
      Tendsto (fun k => -X (τ' k w).untopA w) atTop (𝓝 (-X (a w) w)) := by
    intro w hw
    have hcomp : Tendsto (fun k => X (τ' k w).untopA w) atTop (𝓝 (X (a w) w)) :=
      Filter.Tendsto.comp (hr w (a w))
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (htconv w hw) (hevIci w hw))
    exact hcomp.neg
  have hconvZ : ∀ w, τ w ≠ ⊤ → ∀ u,
      Tendsto (fun k => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w) atTop
        (𝓝 (X (a w + u) w - X (a w) w)) := by
    intro w hw u
    have hcomp1 : Tendsto (fun k => X (τ' k w).untopA w) atTop (𝓝 (X (a w) w)) :=
      Filter.Tendsto.comp (hr w (a w))
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (htconv w hw) (hevIci w hw))
    have htu : Tendsto (fun k => (τ' k w).untopA + u) atTop (𝓝 (a w + u)) :=
      (htconv w hw).add_const u
    have hevu : ∀ᶠ k in atTop, (τ' k w).untopA + u ∈ Ici (a w + u) := by
      filter_upwards [hevIci w hw] with k hk
      exact Set.mem_Ici.2 (add_le_add (Set.mem_Ici.1 hk) (le_refl u))
    have hcomp2 : Tendsto (fun k => X ((τ' k w).untopA + u) w) atTop
        (𝓝 (X (a w + u) w)) :=
      Filter.Tendsto.comp (hr w (a w + u))
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htu hevu)
    exact hcomp2.sub hcomp1
  -- Set Fatou, liminf form.
  have hFatouInf : ∀ E : ℕ → Set Ω, (∀ k, MeasurableSet (E k)) →
      P (Filter.liminf E atTop) ≤ Filter.liminf (fun k => P (E k)) atTop := by
    intro E hE
    have hGmono : Monotone (fun n => ⋂ k ∈ Set.Ici n, E k) := by
      intro n m hnm
      exact Set.biInter_mono (Set.Ici_subset_Ici.mpr hnm) (fun _ _ => Set.Subset.rfl)
    have heq : Filter.liminf E atTop = ⋃ n, ⋂ k ∈ Set.Ici n, E k := by
      ext w
      rw [Filter.mem_liminf_iff_eventually_mem, Filter.eventually_atTop]
      constructor
      · rintro ⟨N, hN⟩
        exact Set.mem_iUnion.mpr ⟨N,
          Set.mem_iInter₂_of_mem (fun k hk => hN k (Set.mem_Ici.mp hk))⟩
      · intro hw
        obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hw
        refine ⟨N, fun k hk => ?_⟩
        have hN' : ∀ j, N ≤ j → w ∈ E j := by
          simpa only [Set.mem_iInter₂, Set.mem_Ici] using hN
        exact hN' k hk
    have hsub : ∀ n, P (⋂ k ∈ Set.Ici n, E k) ≤ ⨅ k ≥ n, P (E k) := by
      intro n
      refine le_iInf (fun k => le_iInf (fun hk => measure_mono ?_))
      intro w hw
      have hw' : ∀ j, n ≤ j → w ∈ E j := by
        simpa only [Set.mem_iInter₂, Set.mem_Ici] using hw
      exact hw' k hk
    calc P (Filter.liminf E atTop) = ⨆ n, P (⋂ k ∈ Set.Ici n, E k) := by
            rw [heq]; exact hGmono.measure_iUnion
      _ ≤ ⨆ n, ⨅ k ≥ n, P (E k) :=
            iSup_le (fun n => le_trans (hsub n) (le_iSup (fun n => ⨅ k ≥ n, P (E k)) n))
      _ = Filter.liminf (fun k => P (E k)) atTop :=
            Filter.liminf_eq_iSup_iInf_of_nat.symm
  -- Set Fatou, limsup form.
  have hFatouSup : ∀ E : ℕ → Set Ω, (∀ k, MeasurableSet (E k)) →
      Filter.limsup (fun k => P (E k)) atTop ≤ P (Filter.limsup E atTop) := by
    intro E hE
    have hHanti : Antitone (fun n => ⋃ k ∈ Set.Ici n, E k) := by
      intro n m hnm
      exact Set.biUnion_mono (Set.Ici_subset_Ici.mpr hnm) (fun _ _ => Set.Subset.rfl)
    have heq : Filter.limsup E atTop = ⋂ n, ⋃ k ∈ Set.Ici n, E k := by
      ext w
      rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
      constructor
      · intro hw
        rw [Set.mem_iInter]
        intro n
        obtain ⟨k, hk, hwk⟩ := hw n
        exact Set.mem_biUnion (Set.mem_Ici.mpr hk) hwk
      · intro hw n
        have hn := Set.mem_iInter.mp hw n
        rw [Set.mem_iUnion₂] at hn
        obtain ⟨k, hk, hwk⟩ := hn
        exact ⟨k, Set.mem_Ici.mp hk, hwk⟩
    have hsub : ∀ n, ⨆ k ≥ n, P (E k) ≤ P (⋃ k ∈ Set.Ici n, E k) := by
      intro n
      refine iSup_le (fun k => iSup_le (fun hk => measure_mono ?_))
      exact Set.subset_biUnion_of_mem (Set.mem_Ici.mpr hk)
    calc Filter.limsup (fun k => P (E k)) atTop
        = ⨅ n, ⨆ k ≥ n, P (E k) := Filter.limsup_eq_iInf_iSup_of_nat
      _ ≤ ⨅ n, P (⋃ k ∈ Set.Ici n, E k) :=
            le_iInf (fun n => le_trans (iInf_le (fun n => ⨆ k ≥ n, P (E k)) n) (hsub n))
      _ = P (Filter.limsup E atTop) := by
            rw [heq]
            exact (hHanti.measure_iInter
              (fun n => (MeasurableSet.biUnion (Set.Ici n).to_countable
                (fun k _ => hE k)).nullMeasurableSet)
              ⟨0, measure_ne_top P _⟩).symm
  -- Measurability of the level-k joint events.
  have hEmeasJ : ∀ (k : ℕ) (A : Set ℝ) (C : Set (NNReal → ℝ)),
      MeasurableSet A → MeasurableSet C →
      MeasurableSet ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A} ∩
        {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w) ∈ C}) := by
    intro k A C hA hC
    have h1 : MeasurableSet {w | τ' k w ≠ ⊤} :=
      (hτ' k).measurable' (measurableSet_singleton ⊤).compl
    have h2' : Measurable (fun w => X (τ' k w).untopA w) :=
      (measurable_stoppedValue hProg (hτ' k)).mono
        (hτ' k).measurableSpace_le le_rfl
    have h2 : Measurable (fun w => -X (τ' k w).untopA w) := h2'.neg
    have hbk : ∀ u, Measurable (fun w => (τ' k w).untopA + u) :=
      fun u => (WithTop.measurable_untopA.comp
        ((hτ' k).measurable.mono (hτ' k).measurableSpace_le le_rfl)).add_const u
    have h3 : Measurable (fun w => (fun u => X ((τ' k w).untopA + u) w
        - X ((τ' k w).untopA) w)) :=
      measurable_pi_lambda _ (fun u => (hXa _ (hbk u)).sub h2')
    exact (h1.inter (h2 hA)).inter (h3 hC)
  -- Joint Fatou, limsup form, for the closed cylinder.
  have hJsup : ∀ t : ℝ,
      Filter.limsup (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iic t} ∩
        {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
          ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) atTop
      ≤ (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic t ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}} := by
    intro t
    have hsub : Filter.limsup
          (fun k => {w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iic t} ∩
            {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
              ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}) atTop
        ⊆ {w | -X (a w) w ∈ Iic t ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}
          ∩ {w | τ w ≠ ⊤} := by
      intro w hw
      rw [Filter.mem_limsup_iff_frequently_mem] at hw
      have hwD : τ w ≠ ⊤ := by
        by_contra htopw
        have hall : ∀ k, τ' k w = ⊤ := fun k =>
          le_antisymm le_top (htopw ▸ hτ'ge k w)
        obtain ⟨k, hk⟩ := (hw.and_eventually (Filter.Eventually.of_forall hall)).exists
        exact hk.1.1.1 hk.2
      refine ⟨⟨?_, ?_⟩, hwD⟩
      · by_contra hnot
        have hev : ∀ᶠ k in atTop, -X (τ' k w).untopA w ∈ (Iic t)ᶜ :=
          (hconv w hwD).eventually (isClosed_Iic.isOpen_compl.mem_nhds hnot)
        obtain ⟨k, hk⟩ := ((hw.mono (fun k hk => hk.1.2)).and_eventually hev).exists
        exact hk.2 hk.1
      · intro i hi
        by_contra hnot
        have hev : ∀ᶠ k in atTop,
            (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w) i
              ∈ (Ici (q i))ᶜ :=
          (hconvZ w hwD i).eventually (isClosed_Ici.isOpen_compl.mem_nhds hnot)
        obtain ⟨k, hk⟩ := ((hw.mono (fun k hk => hk.2 i hi)).and_eventually hev).exists
        exact hk.2 hk.1
    calc Filter.limsup (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iic t} ∩
          {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
            ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) atTop
        ≤ P (Filter.limsup
            (fun k => {w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iic t} ∩
              {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
                ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}) atTop) :=
          hFatouSup _ (fun k => hEmeasJ k _ _ isClosed_Iic.measurableSet hCyl)
      _ ≤ (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic t ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}} := by
          rw [Measure.restrict_apply (hsetmeas _ _ isClosed_Iic.measurableSet hCyl)]
          exact measure_mono hsub
  -- Finitely many eventualities over the finite coordinate set.
  have hall : ∀ (t : NNReal → ℕ → Prop),
      (∀ i ∈ s, ∀ᶠ k in atTop, t i k) → ∀ᶠ k in atTop, ∀ i ∈ s, t i k := by
    intro t ht
    have hmem : (⋂ i ∈ (s : Set NNReal), {k | t i k}) ∈ (atTop : Filter ℕ) :=
      (Filter.biInter_mem (Finset.finite_toSet s)).2
        (fun i hi => ht i (Finset.mem_coe.1 hi))
    apply Filter.mem_of_superset hmem
    intro k hk i hi
    have hk' : ∀ j ∈ (s : Set NNReal), k ∈ {k | t j k} := by
      simpa only [Set.mem_iInter₂] using hk
    exact hk' i (Finset.mem_coe.2 hi)
  -- Joint Fatou, liminf form, for the open cylinder.
  have hJinf : ∀ (t : ℝ) (δ : ℝ), 0 < δ →
      (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iio t ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}}
      ≤ Filter.liminf (fun k => P ({w | τ' k w ≠ ⊤} ∩
          {w | -X (τ' k w).untopA w ∈ Iio t} ∩
          {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
            ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}})) atTop := by
    intro t δ hδ
    have hsub : {w | τ w ≠ ⊤} ∩ {w | -X (a w) w ∈ Iio t ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}}
        ⊆ Filter.liminf (fun k => {w | τ' k w ≠ ⊤} ∩
            {w | -X (τ' k w).untopA w ∈ Iio t} ∩
            {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
              ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}}) atTop := by
      intro w hw
      rw [Filter.mem_liminf_iff_eventually_mem]
      have hIev : ∀ᶠ k in atTop, -X (τ' k w).untopA w ∈ Iio t :=
        (hconv w hw.1).eventually (isOpen_Iio.mem_nhds hw.2.1)
      have hZev : ∀ᶠ k in atTop, ∀ i ∈ s,
          (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w) i
            ∈ Ioi (q i - δ) :=
        hall _ (fun i hi => (hconvZ w hw.1 i).eventually
          (isOpen_Ioi.mem_nhds (hw.2.2 i hi)))
      filter_upwards [hne w hw.1, hIev, hZev] with k hk1 hk2 hk3
      exact ⟨⟨hk1, hk2⟩, hk3⟩
    calc (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iio t ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}}
        = P ({w | τ w ≠ ⊤} ∩ {w | -X (a w) w ∈ Iio t ∧
            (fun u => X (a w + u) w - X (a w) w)
              ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}}) := by
          rw [Measure.restrict_apply (hsetmeas _ _ isOpen_Iio.measurableSet (hCO δ)),
            Set.inter_comm]
      _ ≤ P (Filter.liminf (fun k => {w | τ' k w ≠ ⊤} ∩
            {w | -X (τ' k w).untopA w ∈ Iio t} ∩
            {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
              ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}}) atTop) :=
          measure_mono hsub
      _ ≤ Filter.liminf (fun k => P ({w | τ' k w ≠ ⊤} ∩
            {w | -X (τ' k w).untopA w ∈ Iio t} ∩
            {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
              ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}})) atTop :=
          hFatouInf _ (fun k => hEmeasJ k _ _ isOpen_Iio.measurableSet (hCO δ))
  -- Monotonicity of `liminf`/`limsup` for `ℝ≥0∞`-valued sequences.
  have hliminf_mono : ∀ f g : ℕ → ℝ≥0∞, (∀ k, f k ≤ g k) →
      Filter.liminf f atTop ≤ Filter.liminf g atTop := by
    intro f g hfg
    have hle : ∀ n, ⨅ k ≥ n, f k ≤ ⨅ k ≥ n, g k := by
      intro n
      refine le_iInf (fun k => le_iInf (fun hk => ?_))
      exact ((iInf_le _ k).trans (iInf_le _ hk)).trans (hfg k)
    rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat]
    exact iSup_le (fun n => (hle n).trans (le_iSup (fun n => ⨅ k ≥ n, g k) n))
  have hlimsup_mono : ∀ f g : ℕ → ℝ≥0∞, (∀ k, f k ≤ g k) →
      Filter.limsup f atTop ≤ Filter.limsup g atTop := by
    intro f g hfg
    have hle : ∀ n, ⨆ k ≥ n, f k ≤ ⨆ k ≥ n, g k := by
      intro n
      refine iSup_le (fun k => iSup_le (fun hk => ?_))
      exact (hfg k).trans ((le_iSup (fun _ : k ≥ n => g k) hk).trans
          (le_iSup (fun k => ⨆ _ : k ≥ n, g k) k))
    rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat]
    exact le_iInf (fun n => (iInf_le (fun n => ⨆ k ≥ n, f k) n).trans (hle n))
  -- One-dimensional convergence at atom-free radii, from the Fatou package.
  have hF := Kyprianou.Ch04.exercise49StoppedDeficitFatouV7
    F X τ hτ a ha P hm hr hmA hProg hDet τ' hτ' hτ'ge hτ'lim
  have hIoiIci : ∀ t : ℝ,
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t} = 0 →
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Ici t)
        = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Ioi t) := by
    intro t ht
    have hunion : Ici t = Ioi t ∪ {t} := by
      ext x
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (or_congr Iff.rfl eq_comm)
    rw [hunion, measure_union
      (Set.disjoint_singleton_right.2 (by simp : t ∉ Ioi t)) (measurableSet_singleton t),
      ht, add_zero]
  have hIioIic : ∀ t : ℝ,
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t} = 0 →
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t)
        = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iio t) := by
    intro t ht
    have hunion : Iic t = {t} ∪ Iio t := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Iio]
      exact le_iff_lt_or_eq.trans or_comm
    rw [hunion, measure_union
      (Set.disjoint_singleton_left.2 (by simp : t ∉ Iio t)) isOpen_Iio.measurableSet,
      ht, zero_add]
  have hconv1D : ∀ t : ℝ,
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t} = 0 →
      Tendsto (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Ici t}))
        atTop (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Ici t)))
      ∧ Tendsto (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Ioi t}))
        atTop (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Ioi t)))
      ∧ Tendsto (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iic t}))
        atTop (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t)))
      ∧ Tendsto (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iio t}))
        atTop (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iio t))) := by
    intro t ht0
    have hsupIci := hF.1 (Ici t) isClosed_Ici
    have hinfIoi := hF.2 (Ioi t) isOpen_Ioi
    have hsupIic := hF.1 (Iic t) isClosed_Iic
    have hinfIio := hF.2 (Iio t) isOpen_Iio
    have heq1 := hIoiIci t ht0
    have heq2 := hIioIic t ht0
    have hmonoIoiIci : ∀ k, P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Ioi t})
        ≤ P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Ici t}) :=
      fun k => measure_mono (Set.inter_subset_inter (Set.Subset.rfl)
        (fun w hw => le_of_lt (show t < -X (τ' k w).untopA w from hw)))
    have hmonoIioIic : ∀ k, P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iio t})
        ≤ P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iic t}) :=
      fun k => measure_mono (Set.inter_subset_inter (Set.Subset.rfl)
        (fun w hw => le_of_lt (show -X (τ' k w).untopA w < t from hw)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply tendsto_of_le_liminf_of_limsup_le _ hsupIci
      rw [heq1]
      exact le_trans hinfIoi (hliminf_mono _ _ hmonoIoiIci)
    · apply tendsto_of_le_liminf_of_limsup_le hinfIoi
      refine le_trans (hlimsup_mono _ _ hmonoIoiIci) ?_
      rwa [heq1] at hsupIci
    · apply tendsto_of_le_liminf_of_limsup_le _ hsupIic
      rw [heq2]
      exact le_trans hinfIio (hliminf_mono _ _ hmonoIioIic)
    · apply tendsto_of_le_liminf_of_limsup_le hinfIio
      refine le_trans (hlimsup_mono _ _ hmonoIioIic) ?_
      rwa [heq2] at hsupIic
  -- The deficit law has countably many atoms: finite sums of singleton masses.
  have hfinset_sum : ∀ F : Finset ℝ,
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (F : Set ℝ)
        = ∑ t ∈ F, (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t} := by
    intro F
    induction F using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measure_union (Set.disjoint_singleton_left.2 (Finset.mem_coe.not.2 ha))
          (Finset.finite_toSet s).measurableSet,
        Finset.sum_insert ha, ← ih]
  have hfinbad : ∀ ε : ℝ≥0∞, 0 < ε →
      {t : ℝ | ε < (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t}}.Finite := by
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · have hempty : {t : ℝ | (⊤ : ℝ≥0∞)
          < (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t}} = ∅ := by
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact not_lt_of_ge le_top
      rw [hempty]
      exact Set.finite_empty
    · by_contra hinf
      rw [Set.not_finite] at hinf
      obtain ⟨N, hN1⟩ : ∃ N : ℕ, 1 < (N : ℝ≥0∞) * ε := by
        obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.2 (ne_of_gt hε))
        refine ⟨N, ?_⟩
        calc (1 : ℝ≥0∞) = ε * ε⁻¹ :=
              (ENNReal.mul_inv_cancel (ne_of_gt hε) hεtop).symm
          _ < (N : ℝ≥0∞) * ε := by
              rw [mul_comm ε ε⁻¹]
              exact ENNReal.mul_lt_mul_left (ne_of_gt hε) hεtop hN
      obtain ⟨F', hFsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
      have hlt : (N : ℝ≥0∞) * ε
          < (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) ↑F' := by
        have hNε : (N : ℝ≥0∞) * ε = ∑ t ∈ F', ε := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
        have hNpos : 0 < N := by
          rcases Nat.eq_zero_or_pos N with h0 | hpos
          · rw [h0] at hN1
            simp at hN1
          · exact hpos
        obtain ⟨i₀, hi₀⟩ : F'.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact hNpos)
        have hi₀lt : ε < (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {i₀} :=
          hFsub (Finset.mem_coe.2 hi₀)
        have hmemΛ : ∀ i ∈ F', ε ≤ (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {i} :=
          fun i hi => le_of_lt (hFsub (Finset.mem_coe.2 hi))
        have hCfin : (∑ t ∈ F'.erase i₀, ε) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt
            (Finset.sum_le_sum (fun i hi => hmemΛ i (Finset.mem_erase.1 hi).2))
            (lt_of_le_of_lt
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i₀ F')
                (fun i _ _ => zero_le))
              (by rw [← hfinset_sum F']
                  exact lt_of_le_of_lt
                    (le_trans (measure_mono (Set.subset_univ _)) (hlamle Set.univ))
                    ENNReal.one_lt_top)))
        calc (N : ℝ≥0∞) * ε = ∑ t ∈ F', ε := hNε
          _ = ε + ∑ t ∈ F'.erase i₀, ε := (Finset.add_sum_erase F' (f := fun _ => ε) hi₀).symm
          _ < (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {i₀} + ∑ t ∈ F'.erase i₀, ε :=
              ENNReal.add_lt_add_right hCfin hi₀lt
          _ ≤ (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {i₀} + ∑ t ∈ F'.erase i₀, (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t} :=
              add_le_add (le_refl _)
                (Finset.sum_le_sum (fun i hi => hmemΛ i (Finset.mem_erase.1 hi).2))
          _ = ∑ t ∈ F', (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t} := Finset.add_sum_erase F' (f := fun t => (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t}) hi₀
          _ = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) ↑F' := (hfinset_sum F').symm
      have hle : (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) ↑F' ≤ 1 :=
        le_trans (measure_mono (Set.subset_univ _)) (hlamle Set.univ)
      exact (lt_irrefl (1 : ℝ≥0∞)) (hN1.trans (hlt.trans_le hle))
  have hbad : {t : ℝ | (Measure.map (fun w => -X (a w) w)
      (P.restrict {w | τ w ≠ ⊤})) {t} ≠ 0}.Countable := by
    have hε : ∀ n : ℕ, (0 : ℝ≥0∞) < 1 / ((n : ℝ≥0∞) + 1) := by
      intro n
      rw [one_div]
      exact ENNReal.inv_pos.2
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
    have heq : {t : ℝ | (Measure.map (fun w => -X (a w) w)
          (P.restrict {w | τ w ≠ ⊤})) {t} ≠ 0}
        = ⋃ n : ℕ, {t : ℝ | (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)
            < (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t}} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.2 ht)
        refine ⟨n, ?_⟩
        rw [one_div, ← inv_inv
          ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t})]
        have hle1 : ((n : ℝ≥0∞)) ≤ (n : ℝ≥0∞) + 1 := by
          rw [add_comm]
          exact le_add_self
        exact ENNReal.inv_lt_inv.2 (lt_of_lt_of_le hn hle1)
      · rintro ⟨n, hn⟩ ht0
        rw [ht0, one_div] at hn
        exact (not_lt_of_ge (zero_le : (0 : ℝ≥0∞) ≤ ((n : ℝ≥0∞) + 1)⁻¹)) hn
    rw [heq]
    exact Set.countable_iUnion (fun n => (hfinbad _ (hε n)).countable)
  have hdense : ∀ t x : ℝ, t < x → ∃ g, t < g ∧ g < x ∧
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {g} = 0 := by
    intro t x htx
    by_contra hcon
    push_neg at hcon
    have hsub : Set.Ioo t x ⊆ {t : ℝ | (Measure.map (fun w => -X (a w) w)
        (P.restrict {w | τ w ≠ ⊤})) {t} ≠ 0} :=
      fun g hg => hcon g hg.1 hg.2
    have hcnt : (Set.Ioo t x).Countable := hbad.mono hsub
    have hle : Cardinal.mk ↥(Set.Ioo t x) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 hcnt
    rw [Cardinal.mk_Ioo_real htx] at hle
    exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hle
  -- Above every radius there is an antitone sequence of atom-free radii.
  have hseq : ∀ t : ℝ, ∃ u : ℕ → ℝ, (∀ n, t < u n) ∧ Antitone u ∧
      (∀ n, (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {u n} = 0)
      ∧ Tendsto u atTop (𝓝 t) := by
    intro t
    have hchoice : ∀ n : ℕ, ∃ g, t < g ∧ g < t + 1 / ((n : ℝ) + 1) ∧
        (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {g} = 0 :=
      fun n => hdense t (t + 1 / ((n : ℝ) + 1)) (by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    choose g hg using hchoice
    have hδle : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      intro n
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hbdd : ∀ n, BddBelow (Set.range (fun m => if m ≤ n then g m else t + 2)) := by
      intro n
      refine ⟨t, ?_⟩
      rintro x ⟨m, rfl⟩
      show t ≤ (if m ≤ n then g m else t + 2)
      split_ifs with hm
      · exact le_of_lt (hg m).1
      · exact le_of_lt (by linarith : t < t + 2)
    have hfin : ∀ n, (Set.range (fun m => if m ≤ n then g m else t + 2)).Finite := by
      intro n
      refine Set.Finite.subset
        (Set.Finite.union (Set.Finite.image g (Set.finite_Iic n))
          (Set.finite_singleton (t + 2))) ?_
      rintro x ⟨m, rfl⟩
      show (if m ≤ n then g m else t + 2) ∈ g '' Set.Iic n ∪ {t + 2}
      split_ifs with hm
      · exact Or.inl ⟨m, hm, rfl⟩
      · exact Or.inr (Set.mem_singleton _)
    have hmem : ∀ n, (⨅ m, (if m ≤ n then g m else t + 2))
        ∈ Set.range (fun m => if m ≤ n then g m else t + 2) :=
      fun n => Set.Nonempty.csInf_mem ⟨_, 0, rfl⟩ (hfin n)
    refine ⟨fun n => ⨅ m, (if m ≤ n then g m else t + 2), ?_, ?_, ?_, ?_⟩
    · intro n
      show t < ⨅ m, (if m ≤ n then g m else t + 2)
      obtain ⟨m, hm⟩ := hmem n
      by_cases hmn : m ≤ n
      · have hval : (⨅ m, (if m ≤ n then g m else t + 2)) = g m := by
          rw [← hm]
          show (if m ≤ n then g m else t + 2) = g m
          rw [if_pos hmn]
        rw [hval]
        exact (hg m).1
      · have hval : (⨅ m, (if m ≤ n then g m else t + 2)) = t + 2 := by
          rw [← hm]
          show (if m ≤ n then g m else t + 2) = t + 2
          rw [if_neg hmn]
        rw [hval]
        linarith
    · intro n₁ n₂ hn
      show (⨅ m, (if m ≤ n₂ then g m else t + 2))
        ≤ (⨅ m, (if m ≤ n₁ then g m else t + 2))
      refine le_ciInf (fun m => ?_)
      refine (ciInf_le (hbdd n₂) m).trans ?_
      show (if m ≤ n₂ then g m else t + 2) ≤ (if m ≤ n₁ then g m else t + 2)
      by_cases hm : m ≤ n₁
      · rw [if_pos hm, if_pos (le_trans hm hn)]
      · by_cases hm2 : m ≤ n₂
        · rw [if_pos hm2, if_neg hm]
          have h1 := (hg m).2.1
          have h2 := hδle m
          linarith
        · rw [if_neg hm, if_neg hm2]
    · intro n
      show (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤}))
        {⨅ m, (if m ≤ n then g m else t + 2)} = 0
      obtain ⟨m, hm⟩ := hmem n
      have hle : (⨅ m, (if m ≤ n then g m else t + 2)) ≤ g n := by
        have h := ciInf_le (hbdd n) n
        rwa [if_pos (le_refl n)] at h
      by_cases hmn : m ≤ n
      · have hval : (⨅ m, (if m ≤ n then g m else t + 2)) = g m := by
          rw [← hm]
          show (if m ≤ n then g m else t + 2) = g m
          rw [if_pos hmn]
        rw [hval]
        exact (hg m).2.2
      · have hval : (⨅ m, (if m ≤ n then g m else t + 2)) = t + 2 := by
          rw [← hm]
          show (if m ≤ n then g m else t + 2) = t + 2
          rw [if_neg hmn]
        rw [hval] at hle
        have h2 := (hg n).2.1
        have h3 := hδle n
        linarith
    · have hlow : ∀ n, t ≤ (⨅ m, (if m ≤ n then g m else t + 2)) :=
        fun n => le_ciInf (fun m => by
          show t ≤ (if m ≤ n then g m else t + 2)
          split_ifs with hm
          · exact le_of_lt (hg m).1
          · exact le_of_lt (by linarith : t < t + 2))
      have hhigh : ∀ n, (⨅ m, (if m ≤ n then g m else t + 2)) ≤ g n := by
        intro n
        have h := ciInf_le (hbdd n) n
        rwa [if_pos (le_refl n)] at h
      have hlim2 : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
        have h2 : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t + 0)) :=
          Filter.Tendsto.add tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h2
      have hg0 : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hg0 hlim2
        hlow (fun n => le_trans (hhigh n) (le_of_lt (hg n).2.1))
  -- The rectangle identity at atom-free radii, by the two Fatou squeezes.
  have hEq_good : ∀ t : ℝ,
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {t} = 0 →
      (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic t ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}
        = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t)
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} := by
    intro t ht0
    obtain ⟨u, hu_gt, hu_anti, hu_good, hu_lim⟩ := hseq t
    have hle_core : ∀ (v : ℝ), t < v →
        (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {v} = 0 →
        ∀ δ : ℝ, 0 < δ →
        (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic t ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}
        ≤ (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iio v)
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)} := by
      intro v hv hv0 δ hδ
      have hsub : {w | -X (a w) w ∈ Iic t ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}
          ⊆ {w | -X (a w) w ∈ Iio v ∧
            (fun u => X (a w + u) w - X (a w) w)
              ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}} := by
        intro w hw
        refine ⟨lt_of_le_of_lt hw.1 hv, fun i hi => ?_⟩
        exact lt_of_lt_of_le (sub_lt_self (q i) hδ) (hw.2 i hi)
      have h1 : (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic t ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}
          ≤ (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iio v ∧
            (fun u => X (a w + u) w - X (a w) w)
              ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}} :=
        measure_mono hsub
      have h2 : (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iio v ∧
            (fun u => X (a w + u) w - X (a w) w)
              ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}}
          ≤ Filter.liminf (fun k => P ({w | τ' k w ≠ ⊤} ∩
              {w | -X (τ' k w).untopA w ∈ Iio v} ∩
              {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
                ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}})) atTop :=
        hJinf v δ hδ
      have h3 : Filter.liminf (fun k => P ({w | τ' k w ≠ ⊤} ∩
              {w | -X (τ' k w).untopA w ∈ Iio v} ∩
              {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
                ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}})) atTop
          = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iio v)
            * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)} := by
        have hL1 : ∀ k, P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iio v} ∩
              {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
                ∈ {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)}})
            = P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iio v})
              * (Measure.map (fun w u => X u w) P)
                {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)} :=
          fun k => Kyprianou.Ch04.exercise49StoppedPathProductLevelKV7
            F X τ hτ a ha P hm hr hmA hProg hDet τ' hτ' hτ'ge hτ'cnt hτ'lim k
            (Iio v) isOpen_Iio.measurableSet _ (hCO δ)
        have hprod : Tendsto (fun k => P ({w | τ' k w ≠ ⊤} ∩
              {w | -X (τ' k w).untopA w ∈ Iio v})
              * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)})
            atTop (𝓝 ((Measure.map (fun w => -X (a w) w)
                (P.restrict {w | τ w ≠ ⊤})) (Iio v)
              * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)})) :=
          ENNReal.Tendsto.mul (hconv1D v hv0).2.2.2
            (Or.inr (hnetopΧ _ (hfinX {f | ∀ i ∈ s, f i ∈ Ioi (q i - δ)})))
            tendsto_const_nhds
            (Or.inr (hnetopΛ _ (hlamle (Iio v))))
        rw [funext hL1]
        exact hprod.liminf_eq
      exact h1.trans (h2.trans_eq h3)
    have hle : (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic t ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}
        ≤ (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t)
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} := by
      have hlamlim : Tendsto (fun n => (Measure.map (fun w => -X (a w) w)
            (P.restrict {w | τ w ≠ ⊤})) (Iio (u n))) atTop
          (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t))) := by
        have hanti : Antitone (fun n => Iio (u n)) :=
          fun n m hnm => Set.Iio_subset_Iio (hu_anti hnm)
        have hcap : (⋂ n, Iio (u n)) = Iic t := by
          ext x
          simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_Iic]
          constructor
          · intro hx
            by_contra hxnot
            push_neg at hxnot
            obtain ⟨n, hn⟩ := (hu_lim.eventually (isOpen_Iio.mem_nhds hxnot)).exists
            exact (not_lt_of_ge (hx n).le) hn
          · intro hx n
            exact lt_of_le_of_lt hx (hu_gt n)
        have h := tendsto_measure_iInter_atTop
          (fun n => measurableSet_Iio.nullMeasurableSet) hanti
          ⟨0, hnetopΛ _ (hlamle _)⟩
        rw [hcap] at h
        exact h
      have hXlim : Tendsto (fun n : ℕ => (Measure.map (fun w u => X u w) P)
            {f | ∀ i ∈ s, f i ∈ Ioi (q i - 1 / ((n : ℝ) + 1))}) atTop
          (𝓝 ((Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)})) := by
        have hanti : Antitone (fun n : ℕ => {f : NNReal → ℝ | ∀ i ∈ s,
            f i ∈ Ioi (q i - 1 / ((n : ℝ) + 1))}) := by
          intro n m hnm f hf i hi
          have hδ : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by
              have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
              linarith)
          exact lt_of_le_of_lt (sub_le_sub_left hδ (q i)) (hf i hi)
        have hcap : (⋂ n : ℕ, {f : NNReal → ℝ | ∀ i ∈ s, f i ∈ Ioi (q i - 1 / ((n : ℝ) + 1))})
            = {f : NNReal → ℝ | ∀ i ∈ s, f i ∈ Ici (q i)} := by
          ext f
          simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_Ici]
          constructor
          · intro hf i hi
            by_contra hlt
            push_neg at hlt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
            have hfi := hf n i hi
            linarith
          · intro hf n i hi
            have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            have hfi := hf i hi
            linarith
        have h := tendsto_measure_iInter_atTop
          (fun n => (hCO _).nullMeasurableSet) hanti
          ⟨0, hnetopΧ _ (hfinX _)⟩
        rw [hcap] at h
        exact h
      have hprod : Tendsto (fun n => (Measure.map (fun w => -X (a w) w)
              (P.restrict {w | τ w ≠ ⊤})) (Iio (u n))
            * (Measure.map (fun w u => X u w) P)
              {f | ∀ i ∈ s, f i ∈ Ioi (q i - 1 / ((n : ℝ) + 1))})
          atTop (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t)
            * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)})) :=
        ENNReal.Tendsto.mul hlamlim
          (Or.inr (hnetopΧ _ (hfinX {f | ∀ i ∈ s, f i ∈ Ici (q i)})))
          hXlim (Or.inr (hnetopΛ _ (hlamle (Iic t))))
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hprod ?_
      exact Filter.Eventually.of_forall (fun n => hle_core (u n) (hu_gt n) (hu_good n) _
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    have hge : (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t)
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)}
        ≤ (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic t ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}} := by
      have hstep : ∀ (v : ℝ), t < v →
          (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) {v} = 0 →
          (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic v)
            * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)}
          ≤ (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic v ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}} := by
        intro v hv hv0
        have hL1 : ∀ k, P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iic v} ∩
              {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
                ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})
            = P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ Iic v})
              * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} :=
          fun k => Kyprianou.Ch04.exercise49StoppedPathProductLevelKV7
            F X τ hτ a ha P hm hr hmA hProg hDet τ' hτ' hτ'ge hτ'cnt hτ'lim k
            (Iic v) isClosed_Iic.measurableSet _ hCyl
        have hprod : Tendsto (fun k => P ({w | τ' k w ≠ ⊤} ∩
              {w | -X (τ' k w).untopA w ∈ Iic v})
              * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)})
            atTop (𝓝 ((Measure.map (fun w => -X (a w) w)
                (P.restrict {w | τ w ≠ ⊤})) (Iic v)
              * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)})) :=
          ENNReal.Tendsto.mul (hconv1D v hv0).2.2.1
            (Or.inr (hnetopΧ _ (hfinX {f | ∀ i ∈ s, f i ∈ Ici (q i)})))
            tendsto_const_nhds
            (Or.inr (hnetopΛ _ (hlamle (Iic v))))
        have hlimsup : Filter.limsup (fun k => P ({w | τ' k w ≠ ⊤} ∩
              {w | -X (τ' k w).untopA w ∈ Iic v} ∩
              {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
                ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) atTop
            ≤ (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic v ∧
              (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}} :=
          hJsup v
        have heq : Filter.limsup (fun k => P ({w | τ' k w ≠ ⊤} ∩
              {w | -X (τ' k w).untopA w ∈ Iic v} ∩
              {w | (fun u => X ((τ' k w).untopA + u) w - X ((τ' k w).untopA) w)
                ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) atTop
            = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic v)
              * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} := by
          rw [funext hL1]
          exact hprod.limsup_eq
        exact heq ▸ hlimsup
      have hcapIic : (⋂ n, Iic (u n)) = Iic t := by
        ext x
        simp only [Set.mem_iInter, Set.mem_Iic]
        constructor
        · intro hx
          by_contra hxnot
          push_neg at hxnot
          obtain ⟨n, hn⟩ := (hu_lim.eventually (isOpen_Iio.mem_nhds hxnot)).exists
          exact (not_lt_of_ge (hx n)) hn
        · intro hx n
          exact le_trans hx (hu_gt n).le
      have hlamlim2 : Tendsto (fun n => (Measure.map (fun w => -X (a w) w)
            (P.restrict {w | τ w ≠ ⊤})) (Iic (u n))) atTop
          (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t))) := by
        have hanti : Antitone (fun n => Iic (u n)) :=
          fun n m hnm => Set.Iic_subset_Iic.2 (hu_anti hnm)
        have h := tendsto_measure_iInter_atTop
          (fun n => isClosed_Iic.measurableSet.nullMeasurableSet) hanti
          ⟨0, hnetopΛ _ (hlamle _)⟩
        rw [hcapIic] at h
        exact h
      have hJlim : Tendsto (fun n => (P.restrict {w | τ w ≠ ⊤})
            {w | -X (a w) w ∈ Iic (u n) ∧
              (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}) atTop
          (𝓝 ((P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic t ∧
              (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) := by
        have hanti : Antitone (fun n => {w | -X (a w) w ∈ Iic (u n) ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}) := by
          intro n m hnm w hw
          exact ⟨Set.Iic_subset_Iic.2 (hu_anti hnm) hw.1, hw.2⟩
        have hcap : (⋂ n, {w | -X (a w) w ∈ Iic (u n) ∧
              (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})
            = {w | -X (a w) w ∈ Iic t ∧
              (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}} := by
          ext w
          simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_Iic]
          constructor
          · intro hw
            refine ⟨?_, (hw 0).2⟩
            by_contra hxnot
            push_neg at hxnot
            obtain ⟨n, hn⟩ := (hu_lim.eventually (isOpen_Iio.mem_nhds hxnot)).exists
            exact (not_lt_of_ge (hw n).1) hn
          · intro hw n
            exact ⟨le_trans hw.1 (hu_gt n).le, hw.2⟩
        have h := tendsto_measure_iInter_atTop
          (fun n => (hsetmeas _ _ isClosed_Iic.measurableSet hCyl).nullMeasurableSet) hanti
          ⟨0, hnetopR _
            (le_trans (measure_mono (Set.subset_univ _))
              (by rw [Measure.restrict_apply_univ]
                  exact le_trans (measure_mono (Set.subset_univ _))
                    (le_of_eq (measure_univ (μ := P)))))
            ⟩
        rw [hcap] at h
        exact h
      have hprod2 : Tendsto (fun n => (Measure.map (fun w => -X (a w) w)
              (P.restrict {w | τ w ≠ ⊤})) (Iic (u n))
            * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)})
          atTop (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t)
            * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)})) :=
        ENNReal.Tendsto.mul hlamlim2
          (Or.inr (hnetopΧ _ (hfinX {f | ∀ i ∈ s, f i ∈ Ici (q i)})))
          tendsto_const_nhds (Or.inr (hnetopΛ _ (hlamle (Iic t))))
      exact le_of_tendsto_of_tendsto hprod2 hJlim
        (Filter.Eventually.of_forall (fun n => hstep (u n) (hu_gt n) (hu_good n)))
    exact le_antisymm hle hge
  -- Extension to all radii by continuity from above along good radii.
  have hEq_all : ∀ t : ℝ,
      (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic t ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}
        = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t)
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} := by
    intro t
    obtain ⟨u, hu_gt, hu_anti, hu_good, hu_lim⟩ := hseq t
    have hcapIic : (⋂ n, Iic (u n)) = Iic t := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Iic]
      constructor
      · intro hx
        by_contra hxnot
        push_neg at hxnot
        obtain ⟨n, hn⟩ := (hu_lim.eventually (isOpen_Iio.mem_nhds hxnot)).exists
        exact (not_lt_of_ge (hx n)) hn
      · intro hx n
        exact le_trans hx (hu_gt n).le
    have hcapS : (⋂ n, {w | -X (a w) w ∈ Iic (u n) ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})
        = {w | -X (a w) w ∈ Iic t ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}} := by
      ext w
      simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_Iic]
      constructor
      · intro hw
        refine ⟨?_, (hw 0).2⟩
        by_contra hxnot
        push_neg at hxnot
        obtain ⟨n, hn⟩ := (hu_lim.eventually (isOpen_Iio.mem_nhds hxnot)).exists
        exact (not_lt_of_ge (hw n).1) hn
      · intro hw n
        exact ⟨le_trans hw.1 (hu_gt n).le, hw.2⟩
    have hLHS : Tendsto (fun n => (P.restrict {w | τ w ≠ ⊤})
          {w | -X (a w) w ∈ Iic (u n) ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}) atTop
        (𝓝 ((P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Iic t ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) := by
      have hanti : Antitone (fun n => {w | -X (a w) w ∈ Iic (u n) ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}) := by
        intro n m hnm w hw
        exact ⟨Set.Iic_subset_Iic.2 (hu_anti hnm) hw.1, hw.2⟩
      have h := tendsto_measure_iInter_atTop
        (fun n => (hsetmeas _ _ isClosed_Iic.measurableSet hCyl).nullMeasurableSet) hanti
        ⟨0, hnetopR _
          (le_trans (measure_mono (Set.subset_univ _))
            (by rw [Measure.restrict_apply_univ]
                exact le_trans (measure_mono (Set.subset_univ _))
                  (le_of_eq (measure_univ (μ := P)))))
          ⟩
      rw [hcapS] at h
      exact h
    have hlamlim3 : Tendsto (fun n => (Measure.map (fun w => -X (a w) w)
          (P.restrict {w | τ w ≠ ⊤})) (Iic (u n))) atTop
        (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t))) := by
      have hanti : Antitone (fun n => Iic (u n)) :=
        fun n m hnm => Set.Iic_subset_Iic.2 (hu_anti hnm)
      have h := tendsto_measure_iInter_atTop
        (fun n => isClosed_Iic.measurableSet.nullMeasurableSet) hanti
        ⟨0, hnetopΛ _ (hlamle _)⟩
      rw [hcapIic] at h
      exact h
    have hRHS : Tendsto (fun n => (Measure.map (fun w => -X (a w) w)
            (P.restrict {w | τ w ≠ ⊤})) (Iic (u n))
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)})
        atTop (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic t)
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)})) :=
      ENNReal.Tendsto.mul hlamlim3
        (Or.inr (hnetopΧ _ (hfinX {f | ∀ i ∈ s, f i ∈ Ici (q i)})))
        tendsto_const_nhds (Or.inr (hnetopΛ _ (hlamle (Iic t))))
    have hseq_eq : (fun n => (P.restrict {w | τ w ≠ ⊤})
          {w | -X (a w) w ∈ Iic (u n) ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})
        = (fun n => (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic (u n))
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)}) :=
      funext (fun n => hEq_good (u n) (hu_good n))
    rw [hseq_eq] at hLHS
    exact tendsto_nhds_unique hLHS hRHS
  have hfinal := hEq_all r
  rw [← hlam (Iic r) isClosed_Iic.measurableSet]
  exact hfinal
