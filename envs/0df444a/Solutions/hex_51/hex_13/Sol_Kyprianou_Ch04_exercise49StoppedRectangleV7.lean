-- Prove2me | solution 1 for Kyprianou.Ch04.exercise49StoppedRectangleV7
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T04:27:49.790323+00:00
-- url     : https://prove2.me/submissions/6ca3e061-d42e-4487-a3df-33127105e25f

import Mathlib
import Theorems.hex_28.hex_14.Thm_Kyprianou_Ch04_exercise49StoppingTimeDyadicApproxV7
import Theorems.hex_84.hex_4d.Thm_Kyprianou_Ch04_exercise49StoppedRectangleIicV7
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
    (A : Set ℝ) (hA : MeasurableSet A) (C : Set (NNReal → ℝ)) (hC : MeasurableSet C) :
    (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A ∧ (fun u => X (a w + u) w - X (a w) w) ∈ C}
      = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A} * (Measure.map (fun w u => X u w) P) C := by
  -- The dyadic approximating stopping times, from the proved approximation lemma.
  obtain ⟨τ', hτ', hτ'ge, hτ'cnt, hτ'lim⟩ :=
    Kyprianou.Ch04.exercise49StoppingTimeDyadicApproxV7 F τ hτ
  -- The rectangle identity on the generating π-system (proved child).
  have hL3 := Kyprianou.Ch04.exercise49StoppedRectangleIicV7
    F X τ hτ a ha P hm hr hmA hProg hDet τ' hτ' hτ'ge hτ'cnt hτ'lim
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
  -- Measurability of the deficit, the increment path, and the cylinders.
  have hImeas : Measurable (fun w => -X (a w) w) := (hXa a hmA).neg
  have hZmeas : Measurable (fun w u => X (a w + u) w - X (a w) w) :=
    measurable_pi_lambda _ (fun u => (hXa _ (hmA.add_const u)).sub (hXa a hmA))
  have hCylmeas : ∀ (s : Finset NNReal) (q : NNReal → ℝ),
      MeasurableSet {f : NNReal → ℝ | ∀ i ∈ s, f i ∈ Ici (q i)} := by
    intro s q
    have heq : {f : NNReal → ℝ | ∀ i ∈ s, f i ∈ Ici (q i)}
        = ⋂ i ∈ (s : Set NNReal), (fun f => f i) ⁻¹' Ici (q i) := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iInter₂, Set.mem_preimage, Finset.mem_coe]
    rw [heq]
    exact MeasurableSet.biInter (Finset.finite_toSet s).countable
      (fun i _ => measurable_pi_apply i isClosed_Ici.measurableSet)
  -- Evaluation and finiteness of the two marginal laws.
  have hlam : ∀ A : Set ℝ, MeasurableSet A →
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
        = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A} :=
    fun A hA => Measure.map_apply hImeas hA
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
  have hnetopΛ : ∀ A : Set ℝ,
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A ≤ 1 →
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A ≠ ⊤ :=
    fun A h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hnetopΧ : ∀ C : Set (NNReal → ℝ),
      (Measure.map (fun w u => X u w) P) C ≤ 1 →
      (Measure.map (fun w u => X u w) P) C ≠ ⊤ :=
    fun C h => ne_top_of_le_ne_top ENNReal.one_ne_top h
  -- The set `{τ ≠ ⊤}` is measurable.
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
  -- The increment-path marginal on cylinders, by continuity from below in `Iic n`.
  have hZmarg : ∀ (s : Finset NNReal) (q : NNReal → ℝ),
      (P.restrict {w | τ w ≠ ⊤}) {w | (fun u => X (a w + u) w - X (a w) w)
          ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}
      = (P.restrict {w | τ w ≠ ⊤}) {w | τ w ≠ ⊤}
        * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} := by
    intro s q
    have hTmono : Monotone (fun n : ℕ => {w | -X (a w) w ∈ Iic (n : ℝ) ∧ ∀ i ∈ s, (fun u => X (a w + u) w - X (a w) w) i ∈ Ici (q i)}) := by
      intro n m hnm w hw
      exact ⟨Set.Iic_subset_Iic.2 (by exact_mod_cast hnm) hw.1, hw.2⟩
    have hTunion : (⋃ n : ℕ, {w | -X (a w) w ∈ Iic (n : ℝ) ∧ ∀ i ∈ s, (fun u => X (a w + u) w - X (a w) w) i ∈ Ici (q i)})
        = {w | (fun u => X (a w + u) w - X (a w) w)
            ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}} := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_Iic]
      constructor
      · rintro ⟨n, hn⟩
        exact hn.2
      · intro hw
        exact ⟨⌈(-X (a w) w)⌉₊, Nat.le_ceil _, hw⟩
    have hΛlim : Tendsto (fun n : ℕ => (Measure.map (fun w => -X (a w) w)
          (P.restrict {w | τ w ≠ ⊤})) (Iic (n : ℝ))) atTop
        (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) Set.univ)) := by
      have hmono : Monotone (fun n : ℕ => Iic (n : ℝ)) :=
        fun n m hnm => Set.Iic_subset_Iic.2 (by exact_mod_cast hnm)
      have hunion : (⋃ n : ℕ, Iic (n : ℝ)) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
        exact ⟨⌈x⌉₊, Nat.le_ceil x⟩
      have h : Tendsto ((Measure.map (fun w => -X (a w) w)
              (P.restrict {w | τ w ≠ ⊤})) ∘ (fun n : ℕ => Iic (n : ℝ))) atTop
          (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤}))
            (⋃ n : ℕ, Iic (n : ℝ)))) :=
        tendsto_measure_iUnion_atTop hmono
      rwa [hunion] at h
    have hJlim : Tendsto (fun n : ℕ => (P.restrict {w | τ w ≠ ⊤})
          {w | -X (a w) w ∈ Iic (n : ℝ) ∧ ∀ i ∈ s, (fun u => X (a w + u) w - X (a w) w) i ∈ Ici (q i)}) atTop
        (𝓝 ((P.restrict {w | τ w ≠ ⊤}) {w | (fun u => X (a w + u) w - X (a w) w)
            ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) := by
      have h : Tendsto ((P.restrict {w | τ w ≠ ⊤}) ∘ (fun n : ℕ =>
            {w | -X (a w) w ∈ Iic (n : ℝ) ∧ ∀ i ∈ s,
              (fun u => X (a w + u) w - X (a w) w) i ∈ Ici (q i)})) atTop
          (𝓝 ((P.restrict {w | τ w ≠ ⊤}) (⋃ n : ℕ,
            {w | -X (a w) w ∈ Iic (n : ℝ) ∧ ∀ i ∈ s,
              (fun u => X (a w + u) w - X (a w) w) i ∈ Ici (q i)}))) :=
        tendsto_measure_iUnion_atTop hTmono
      rwa [hTunion] at h
    have hprod : Tendsto (fun n : ℕ => (Measure.map (fun w => -X (a w) w)
            (P.restrict {w | τ w ≠ ⊤})) (Iic (n : ℝ))
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)}) atTop
        (𝓝 ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) Set.univ
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)})) :=
      ENNReal.Tendsto.mul hΛlim
        (Or.inr (hnetopΧ _ (hfinX {f | ∀ i ∈ s, f i ∈ Ici (q i)})))
        tendsto_const_nhds
        (Or.inr (hnetopΛ _ (hlamle Set.univ)))
    have hL3' : ∀ n : ℕ, (P.restrict {w | τ w ≠ ⊤})
          {w | -X (a w) w ∈ Iic (n : ℝ) ∧ ∀ i ∈ s,
            (fun u => X (a w + u) w - X (a w) w) i ∈ Ici (q i)}
        = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) (Iic (n : ℝ))
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} := by
      intro n
      rw [hlam (Set.Iic (n : ℝ)) isClosed_Iic.measurableSet]
      exact hL3 (n : ℝ) s q
    have hseqeq : (fun n : ℕ => (P.restrict {w | τ w ≠ ⊤})
          {w | -X (a w) w ∈ Iic (n : ℝ) ∧ ∀ i ∈ s, (fun u => X (a w + u) w - X (a w) w) i ∈ Ici (q i)})
        = (fun n : ℕ => (Measure.map (fun w => -X (a w) w)
            (P.restrict {w | τ w ≠ ⊤})) (Iic (n : ℝ))
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)}) :=
      funext hL3'
    have hΛuniv : (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) Set.univ
        = (P.restrict {w | τ w ≠ ⊤}) {w | τ w ≠ ⊤} := by
      rw [Measure.map_apply hImeas MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply_univ, Measure.restrict_apply hD, Set.inter_self]
    rw [hseqeq] at hJlim
    have hlim := tendsto_nhds_unique hJlim hprod
    rwa [hΛuniv] at hlim
  -- Stage A: the identity for all measurable `A` at a fixed cylinder, by
  -- π-system extension in `A` over `range Iic`.
  have hStageA : ∀ (s : Finset NNReal) (q : NNReal → ℝ),
      ∀ A : Set ℝ, MeasurableSet A →
      (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}
      = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
        * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} := by
    intro s q
    have hgenA : (inferInstance : MeasurableSpace ℝ)
        = MeasurableSpace.generateFrom (Set.range Set.Iic) :=
      borel_eq_generateFrom_Iic (α := ℝ)
    have hν₁eval : ∀ A : Set ℝ, MeasurableSet A →
        (Measure.map (fun w => -X (a w) w) ((P.restrict {w | τ w ≠ ⊤}).restrict
          {w | (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) A
        = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}} := by
      intro A hA
      show (Measure.map (fun w => -X (a w) w) ((P.restrict {w | τ w ≠ ⊤}).restrict
          {w | (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) A
        = (P.restrict {w | τ w ≠ ⊤}) ((fun w => -X (a w) w) ⁻¹' A ∩
            {w | (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})
      rw [Measure.map_apply hImeas hA, Measure.restrict_apply (hImeas hA)]
    have hν₂eval : ∀ A : Set ℝ,
        (((Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)}) •
          (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤}))) A
        = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
          * (Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)} := by
      intro A
      rw [Measure.smul_apply, smul_eq_mul, mul_comm]
    have hν₁univ : (Measure.map (fun w => -X (a w) w) ((P.restrict {w | τ w ≠ ⊤}).restrict
          {w | (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) Set.univ
        = (P.restrict {w | τ w ≠ ⊤}) {w | (fun u => X (a w + u) w - X (a w) w)
            ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}} := by
      rw [hν₁eval Set.univ MeasurableSet.univ]
      congr 1
      ext w
      simp
    have hPD : (P.restrict {w | τ w ≠ ⊤}) {w | τ w ≠ ⊤}
        = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ Set.univ} := by
      rw [show {w | -X (a w) w ∈ (Set.univ : Set ℝ)} = (Set.univ : Set Ω) from by
            ext w; simp,
        Measure.restrict_apply_univ, Measure.restrict_apply hD, Set.inter_self]
    haveI : IsFiniteMeasure (Measure.map (fun w => -X (a w) w)
        ((P.restrict {w | τ w ≠ ⊤}).restrict
          {w | (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}})) :=
      ⟨by rw [hν₁univ]
          exact lt_of_le_of_lt (le_trans (measure_mono (Set.subset_univ _))
            (le_trans (le_of_eq (Measure.restrict_apply_univ {w | τ w ≠ ⊤}))
              (le_trans (measure_mono (Set.subset_univ _))
                (le_of_eq (measure_univ (μ := P)))))) ENNReal.one_lt_top⟩
    have hext : (Measure.map (fun w => -X (a w) w) ((P.restrict {w | τ w ≠ ⊤}).restrict
          {w | (fun u => X (a w + u) w - X (a w) w) ∈ {f | ∀ i ∈ s, f i ∈ Ici (q i)}}))
        = ((Measure.map (fun w u => X u w) P) {f | ∀ i ∈ s, f i ∈ Ici (q i)}) •
          (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) := by
      refine MeasureTheory.ext_of_generate_finite (Set.range Set.Iic)
        hgenA isPiSystem_Iic ?_ ?_
      · rintro A ⟨r, rfl⟩
        rw [hν₁eval (Set.Iic r) isClosed_Iic.measurableSet, hν₂eval (Set.Iic r),
          hlam (Set.Iic r) isClosed_Iic.measurableSet]
        exact hL3 r s q
      · rw [hν₁univ, hν₂eval Set.univ, hZmarg s q, hlam Set.univ MeasurableSet.univ, hPD]
    intro A hA
    rw [← hν₁eval A hA, ← hν₂eval A, hext]
  -- The cylinders form a π-system: intersect two cylinders and glue the bounds.
  have hCylInter : ∀ (s₁ s₂ : Finset NNReal) (q₁ q₂ : NNReal → ℝ),
      {f : NNReal → ℝ | ∀ i ∈ s₁, f i ∈ Ici (q₁ i)}
        ∩ {f : NNReal → ℝ | ∀ i ∈ s₂, f i ∈ Ici (q₂ i)}
      = {f : NNReal → ℝ | ∀ i ∈ s₁ ∪ s₂, f i ∈
          Ici ((fun i => if i ∈ s₁ then (if i ∈ s₂ then max (q₁ i) (q₂ i) else q₁ i)
            else q₂ i) i)} := by
    intro s₁ s₂ q₁ q₂
    ext f
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ i (hi | hi)
      · show f i ∈ Ici (if i ∈ s₁ then (if i ∈ s₂ then max (q₁ i) (q₂ i) else q₁ i)
          else q₂ i)
        by_cases hi2 : i ∈ s₂
        · rw [if_pos hi, if_pos hi2]
          exact Set.mem_Ici.2 (max_le (Set.mem_Ici.1 (h1 i hi)) (Set.mem_Ici.1 (h2 i hi2)))
        · rw [if_pos hi, if_neg hi2]
          exact h1 i hi
      · show f i ∈ Ici (if i ∈ s₁ then (if i ∈ s₂ then max (q₁ i) (q₂ i) else q₁ i)
          else q₂ i)
        by_cases hi1 : i ∈ s₁
        · rw [if_pos hi1, if_pos hi]
          exact Set.mem_Ici.2 (max_le (Set.mem_Ici.1 (h1 i hi1)) (Set.mem_Ici.1 (h2 i hi)))
        · rw [if_neg hi1]
          exact h2 i hi
    · intro h
      constructor
      · intro i hi
        have hfi := h i (Or.inl hi)
        by_cases hi2 : i ∈ s₂
        · have hmax : f i ∈ Ici (max (q₁ i) (q₂ i)) := by
            have hfi' := hfi
            rwa [show (if i ∈ s₁ then (if i ∈ s₂ then max (q₁ i) (q₂ i) else q₁ i)
                  else q₂ i) = max (q₁ i) (q₂ i) from by
                rw [if_pos hi, if_pos hi2]] at hfi'
          exact Set.mem_Ici.2 (le_trans (le_max_left _ _) (Set.mem_Ici.1 hmax))
        · rwa [show (if i ∈ s₁ then (if i ∈ s₂ then max (q₁ i) (q₂ i) else q₁ i)
              else q₂ i) = q₁ i from by rw [if_pos hi, if_neg hi2]] at hfi
      · intro i hi
        have hfi := h i (Or.inr hi)
        by_cases hi1 : i ∈ s₁
        · have hmax : f i ∈ Ici (max (q₁ i) (q₂ i)) := by
            have hfi' := hfi
            rwa [show (if i ∈ s₁ then (if i ∈ s₂ then max (q₁ i) (q₂ i) else q₁ i)
                  else q₂ i) = max (q₁ i) (q₂ i) from by
                rw [if_pos hi1, if_pos hi]] at hfi'
          exact Set.mem_Ici.2 (le_trans (le_max_right _ _) (Set.mem_Ici.1 hmax))
        · rwa [show (if i ∈ s₁ then (if i ∈ s₂ then max (q₁ i) (q₂ i) else q₁ i)
              else q₂ i) = q₂ i from by rw [if_neg hi1]] at hfi
  have hpi₂ : IsPiSystem (Set.range (fun p : Finset NNReal × (NNReal → ℝ) =>
      {f : NNReal → ℝ | ∀ i ∈ p.1, f i ∈ Ici (p.2 i)})) := by
    rintro _ ⟨⟨s₁, q₁⟩, rfl⟩ _ ⟨⟨s₂, q₂⟩, rfl⟩ -
    exact ⟨(s₁ ∪ s₂, fun i => if i ∈ s₁ then
      (if i ∈ s₂ then max (q₁ i) (q₂ i) else q₁ i) else q₂ i),
      (hCylInter s₁ s₂ q₁ q₂).symm⟩
  -- The cylinders generate the product σ-algebra on the path space.
  have hgen₂ : MeasurableSpace.pi
      = MeasurableSpace.generateFrom (Set.range (fun p : Finset NNReal × (NNReal → ℝ) =>
          {f : NNReal → ℝ | ∀ i ∈ p.1, f i ∈ Ici (p.2 i)})) := by
    have hmeas_eval : ∀ i : NNReal, Measurable[MeasurableSpace.generateFrom
        (Set.range (fun p : Finset NNReal × (NNReal → ℝ) =>
          {f : NNReal → ℝ | ∀ i ∈ p.1, f i ∈ Ici (p.2 i)}))]
        (fun f : NNReal → ℝ => f i) := by
      intro i
      have hcomap : MeasurableSpace.comap (fun f : NNReal → ℝ => f i) (borel ℝ)
          = MeasurableSpace.generateFrom
            (Set.preimage (fun f : NNReal → ℝ => f i) '' Set.range Set.Ici) := by
        rw [borel_eq_generateFrom_Ici, MeasurableSpace.comap_generateFrom]
      rw [measurable_iff_comap_le]
      show MeasurableSpace.comap (fun f : NNReal → ℝ => f i) (borel ℝ) ≤ _
      rw [hcomap]
      refine MeasurableSpace.generateFrom_le (fun B hB => ?_)
      obtain ⟨t, ⟨q, rfl⟩, rfl⟩ := hB
      exact MeasurableSpace.measurableSet_generateFrom ⟨({i}, fun _ => q), by ext f; simp⟩
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le (fun B hB => ?_)
      obtain ⟨i, A, hA, rfl⟩ := hB
      exact hmeas_eval i hA
    · refine MeasurableSpace.generateFrom_le (fun B hB => ?_)
      obtain ⟨⟨s, q⟩, rfl⟩ := hB
      dsimp only
      have hseteq : {f : NNReal → ℝ | ∀ i ∈ s, f i ∈ Ici (q i)}
          = ⋂ i ∈ (s : Set NNReal), (fun f => f i) ⁻¹' Ici (q i) := by
        ext f
        simp only [Set.mem_setOf_eq, Set.mem_iInter₂, Set.mem_preimage, Finset.mem_coe]
      rw [hseteq]
      exact MeasurableSet.biInter (Finset.finite_toSet s).countable
        (fun i _ => MeasurableSpace.measurableSet_generateFrom ⟨i, Ici (q i), isClosed_Ici.measurableSet, rfl⟩)
  -- Stage B: the identity for all measurable `C`, by π-system extension in `C`
  -- over the cylinders.
  have hStageB : ∀ A : Set ℝ, MeasurableSet A →
      ∀ C : Set (NNReal → ℝ), MeasurableSet C →
      (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A ∧
          (fun u => X (a w + u) w - X (a w) w) ∈ C}
      = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
        * (Measure.map (fun w u => X u w) P) C := by
    intro A hA
    have hκ₁eval : ∀ C : Set (NNReal → ℝ), MeasurableSet C →
        (Measure.map (fun w u => X (a w + u) w - X (a w) w)
          ((P.restrict {w | τ w ≠ ⊤}).restrict {w | -X (a w) w ∈ A})) C
        = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A ∧
            (fun u => X (a w + u) w - X (a w) w) ∈ C} := by
      intro C hC
      have hseteq : {w | -X (a w) w ∈ A ∧ (fun u => X (a w + u) w - X (a w) w) ∈ C}
          = (fun w u => X (a w + u) w - X (a w) w) ⁻¹' C ∩ {w | -X (a w) w ∈ A} := by
        ext w
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
        exact And.comm
      rw [hseteq, Measure.map_apply hZmeas hC, Measure.restrict_apply (hZmeas hC)]
    have hκ₂eval : ∀ C : Set (NNReal → ℝ),
        (((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A) •
          (Measure.map (fun w u => X u w) P)) C
        = (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
          * (Measure.map (fun w u => X u w) P) C := by
      intro C
      rw [Measure.smul_apply, smul_eq_mul]
    have hκ₁univ : (Measure.map (fun w u => X (a w + u) w - X (a w) w)
          ((P.restrict {w | τ w ≠ ⊤}).restrict {w | -X (a w) w ∈ A})) Set.univ
        = (P.restrict {w | τ w ≠ ⊤}) {w | -X (a w) w ∈ A} := by
      rw [hκ₁eval Set.univ MeasurableSet.univ]
      congr 1
      ext w
      simp
    have hΧuniv : (Measure.map (fun w u => X u w) P) Set.univ = 1 := by
      rw [Measure.map_apply_of_aemeasurable (measurable_pi_lambda _ hm).aemeasurable
        MeasurableSet.univ, Set.preimage_univ, measure_univ]
    haveI : IsFiniteMeasure (Measure.map (fun w u => X (a w + u) w - X (a w) w)
        ((P.restrict {w | τ w ≠ ⊤}).restrict {w | -X (a w) w ∈ A})) :=
      ⟨by rw [hκ₁univ]
          exact lt_of_le_of_lt (le_trans (measure_mono (Set.subset_univ _))
            (le_trans (le_of_eq (Measure.restrict_apply_univ {w | τ w ≠ ⊤}))
              (le_trans (measure_mono (Set.subset_univ _))
                (le_of_eq (measure_univ (μ := P)))))) ENNReal.one_lt_top⟩
    have hext : (Measure.map (fun w u => X (a w + u) w - X (a w) w)
          ((P.restrict {w | τ w ≠ ⊤}).restrict {w | -X (a w) w ∈ A}))
        = ((Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A) •
          (Measure.map (fun w u => X u w) P) := by
      refine MeasureTheory.ext_of_generate_finite _ hgen₂ hpi₂ ?_ ?_
      · rintro B ⟨⟨s, q⟩, rfl⟩
        rw [hκ₁eval _ (hCylmeas s q), hκ₂eval]
        exact hStageA s q A hA
      · rw [hκ₁univ, hκ₂eval Set.univ, hΧuniv, mul_one, ← hlam A hA]
    intro C hC
    rw [← hκ₁eval C hC, ← hκ₂eval C, hext]
  have hfin := hStageB A hA C hC
  rwa [hlam A hA] at hfin
