-- Prove2me | solution 1 for PeskirShiryaev.LocalTime.LT.isProgressive_comp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:53:37.279617+00:00
-- url     : https://prove2.me/submissions/faf15bbc-33df-49b9-aeb7-e51016a1dbad

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PeskirShiryaev.LocalTime.LT

variable {Ω : Type*} [MeasurableSpace Ω]

namespace A2Aux

lemma measurable_integral_finite {α : Type*} [MeasurableSpace α] (μ : α → Measure ℝ)
    [hfin : ∀ a, IsFiniteMeasure (μ a)] (hμ : Measurable μ) {f : α → ℝ → ℝ}
    (hf : StronglyMeasurable (Function.uncurry f)) :
    Measurable fun a => ∫ y, f a y ∂μ a := by
  set m : α → ℝ≥0∞ := fun a => μ a Set.univ + 1 with hm_def
  have hm : Measurable m := (Measure.measurable_coe MeasurableSet.univ).comp hμ |>.add_const 1
  have hm0 : ∀ a, m a ≠ 0 := fun a => by simp [m]
  have hmtop : ∀ a, m a ≠ ⊤ := fun a => by simp [m, measure_ne_top]
  let ν : α → Measure ℝ := fun a => (m a)⁻¹ • μ a
  have hν : Measurable ν := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    exact hm.inv.mul ((Measure.measurable_coe hs).comp hμ)
  let κ : Kernel α ℝ := ⟨ν, hν⟩
  have hκ : IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun a => ?_⟩⟩
    change (m a)⁻¹ • μ a Set.univ ≤ 1
    rw [smul_eq_mul]
    calc (m a)⁻¹ * μ a Set.univ ≤ (m a)⁻¹ * m a := by
          gcongr; simp [m]
      _ = 1 := ENNReal.inv_mul_cancel (hm0 a) (hmtop a)
  have hint : StronglyMeasurable fun a => ∫ y, f a y ∂κ a :=
    hf.integral_kernel_prod_right
  have heq : ∀ a, ∫ y, f a y ∂μ a = (m a).toReal * ∫ y, f a y ∂κ a := by
    intro a
    have : μ a = m a • κ a := by
      change μ a = m a • ((m a)⁻¹ • μ a)
      rw [smul_smul, ENNReal.mul_inv_cancel (hm0 a) (hmtop a), one_smul]
    conv_lhs => rw [this]
    rw [integral_smul_measure, smul_eq_mul]
  simp_rw [heq]
  exact (hm.ennreal_toReal).mul hint.measurable

end A2Aux

open A2Aux in

theorem adapted_clockIntegral_pf {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {K : IncreasingClock Ω}
    {H : ℝ≥0 → Ω → ℝ} (hK : Adapted ℱ K.value) (hH : IsProgressive ℱ H) :
    Adapted ℱ (clockIntegral K H) := by
  intro t

  have hpath : ∀ r : ℝ, Measurable[ℱ t] fun ω => K.path ω (min r t) := by
    intro r
    by_cases hr : min r (t : ℝ) ≤ 0
    · have : (fun ω => K.path ω (min r t)) = fun _ => 0 := by
        funext ω; exact K.zero_nonpos ω _ hr
      rw [this]; exact measurable_const
    · push Not at hr
      have hle : (min r (t : ℝ)).toNNReal ≤ t := by
        rw [Real.toNNReal_le_iff_le_coe]; exact min_le_right _ _
      have : (fun ω => K.path ω (min r t)) = fun ω => K.value (min r t).toNNReal ω := by
        funext ω
        simp [IncreasingClock.value, Real.coe_toNNReal _ hr.le]
      rw [this]
      exact (hK _).mono (ℱ.mono hle) le_rfl
  let μ : Ω → Measure ℝ := fun ω => (K.path ω).measure.restrict (Set.Ioc 0 (t : ℝ))
  have : ∀ ω, IsFiniteMeasure (μ ω) := fun ω => by
    refine isFiniteMeasure_restrict.2 ?_
    rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top
  have hμ : Measurable[ℱ t] μ := by
    refine @Measurable.measure_of_isPiSystem Ω ℝ (ℱ t) _ μ _
      {S | ∃ l u, l < u ∧ Set.Ioc l u = S}
      (by rw [BorelSpace.measurable_eq (α := ℝ)]; exact borel_eq_generateFrom_Ioc ℝ)
      (isPiSystem_Ioc id id) ?_ ?_
    · rintro s ⟨l, u, -, rfl⟩
      have hval : ∀ ω, μ ω (Set.Ioc l u) = ENNReal.ofReal
          (K.path ω (min u t) - K.path ω (min (max l 0) t)) := by
        intro ω
        simp only [μ]
        rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc,
          StieltjesFunction.measure_Ioc]
        by_cases hl : max l 0 ≤ (t : ℝ)
        · rw [min_eq_left hl]
        · push Not at hl
          have h1 : K.path ω (min u t) ≤ K.path ω (max l 0) :=
            (K.path ω).mono ((min_le_right _ _).trans hl.le)
          have h2 : K.path ω (min u t) ≤ K.path ω (min (max l 0) t) :=
            (K.path ω).mono (by rw [min_eq_right hl.le]; exact min_le_right _ _)
          rw [ENNReal.ofReal_of_nonpos (by linarith),
            ENNReal.ofReal_of_nonpos (by linarith)]
      simp_rw [hval]
      exact ENNReal.measurable_ofReal.comp ((hpath u).sub (hpath _))
    · have hval : ∀ ω, μ ω Set.univ = ENNReal.ofReal (K.path ω (min (t : ℝ) t) -
          K.path ω (min 0 t)) := by
        intro ω
        simp only [μ, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc, min_self,
          min_eq_left (NNReal.coe_nonneg t)]
      simp_rw [hval]
      exact ENNReal.measurable_ofReal.comp ((hpath _).sub (hpath _))

  let f : Ω → ℝ → ℝ := fun ω s => H (min s.toNNReal t) ω
  have hf : @StronglyMeasurable (Ω × ℝ) ℝ _ ((ℱ t).prod inferInstance) (Function.uncurry f) := by
    have hmeas : @Measurable (Ω × ℝ) (Set.Iic t × Ω) ((ℱ t).prod inferInstance)
        (Subtype.instMeasurableSpace.prod (ℱ t))
        (fun p => (⟨min p.2.toNNReal t, Set.mem_Iic.2 (min_le_right _ _)⟩, p.1)) := by
      refine Measurable.prodMk (m := (ℱ t).prod inferInstance) ?_ ?_
      · refine Measurable.subtype_mk (m := (ℱ t).prod inferInstance) ?_
        exact (measurable_real_toNNReal.min measurable_const).comp
          (@measurable_snd _ _ (ℱ t) _)
      · exact @measurable_fst _ _ (ℱ t) _
    exact ((hH t).comp hmeas).stronglyMeasurable
  have hmeasF := @measurable_integral_finite Ω (ℱ t) μ _ hμ f hf
  have heq : clockIntegral K H t = fun ω => ∫ y, f ω y ∂μ ω := by
    funext ω
    simp only [clockIntegral, μ, f]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    show H s.toNNReal ω = H (min s.toNNReal t) ω
    rw [min_eq_left]
    rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
  rw [heq]
  exact hmeasF

theorem isProgressive_comp_pf {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ℝ≥0 → Ω → ℝ}
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (hXa : Adapted ℱ X) {g : ℝ≥0 → ℝ → ℝ}
    (hg : Measurable (fun z : ℝ≥0 × ℝ => g z.1 z.2)) :
    IsProgressive ℱ (fun t ω => g t (X t ω)) := by
  have hXp : IsProgressive ℱ X :=
    (StronglyAdapted.isStronglyProgressive_of_continuous
      ((stronglyAdapted_iff_adapted).2 hXa) hXc).isProgressive
  intro i
  have h1 : Measurable[Subtype.instMeasurableSpace.prod (ℱ i)]
      fun p : Set.Iic i × Ω => ((p.1 : ℝ≥0), X p.1 p.2) := by
    refine Measurable.prodMk (m := Subtype.instMeasurableSpace.prod (ℱ i)) ?_ (hXp i)
    exact measurable_subtype_coe.comp (@measurable_fst _ _ _ (ℱ i))
  exact hg.comp h1

theorem regularCurve_jordan_pf {c : ℝ≥0 → ℝ} (hc : RegularCurve c) :
    ∃ p q : ℝ≥0 → ℝ, Continuous p ∧ Continuous q ∧ Monotone p ∧ Monotone q ∧ p 0 = 0 ∧
      q 0 = 0 ∧ ∀ t, c t = c 0 + p t - q t := by
  obtain ⟨hcc, hbv⟩ := hc
  have hloc : LocallyBoundedVariationOn c Set.univ := by
    intro a b _ _
    exact (hbv (max a b)).mono (fun x hx => ⟨bot_le, hx.2.2.trans (le_max_right _ _)⟩)
  set v : ℝ≥0 → ℝ := variationOnFromTo c Set.univ 0 with hv
  have hvc : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro b
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · rw [← continuousWithinAt_Iio_iff_Iic]
      have := variationOnFromTo.tendsto_left (s := Set.univ) (l := c b) (Set.mem_univ 0)
        (Set.mem_univ b) hloc (by
          rw [Set.univ_inter]; exact (hcc.tendsto b).mono_left nhdsWithin_le_nhds)
      rw [Set.univ_inter, dist_self, sub_zero] at this
      exact this
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      have := variationOnFromTo.tendsto_right (s := Set.univ) (l := c b) (Set.mem_univ 0)
        (Set.mem_univ b) hloc (by
          rw [Set.univ_inter]; exact (hcc.tendsto b).mono_left nhdsWithin_le_nhds)
      rw [Set.univ_inter, dist_self, add_zero] at this
      exact this
  have hm1 := variationOnFromTo.add_self_monotoneOn hloc (Set.mem_univ (0 : ℝ≥0))
  have hm2 := variationOnFromTo.sub_self_monotoneOn hloc (Set.mem_univ (0 : ℝ≥0))
  refine ⟨fun x => (v x + (c x - c 0)) / 2, fun x => (v x - (c x - c 0)) / 2,
    ((hvc.add (hcc.sub continuous_const)).div_const 2),
    ((hvc.sub (hcc.sub continuous_const)).div_const 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have := hm1 (Set.mem_univ x) (Set.mem_univ y) hxy
    simp only [Pi.add_apply] at this
    dsimp only
    linarith
  · intro x y hxy
    have := hm2 (Set.mem_univ x) (Set.mem_univ y) hxy
    simp only [Pi.sub_apply] at this
    dsimp only
    linarith
  · simp [hv, variationOnFromTo.self]
  · simp [hv, variationOnFromTo.self]
  · intro t; ring

namespace A2Aux

lemma two_pow_pos' (n : ℕ) : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n

lemma dyLeft_le (n : ℕ) (x : ℝ≥0) : dyLeft n x ≤ x := by
  unfold dyLeft
  rw [div_le_iff₀ (two_pow_pos' n)]
  rcases Nat.eq_zero_or_pos (⌈(2 : ℝ≥0) ^ n * x⌉₊) with h | h
  · rw [h]; simp
  · have h1 := Nat.ceil_lt_add_one (show (0:ℝ≥0) ≤ (2 : ℝ≥0) ^ n * x by positivity)
    have : ((⌈(2 : ℝ≥0) ^ n * x⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = (⌈(2 : ℝ≥0) ^ n * x⌉₊ : ℝ≥0) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel h]
    rw [mul_comm x]
    have h2 : ((⌈(2 : ℝ≥0) ^ n * x⌉₊ - 1 : ℕ) : ℝ≥0) + 1 < (2 : ℝ≥0) ^ n * x + 1 := by
      rw [this]; exact h1
    exact (lt_of_add_lt_add_right h2).le

lemma le_dyLeft (n : ℕ) (x : ℝ≥0) : (x : ℝ) - (1 / 2) ^ n ≤ dyLeft n x := by
  unfold dyLeft
  have hp : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  rcases Nat.eq_zero_or_pos (⌈(2 : ℝ≥0) ^ n * x⌉₊) with h | h
  · rw [Nat.ceil_eq_zero] at h
    have hx : x = 0 := by
      have := le_antisymm h (by positivity)
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (two_pow_pos' n).ne'
      · exact h'
    subst hx; simp
  · have h1 := Nat.le_ceil ((2 : ℝ≥0) ^ n * x)
    have hc : (((⌈(2 : ℝ≥0) ^ n * x⌉₊ - 1 : ℕ) : ℝ≥0) : ℝ) =
        (⌈(2 : ℝ≥0) ^ n * x⌉₊ : ℝ) - 1 := by
      rw [NNReal.coe_natCast, Nat.cast_sub h]; simp
    have h1' : (2 : ℝ) ^ n * x ≤ (⌈(2 : ℝ≥0) ^ n * x⌉₊ : ℝ) := by exact_mod_cast h1
    rw [NNReal.coe_div, hc, NNReal.coe_pow, NNReal.coe_ofNat, le_div_iff₀ hp, sub_mul,
      one_div_pow, div_mul_cancel₀ _ hp.ne']
    linarith

lemma tendsto_dyLeft (x : ℝ≥0) : Tendsto (fun n => dyLeft n x) atTop (𝓝 x) := by
  rw [← NNReal.tendsto_coe]
  have hl : Tendsto (fun n : ℕ => (x : ℝ) - (1 / 2) ^ n) atTop (𝓝 x) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_sub (x : ℝ)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (le_dyLeft · x)
    (fun n => by exact_mod_cast dyLeft_le n x)

lemma gp_mono (n : ℕ) (t : ℝ≥0) {j k : ℕ} (h : j ≤ k) : gp n t j ≤ gp n t k := by
  unfold gp
  exact min_le_min_right _ (div_le_div_of_nonneg_right (by exact_mod_cast h) bot_le)

lemma gp_zero (n : ℕ) (t : ℝ≥0) : gp n t 0 = 0 := by simp [gp]

lemma gp_gN (n : ℕ) (t : ℝ≥0) : gp n t (gN n t) = t := by
  unfold gp gN
  refine min_eq_right ?_
  rw [le_div_iff₀ (two_pow_pos' n), mul_comm]
  exact Nat.le_ceil _

lemma gp_of_lt (n : ℕ) (t : ℝ≥0) {k : ℕ} (hk : k < gN n t) : gp n t k = (k : ℝ≥0) / 2 ^ n := by
  unfold gp
  refine min_eq_left ?_
  unfold gN at hk
  rw [Nat.lt_ceil] at hk
  rw [div_le_iff₀ (two_pow_pos' n), mul_comm]; exact hk.le

lemma dyLeft_eq (n : ℕ) (t : ℝ≥0) {k : ℕ} (hk : k < gN n t) {x : ℝ≥0}
    (h1 : gp n t k < x) (h2 : x ≤ gp n t (k + 1)) : dyLeft n x = gp n t k := by
  rw [gp_of_lt n t hk] at h1 ⊢
  have h2' : x ≤ ((k : ℝ≥0) + 1) / 2 ^ n := by
    have := h2.trans (min_le_left _ _); simpa using this
  unfold dyLeft
  have hc : ⌈(2 : ℝ≥0) ^ n * x⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    constructor
    · rw [div_lt_iff₀ (two_pow_pos' n)] at h1; rw [mul_comm]; simpa using h1
    · rw [le_div_iff₀ (two_pow_pos' n)] at h2'; rw [mul_comm]; push_cast; exact h2'
  rw [hc, Nat.add_sub_cancel]

end A2Aux

open A2Aux in

theorem tendsto_rs_pf (f : StieltjesFunction ℝ) (hf : Continuous f) {g : ℝ≥0 → ℝ}
    (hg : Continuous g) (t : ℝ≥0) :
    Tendsto (fun n => ∑ k ∈ Finset.range (gN n t),
        g (gp n t k) * (f (gp n t (k + 1)) - f (gp n t k))) atTop
      (𝓝 (∫ s in Set.Ioc 0 (t : ℝ), g s.toNNReal ∂f.measure)) := by
  set μ := f.measure
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ Set.Icc (0 : ℝ≥0) t, ‖g x‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  have hfin : ∀ b : ℝ, μ (Set.Ioc 0 b) ≠ ⊤ := fun b => by
    rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top

  let h : ℕ → ℝ → ℝ := fun n s => g (dyLeft n s.toNNReal)
  have hmeas_dy : ∀ n, Measurable (dyLeft n) := by
    intro n
    unfold dyLeft
    exact Measurable.div_const ((measurable_from_nat (f := fun k : ℕ => ((k - 1 : ℕ) : ℝ≥0))).comp
      (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))) _
  have hhm : ∀ n, Measurable (h n) := fun n =>
    hg.measurable.comp ((hmeas_dy n).comp measurable_real_toNNReal)
  have hbound : ∀ n, ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖h n s‖ ≤ C := by
    intro n s hs
    refine hC _ ⟨bot_le, (dyLeft_le n _).trans ?_⟩
    rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
  have hint : ∀ n, ∀ b : ℝ, b ≤ t → IntegrableOn (h n) (Set.Ioc 0 b) μ := by
    intro n b hb
    have : IsFiniteMeasure (μ.restrict (Set.Ioc 0 b)) := isFiniteMeasure_restrict.2 (hfin b)
    refine Integrable.of_bound (hhm n).aestronglyMeasurable C ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun s hs => hbound n s ⟨hs.1, hs.2.trans hb⟩

  have hsum : ∀ n, ∑ k ∈ Finset.range (gN n t),
      g (gp n t k) * (f (gp n t (k + 1)) - f (gp n t k)) =
        ∫ s in Set.Ioc 0 (t : ℝ), h n s ∂μ := by
    intro n
    have key : ∀ m ≤ gN n t, ∑ k ∈ Finset.range m,
        g (gp n t k) * (f (gp n t (k + 1)) - f (gp n t k)) =
          ∫ s in Set.Ioc 0 ((gp n t m : ℝ≥0) : ℝ), h n s ∂μ := by
      intro m
      induction m with
      | zero => intro _; simp [gp_zero]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hm)]
        have hmlt : m < gN n t := hm
        have hle : (gp n t m : ℝ) ≤ gp n t (m + 1) := by
          exact_mod_cast gp_mono n t (Nat.le_succ m)
        have hgpt : ((gp n t (m + 1) : ℝ≥0) : ℝ) ≤ t := by
          exact_mod_cast min_le_right _ _
        have hgm : ((gp n t m : ℝ≥0) : ℝ) ≤ t := by
          exact_mod_cast min_le_right _ _
        rw [← Set.Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg _) hle,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hint n ((gp n t m : ℝ≥0) : ℝ) hgm) ((hint n _ hgpt).mono_set
              (Set.Ioc_subset_Ioc_left (NNReal.coe_nonneg _)))]
        congr 1
        have hc : ∀ s ∈ Set.Ioc (gp n t m : ℝ) (gp n t (m + 1)), h n s = g (gp n t m) := by
          intro s hs
          have hs0 : 0 < s := lt_of_le_of_lt (NNReal.coe_nonneg _) hs.1
          show g (dyLeft n s.toNNReal) = g (gp n t m)
          rw [dyLeft_eq n t hmlt]
          · rw [Real.lt_toNNReal_iff_coe_lt]; exact hs.1
          · rw [Real.toNNReal_le_iff_le_coe]; exact hs.2
        rw [setIntegral_congr_fun measurableSet_Ioc hc, setIntegral_const, smul_eq_mul,
          Measure.real, StieltjesFunction.measure_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.2 (f.mono hle)), mul_comm]
    rw [key _ le_rfl, gp_gN]
  simp_rw [hsum]

  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hhm n).aestronglyMeasurable) ?_ ?_ ?_
  · have : IsFiniteMeasure (μ.restrict (Set.Ioc 0 (t : ℝ))) :=
      isFiniteMeasure_restrict.2 (hfin _)
    exact integrable_const C
  · intro n
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall (hbound n)
  · exact Filter.Eventually.of_forall fun s =>
      (hg.tendsto _).comp (tendsto_dyLeft s.toNNReal)

end PeskirShiryaev.LocalTime.LT

end

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {X : ℝ≥0 → Ω → ℝ}
    (hXc : ∀ ω, Continuous (fun t => X t ω)) (hXa : Adapted ℱ X) {g : ℝ≥0 → ℝ → ℝ}
    (hg : Measurable (fun z : ℝ≥0 × ℝ => g z.1 z.2)) :
    IsProgressive ℱ (fun t ω => g t (X t ω)) :=
  PeskirShiryaev.LocalTime.LT.isProgressive_comp_pf hXc hXa hg
