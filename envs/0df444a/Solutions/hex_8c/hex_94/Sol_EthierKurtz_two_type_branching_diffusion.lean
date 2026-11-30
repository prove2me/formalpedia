-- Prove2me | solution 1 for EthierKurtz.two_type_branching_diffusion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:44:02.244072+00:00
-- url     : https://prove2.me/submissions/c0a39da9-03f1-4d53-b8f4-ef969afdb0ce

import Theorems.hex_90.hex_59.Thm_EthierKurtz_twoType_good_realization
import Theorems.hex_26.hex_63.Thm_EthierKurtz_twoType_fdd_unique
import Theorems.hex_4e.hex_32.Thm_EthierKurtz_twoType_path_functional_law_eq

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff

namespace MainTT

open EthierKurtz

noncomputable def phi (v : Fin 2 → ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (v 0 * p.1 + v 1 * p.2) / (n + 1 : ℕ)

lemma tm_eq {Ω : Type*} (v : Fin 2 → ℝ) (n : ℕ) (Z : ℝ≥0 → Ω → ℕ × ℕ) (t : ℝ≥0) (w : Ω) :
    twoTypeMode v n Z t w = phi v n (Z ((n + 1 : ℕ) * t) w) := rfl

lemma eventually_eq_right {Ω : Type*} (Z : ℝ≥0 → Ω → ℕ × ℕ) (hZc : HasCadlagPaths Z)
    (w : Ω) (u : ℝ≥0) : ∀ᶠ s in 𝓝[≥] u, Z s w = Z u w := by
  have := (hZc w).1 u
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure] at this
  exact this

lemma finite_image_Icc {Ω : Type*} (Z : ℝ≥0 → Ω → ℕ × ℕ) (hZc : HasCadlagPaths Z)
    (w : Ω) (M : ℝ≥0) : ((fun s => Z s w) '' Set.Icc 0 M).Finite := by
  refine (isCompact_Icc).induction_on (p := fun S => ((fun s => Z s w) '' S).Finite) (by simp)
    (fun s t hst ht => ht.subset (Set.image_mono hst))
    (fun s t hs ht => by rw [Set.image_union]; exact hs.union ht) ?_
  intro x _
  obtain ⟨a, ha⟩ : ∃ a : ℕ × ℕ, ∀ᶠ s in 𝓝[<] x, Z s w = a := by
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ x) with h | h
    · subst h
      exact ⟨0, eventually_nhdsWithin_of_forall fun s hs => absurd (Set.mem_Iio.1 hs) not_lt_zero⟩
    · obtain ⟨a, ha⟩ := (hZc w).2 x h
      rw [nhds_discrete, tendsto_pure] at ha
      exact ⟨a, ha⟩
  refine ⟨{s | Z s w = Z x w ∨ Z s w = a}, ?_, ?_⟩
  · apply mem_nhdsWithin_of_mem_nhds
    rw [← nhdsLT_sup_nhdsGE]
    exact Filter.mem_sup.2 ⟨ha.mono fun s hs => Or.inr hs,
      (eventually_eq_right Z hZc w x).mono fun s hs => Or.inl hs⟩
  · apply ((Set.finite_singleton (Z x w)).insert a).subset
    rintro _ ⟨s, hs, rfl⟩
    rcases hs with h | h <;> simp [h]

lemma bound_Icc {Ω : Type*} (Z : ℝ≥0 → Ω → ℕ × ℕ) (hZc : HasCadlagPaths Z)
    (w : Ω) (M : ℝ≥0) (h : ℕ × ℕ → ℝ) : ∃ C, ∀ s ≤ M, |h (Z s w)| ≤ C := by
  obtain ⟨C, hC⟩ := ((finite_image_Icc Z hZc w M).image (fun q => |h q|)).bddAbove
  exact ⟨C, fun s hs => hC ⟨Z s w, ⟨s, ⟨zero_le, hs⟩, rfl⟩, rfl⟩⟩

lemma scaled_right {Ω : Type*} (Z : ℝ≥0 → Ω → ℕ × ℕ) (hZc : HasCadlagPaths Z) (n : ℕ) (w : Ω)
    (t : ℝ≥0) : ∀ᶠ s in 𝓝[≥] t, Z ((n + 1 : ℕ) * s) w = Z ((n + 1 : ℕ) * t) w := by
  have h1 : Tendsto (fun s => ((n + 1 : ℕ) : ℝ≥0) * s) (𝓝[≥] t)
      (𝓝[≥] (((n + 1 : ℕ) : ℝ≥0) * t)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto t).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs =>
        Set.mem_Ici.2 (mul_le_mul_of_nonneg_left (Set.mem_Ici.1 hs) zero_le)⟩
  exact h1.eventually (eventually_eq_right Z hZc w _)

lemma scaled_left {Ω : Type*} (Z : ℝ≥0 → Ω → ℕ × ℕ) (hZc : HasCadlagPaths Z) (n : ℕ) (w : Ω)
    (t : ℝ≥0) (ht : 0 < t) : ∃ a, ∀ᶠ s in 𝓝[<] t, Z ((n + 1 : ℕ) * s) w = a := by
  have hN : (0 : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := by positivity
  obtain ⟨a, ha⟩ := (hZc w).2 _ (mul_pos hN ht)
  rw [nhds_discrete, tendsto_pure] at ha
  have h1 : Tendsto (fun s => ((n + 1 : ℕ) : ℝ≥0) * s) (𝓝[<] t)
      (𝓝[<] (((n + 1 : ℕ) : ℝ≥0) * t)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto t).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs =>
        Set.mem_Iio.2 (mul_lt_mul_of_pos_left (Set.mem_Iio.1 hs) hN)⟩
  exact ⟨a, h1.eventually ha⟩

lemma cadlag_comp {E : Type*} [TopologicalSpace E] (x : ℝ≥0 → ℕ × ℕ)
    (hr : ∀ t, ∀ᶠ s in 𝓝[≥] t, x s = x t) (hl : ∀ t, 0 < t → ∃ a, ∀ᶠ s in 𝓝[<] t, x s = a)
    (G : ℕ × ℕ → ℝ≥0 → E) (hG : ∀ p, Continuous (G p)) :
    (∀ t, ContinuousWithinAt (fun s => G (x s) s) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ b, Tendsto (fun s => G (x s) s) (𝓝[<] t) (𝓝 b) := by
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · have h := ((hG (x t)).tendsto t).mono_left (nhdsWithin_le_nhds (s := Set.Ici t))
    exact h.congr' ((hr t).mono fun s hs => by simp only [hs])
  · obtain ⟨a, ha⟩ := hl t ht
    exact ⟨G a t, (((hG a).tendsto t).mono_left nhdsWithin_le_nhds).congr'
      (ha.mono fun s hs => by simp only [hs])⟩

lemma path_meas {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (n : ℕ) :
    Measurable (fun p : Ω × ℝ => Z ((n + 1 : ℕ) * p.2.toNNReal) p.1) :=
  hZm.comp ((measurable_const.mul (measurable_real_toNNReal.comp measurable_snd)).prodMk
    measurable_fst)

lemma ii {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (hZc : HasCadlagPaths Z) (n : ℕ)
    (g : ℕ × ℕ → ℝ) (w : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => g (Z ((n + 1 : ℕ) * s.toNNReal) w)) volume a b := by
  obtain ⟨C, hC⟩ := bound_Icc Z hZc w (((n + 1 : ℕ) : ℝ≥0) * (max a b).toNNReal) g
  refine (intervalIntegrable_const (c := C)).mono_fun ?_ ?_
  · exact ((measurable_of_countable g).comp ((path_meas Z hZm n).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs => ?_)
    show ‖g _‖ ≤ |C|
    rw [Real.norm_eq_abs]
    refine (hC _ ?_).trans (le_abs_self C)
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply Real.toNNReal_le_toNNReal
    exact (Set.mem_uIoc.1 hs).elim (fun h => h.2.trans (le_max_right _ _))
      (fun h => h.2.trans (le_max_left _ _))

lemma ii_tm {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (hZc : HasCadlagPaths Z) (v : Fin 2 → ℝ)
    (n : ℕ) (c : ℝ) (w : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => c * twoTypeMode v n Z s.toNNReal w) volume a b :=
  ii Z hZm hZc n (fun p => c * phi v n p) w a b

lemma J_cont {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (hZc : HasCadlagPaths Z) (v : Fin 2 → ℝ)
    (n : ℕ) (c : ℝ) (w : Ω) :
    Continuous (fun t : ℝ≥0 => ∫ s in (0 : ℝ)..(t : ℝ), c * twoTypeMode v n Z s.toNNReal w) :=
  (intervalIntegral.continuous_primitive (fun a b => ii_tm Z hZm hZc v n c w a b) 0).comp
    NNReal.continuous_coe

lemma J_meas {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (v : Fin 2 → ℝ)
    (n : ℕ) (c : ℝ) (a b : ℝ) :
    Measurable (fun w => ∫ s in a..b, c * twoTypeMode v n Z s.toNNReal w) := by
  have hm : Measurable (fun p : Ω × ℝ => c * twoTypeMode v n Z p.2.toNNReal p.1) :=
    measurable_const.mul ((measurable_of_countable (phi v n)).comp (path_meas Z hZm n))
  have h1 := StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc a b))
    hm.stronglyMeasurable
  have h2 := StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc b a))
    hm.stronglyMeasurable
  exact (h1.sub h2).measurable

noncomputable def Lf {Ω : Type*} (ν μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (t : ℝ≥0) (w : Ω) : EuclideanSpace ℝ (Fin 2) :=
  twoTypeMode ν n Z t w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (twoTypeMode μ n Z t w +
      ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

lemma Lf_cadlag {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (hZc : HasCadlagPaths Z)
    (ν μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) (w : Ω) :
    (∀ t, ContinuousWithinAt (fun t => Lf ν μ η n Z t w) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ b, Tendsto (fun t => Lf ν μ η n Z t w) (𝓝[<] t) (𝓝 b) :=
  cadlag_comp (fun s => Z ((n + 1 : ℕ) * s) w) (scaled_right Z hZc n w)
    (scaled_left Z hZc n w)
    (fun p t => phi ν n p • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (phi μ n p + ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    (fun _ => continuous_const.add ((continuous_const.add (J_cont Z hZm hZc μ n _ w)).smul
      continuous_const))

lemma Lf_meas {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2))
    (ν μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (fun w => Lf ν μ η n Z t w) := by
  have hZt : Measurable (Z (((n + 1 : ℕ) : ℝ≥0) * t)) :=
    hZm.comp (measurable_const.prodMk measurable_id)
  have h1 : Measurable (fun w => twoTypeMode ν n Z t w) :=
    (measurable_of_countable (phi ν n)).comp hZt
  have h2 : Measurable (fun w => twoTypeMode μ n Z t w) :=
    (measurable_of_countable (phi μ n)).comp hZt
  exact (h1.smul_const _).add ((h2.add (J_meas Z hZm μ n _ 0 t)).smul_const _)


noncomputable def e (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

lemma e_dense : Dense (Set.range e) :=
  (DenseRange.comp (Function.Surjective.denseRange (fun x : ℝ≥0 => ⟨(x : ℝ), Real.toNNReal_coe⟩)) Rat.denseRange_cast
    continuous_real_toNNReal :)

lemma right_closure (f : ℝ≥0 → ℝ) (hf : ∀ t, ContinuousWithinAt f (Set.Ici t) t)
    (T : ℝ≥0) (c : ℝ) (hT : f T ≤ c) (h : ∀ q, e q ≤ T → f (e q) ≤ c) :
    ∀ t ≤ T, f t ≤ c := by
  intro t htT
  rcases eq_or_lt_of_le htT with rfl | hlt
  · exact hT
  by_contra hc
  push Not at hc
  have hev : ∀ᶠ s in 𝓝[≥] t, c < f s := (hf t).eventually (lt_mem_nhds hc)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  obtain ⟨s, ⟨q, rfl⟩, hs⟩ := e_dense.exists_between (lt_min hu hlt)
  have h1 := h q (lt_of_lt_of_le hs.2 (min_le_right _ _)).le
  exact absurd h1 (not_le.2 (hsub ⟨hs.1.le, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩))

lemma meas_forall_le {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0 → ℝ)
    (hfm : ∀ t, Measurable (fun a => f a t))
    (hrc : ∀ a t, ContinuousWithinAt (f a) (Set.Ici t) t) (T : ℝ≥0) (c : ℝ) :
    MeasurableSet {a | ∀ t ≤ T, f a t ≤ c} := by
  have : {a | ∀ t ≤ T, f a t ≤ c} =
      {a | f a T ≤ c} ∩ ⋂ q : ℚ, ⋂ (_ : e q ≤ T), {a | f a (e q) ≤ c} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨h T le_rfl, fun q hq => h _ hq⟩,
      fun h => right_closure (f a) (hrc a) T c h.1 h.2⟩
  rw [this]
  exact (measurableSet_le (hfm T) measurable_const).inter
    (MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      measurableSet_le (hfm _) measurable_const)

lemma meas_exists_lt {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0 → ℝ)
    (hfm : ∀ t, Measurable (fun a => f a t))
    (hrc : ∀ a t, ContinuousWithinAt (f a) (Set.Ici t) t) (T : ℝ≥0) (c : ℝ) :
    MeasurableSet {a | ∃ t : ℝ≥0, t ≤ T ∧ c < f a t} := by
  have : {a | ∃ t : ℝ≥0, t ≤ T ∧ c < f a t} = {a | ∀ t ≤ T, f a t ≤ c}ᶜ := by
    ext a; simp
  rw [this]
  exact (meas_forall_le f hfm hrc T c).compl

lemma tendsto_measure_zero {α : Type*} [MeasurableSpace α] (P : Measure α) [IsFiniteMeasure P]
    (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n)) (h : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∉ A n) :
    Tendsto (fun n => P (A n)) atTop (𝓝 0) := by
  let B : ℕ → Set α := fun n => ⋃ m ≥ n, A m
  have hB : Antitone B := fun n n' hnn' => Set.biUnion_mono (fun m hm => le_trans hnn' hm)
    (fun _ _ => le_rfl)
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hA m
  have h0 : P (⋂ n, B n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h)
    intro w hw
    simp only [Set.mem_iInter, Set.mem_iUnion, B] at hw
    simp only [Set.mem_ofPred_eq, eventually_atTop, not_exists, not_forall, not_not]
    intro n
    obtain ⟨m, hm, hmA⟩ := hw n
    exact ⟨m, hm, hmA⟩
  have hT := tendsto_measure_iInter_atTop (μ := P) (fun n => (hBm n).nullMeasurableSet) hB
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le')
    (fun n => measure_mono (Set.subset_biUnion_of_mem (u := A) (le_refl n)))

lemma integral_map_or_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P : Measure α}
    {Φ : α → β} (hΦ : AEMeasurable Φ P) (F : β → ℝ) (h : ∫ x, F (Φ x) ∂P = 0) :
    ∫ y, F y ∂(Measure.map Φ P) = 0 := by
  by_cases hF : AEStronglyMeasurable F (Measure.map Φ P)
  · rw [integral_map hΦ hF]; exact h
  · exact integral_non_aestronglyMeasurable hF

abbrev CP := {x : ℝ≥0 → EuclideanSpace ℝ (Fin 2) // Continuous x}
abbrev DP := {x : ℝ≥0 → EuclideanSpace ℝ (Fin 2) //
  (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧ ∀ t : ℝ≥0, 0 < t → ∃ b, Tendsto x (𝓝[<] t) (𝓝 b)}

lemma meas_ev1 (t : ℝ≥0) : Measurable (fun q : CP × (ℕ → DP) => q.1.val t) :=
  (measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_fst)

lemma meas_ev2 (n : ℕ) (t : ℝ≥0) : Measurable (fun q : CP × (ℕ → DP) => (q.2 n).val t) :=
  (measurable_pi_apply t).comp (measurable_subtype_coe.comp ((measurable_pi_apply n).comp
    measurable_snd))

lemma cont_coord (i : Fin 2) : Continuous (fun y : EuclideanSpace ℝ (Fin 2) => y i) := by
  fun_prop

lemma coord_le (x y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i - y i| ≤ ‖x - y‖ := by
  have := PiLp.norm_apply_le (x - y) i
  simpa using this

/-- measurable subset of the nonnegativity event -/
def Gnn : Set (CP × (ℕ → DP)) := ⋂ q : ℚ, {x | 0 ≤ x.1.val (e q) 0}

lemma Gnn_meas : MeasurableSet Gnn :=
  MeasurableSet.iInter fun q => measurableSet_le measurable_const
    ((cont_coord 0).measurable.comp (meas_ev1 _))

lemma Gnn_sub (x : CP × (ℕ → DP)) (hx : x ∈ Gnn) : ∀ t, 0 ≤ x.1.val t 0 := by
  intro t
  have hcl : IsClosed {t | 0 ≤ x.1.val t 0} :=
    isClosed_le continuous_const ((cont_coord 0).comp x.1.2)
  have hsub : Set.range e ⊆ {t | 0 ≤ x.1.val t 0} := by
    rintro _ ⟨q, rfl⟩
    exact Set.mem_iInter.1 hx q
  exact closure_minimal hsub hcl (e_dense.closure_eq.symm ▸ Set.mem_univ t)

/-- measurable subset of the convergence event -/
def Gcv : Set (CP × (ℕ → DP)) := ⋂ N : ℕ, ⋂ k : ℕ, ⋃ n0 : ℕ, ⋂ n ≥ n0,
  {x | ∀ t ≤ (N : ℝ≥0), ‖(x.2 n).val t - x.1.val t‖ ≤ 1 / (k + 1)}

lemma Gcv_meas : MeasurableSet Gcv := by
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun k => MeasurableSet.iUnion
    fun n0 => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  exact meas_forall_le (fun (x : CP × (ℕ → DP)) t => ‖(x.2 n).val t - x.1.val t‖)
    (fun t => ((meas_ev2 n t).sub (meas_ev1 t)).norm)
    (fun x t => (((x.2 n).2.1 t).sub (x.1.2.continuousWithinAt)).norm) _ _

lemma Gcv_sub (x : CP × (ℕ → DP)) (hx : x ∈ Gcv) : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(x.2 n).val t - x.1.val t‖ < ε := by
  intro T ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge T
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have := Set.mem_iInter.1 (Set.mem_iInter.1 hx N) k
  obtain ⟨n0, hn0⟩ := Set.mem_iUnion.1 this
  refine eventually_atTop.2 ⟨n0, fun n hn t ht => ?_⟩
  have h := Set.mem_iInter.1 (Set.mem_iInter.1 hn0 n) hn
  exact lt_of_le_of_lt (h t (ht.trans hN)) hk


lemma dec_meas {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (μ : Fin 2 → ℝ) (n : ℕ) (η : ℝ)
    (t : ℝ≥0) :
    Measurable (fun w => |twoTypeMode μ n Z t w -
      twoTypeMode μ n Z 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|) := by
  have hZt : ∀ t, Measurable (fun w => twoTypeMode μ n Z t w) := fun t =>
    (measurable_of_countable (phi μ n)).comp (hZm.comp (measurable_const.prodMk measurable_id))
  exact continuous_abs.measurable.comp ((hZt t).sub ((hZt 0).mul_const _))

lemma dec_rc {Ω : Type*} (Z : ℝ≥0 → Ω → ℕ × ℕ) (hZc : HasCadlagPaths Z)
    (μ : Fin 2 → ℝ) (n : ℕ) (η : ℝ) (w : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun t : ℝ≥0 => |twoTypeMode μ n Z t w -
      twoTypeMode μ n Z 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|) (Set.Ici t) t :=
  (cadlag_comp (fun s => Z ((n + 1 : ℕ) * s) w) (scaled_right Z hZc n w) (scaled_left Z hZc n w)
    (fun p (t : ℝ≥0) => |phi μ n p - twoTypeMode μ n Z 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|)
    (fun _ => by fun_prop)).1 t

lemma Y0_bound (μ : Fin 2 → ℝ) (z : Fin 2 → ℝ≥0) (n : ℕ) (p : ℕ × ℕ)
    (hp : p = (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊)) :
    |phi μ n p| ≤ |μ 0| * z 0 + |μ 1| * z 1 := by
  subst hp
  unfold phi
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hf : ∀ i, ((⌊((n + 1 : ℕ) : ℝ≥0) * z i⌋₊ : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (z i : ℝ) := by
    intro i
    have := NNReal.coe_le_coe.2 (Nat.floor_le (zero_le (a := ((n + 1 : ℕ) : ℝ≥0) * z i)))
    push_cast at this ⊢
    exact this
  have h0 := hf 0
  have h1 := hf 1
  simp only
  set a : ℝ := ((⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊ : ℕ) : ℝ)
  set b : ℝ := ((⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊ : ℕ) : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |μ 0 * a + μ 1 * b| ≤ |μ 0| * a + |μ 1| * b := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ (|μ 0| * z 0 + |μ 1| * z 1) * ((n + 1 : ℕ) : ℝ) := by
        nlinarith [abs_nonneg (μ 0), abs_nonneg (μ 1),
          mul_le_mul_of_nonneg_left h0 (abs_nonneg (μ 0)),
          mul_le_mul_of_nonneg_left h1 (abs_nonneg (μ 1))]

lemma exp_lim (η : ℝ) (hη : 0 < η) (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (fun n : ℕ => Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 := tendsto_neg_atTop_atBot.comp (h1.atTop_mul_const (mul_pos hη (NNReal.coe_pos.2 ht) : 0 < η * (t : ℝ)))
  refine (Real.tendsto_exp_atBot.comp h2).congr fun n => ?_
  simp only [Function.comp]
  congr 1
  push_cast
  ring

lemma Lf_one {Ω : Type*} (ν μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (t : ℝ≥0) (w : Ω) : Lf ν μ η n Z t w 1 = twoTypeMode μ n Z t w +
      ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w := by
  simp [Lf]

lemma drift_lim {Ω : Type*} [MeasurableSpace Ω] (Z : ℕ → ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : ∀ n, Measurable (fun p : ℝ≥0 × Ω => Z n p.1 p.2)) (hZc : ∀ n, HasCadlagPaths (Z n))
    (ν μ : Fin 2 → ℝ) (η : ℝ) (hη : 0 < η) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (w : Ω)
    (B : ℝ) (hB : ∀ n, |twoTypeMode μ n (Z n) 0 w| ≤ B)
    (hw1 : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
      ‖Lf ν μ η n (Z n) t w - V t w‖ < ε)
    (hw2 : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T →
      |twoTypeMode μ n (Z n) t w -
        twoTypeMode μ n (Z n) 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))| < ε)
    (t₁ t₂ : ℝ≥0) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    Tendsto (fun n => ∫ s in (t₁ : ℝ)..(t₂ : ℝ),
      (n + 1 : ℕ) * η * twoTypeMode μ n (Z n) s.toNNReal w) atTop
      (𝓝 (V t₂ w 1 - V t₁ w 1)) := by
  have hY : ∀ t : ℝ≥0, 0 < t → Tendsto (fun n => twoTypeMode μ n (Z n) t w) atTop (𝓝 0) := by
    intro t ht
    have h1 : Tendsto (fun n => twoTypeMode μ n (Z n) t w -
        twoTypeMode μ n (Z n) 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))) atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hw2 t ε hε)
      exact ⟨N, fun n hn => by rw [Real.dist_0_eq_abs]; exact hN n hn t le_rfl⟩
    have h2 : Tendsto (fun n => twoTypeMode μ n (Z n) 0 w *
        Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))) atTop (𝓝 0) := by
      have h3 := (exp_lim η hη t ht).const_mul B
      rw [mul_zero] at h3
      refine squeeze_zero_norm (fun n => ?_) h3
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hB n) (Real.exp_pos _).le
    have := h1.add h2
    rw [add_zero] at this
    exact this.congr fun n => by ring
  have hWl : ∀ t : ℝ≥0, Tendsto (fun n => Lf ν μ η n (Z n) t w 1) atTop (𝓝 (V t w 1)) := by
    intro t
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw1 t ε hε)
    exact ⟨N, fun n hn => by
      rw [Real.dist_eq]; exact lt_of_le_of_lt (coord_le _ _ 1) (hN n hn t le_rfl)⟩
  have hI : ∀ t : ℝ≥0, 0 < t → Tendsto (fun n => ∫ s in (0 : ℝ)..(t : ℝ),
      (n + 1 : ℕ) * η * twoTypeMode μ n (Z n) s.toNNReal w) atTop (𝓝 (V t w 1)) := by
    intro t ht
    have := (hWl t).sub (hY t ht)
    rw [sub_zero] at this
    exact this.congr fun n => by rw [Lf_one]; ring
  refine ((hI t₂ ht₂).sub (hI t₁ ht₁)).congr fun n => ?_
  exact intervalIntegral.integral_interval_sub_left (ii_tm (Z n) (hZm n) (hZc n) μ n _ w _ _)
    (ii_tm (Z n) (hZm n) (hZc n) μ n _ w _ _)

lemma recon_alg (a b c0 ex N d ν0 ν1 μ0 μ1 : ℝ) (hN : N ≠ 0) (hd : d ≠ 0)
    (hdd : d = ν0 * μ1 - μ0 * ν1) :
    a / N - (μ1 * ((ν0 * a + ν1 * b) / N) - ν1 * c0 * ex) / d =
      -(ν1 / d) * ((μ0 * a + μ1 * b) / N - c0 * ex) := by
  have key : a / N = (μ1 * ((ν0 * a + ν1 * b) / N) - ν1 * ((μ0 * a + μ1 * b) / N)) / d := by
    rw [eq_div_iff hd, hdd]
    field_simp
    ring
  rw [key]
  field_simp
  ring

end MainTT

open EthierKurtz

theorem solution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (rate : Fin 2 → ℝ) (hrate : ∀ i, 0 < rate i)
    (ρ : Fin 2 → Measure (ℕ × ℕ)) [∀ i, IsProbabilityMeasure (ρ i)]
    (hthird : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)^3) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)^3) (ρ i))
    (m : Matrix (Fin 2) (Fin 2) ℝ)
    (hm : ∀ i, m i 0 = ∫ k, (k.1 : ℝ) ∂ρ i)
    (hm' : ∀ i, m i 1 = ∫ k, (k.2 : ℝ) ∂ρ i)
    (hmpos : ∀ i j, 0 < m i j)
    (ν μ : Fin 2 → ℝ) (η : ℝ) (hη : 0 < η)
    (hνpos : ∀ i, 0 < ν i) (hμsign : μ 0 * μ 1 < 0)
    (hν : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * ν j = 0)
    (hμ : ∀ i, ∑ j : Fin 2, rate i * (m i j - if i = j then 1 else 0) * μ j = -η * μ i)
    (z : Fin 2 → ℝ≥0)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ∀ n, ℝ≥0 → Ω n → ℕ × ℕ)
    (hZ : ∀ n, IsTwoTypeBranching rate ρ (P n) (Z n))
    (hinit : ∀ n w, Z n 0 w =
      (⌊((n + 1 : ℕ) : ℝ≥0) * z 0⌋₊, ⌊((n + 1 : ℕ) : ℝ≥0) * z 1⌋₊)) :
    let X := fun n => twoTypeMode ν n (Z n)
    let Y := fun n => twoTypeMode μ n (Z n)
    let W := fun n t w => Y n t w +
      ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * Y n s.toNNReal w
    let L := fun n t w => X n t w • EuclideanSpace.single (0 : Fin 2) 1 +
      W n t w • EuclideanSpace.single (1 : Fin 2) 1
    let v := fun i : Fin 2 => if i = 0 then ν else μ
    let α := fun (r i j : Fin 2) => ∫ k : ℕ × ℕ,
      (v i 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v i 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) *
      (v j 0 * ((k.1 : ℝ) - if r = 0 then 1 else 0) +
        v j 1 * ((k.2 : ℝ) - if r = 1 then 1 else 0)) ∂ρ r
    let d := ν 0 * μ 1 - μ 0 * ν 1
    let a := fun i j => (rate 0 * μ 1 * α 0 i j - rate 1 * μ 0 * α 1 i j) / d
    let initial : EuclideanSpace ℝ (Fin 2) :=
      (ν 0 * z 0 + ν 1 * z 1) • EuclideanSpace.single 0 1 +
      (μ 0 * z 0 + μ 1 * z 1) • EuclideanSpace.single 1 1
    ∃ Q : Measure
      ({x : ℝ≥0 → EuclideanSpace ℝ (Fin 2) // Continuous x} ×
        (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin 2) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ b, Tendsto x (𝓝[<] t) (𝓝 b)})),
      IsProbabilityMeasure Q ∧
      (∀ n, Measure.map (fun q => (q.2 n).val) Q =
        Measure.map (fun w t => L n t w) (P n)) ∧
      IsContinuousDiffusionLaw (fun x i j => x 0 * a i j) (fun _ => 0)
        (Measure.dirac initial) Q (fun t q => q.1.val t) ∧
      (∀ᵐ q ∂Q, ∀ t, 0 ≤ q.1.val t 0) ∧
      (∀ᵐ q ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(q.2 n).val t - q.1.val t‖ < ε) ∧
      (∀ T : ℝ≥0, 0 < T → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => P n {w | ∃ t : ℝ≥0, t ≤ T ∧
          ε < |Y n t w - Y n 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|})
          atTop (𝓝 0)) ∧
      (∀ t₁ t₂ : ℝ≥0, 0 < t₁ → t₁ < t₂ →
        ∀ f : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun n => ∫ w, f (∫ s in (t₁ : ℝ)..(t₂ : ℝ),
            (n + 1 : ℕ) * η * Y n s.toNNReal w) ∂P n)
            atTop (𝓝 (∫ q, f (q.1.val t₂ 1 - q.1.val t₁ 1) ∂Q))) ∧
      (∀ T : ℝ≥0, 0 < T → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => P n {w | ∃ t : ℝ≥0, t ≤ T ∧
          ε < |((Z n ((n + 1 : ℕ) * t) w).1 : ℝ) / (n + 1 : ℕ) -
            (μ 1 * X n t w - ν 1 * Y n 0 w *
              Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))) / d|}) atTop (𝓝 0)) := by
  intro X Y W L v α d a initial
  obtain ⟨Ω₀, mΩ₀, P₀, Z₀, V, hP₀, hbr, hinit₀, hdiff, hnonneg, hconv, hdecay⟩ :=
    twoType_good_realization rate hrate ρ hthird m hm hm' hmpos ν μ η hη hνpos hμsign hν hμ z
  have := hP₀
  -- K1 hypotheses
  have hmean : ∀ i, Integrable (fun k : ℕ × ℕ => (k.1 : ℝ)) (ρ i) ∧
      Integrable (fun k : ℕ × ℕ => (k.2 : ℝ)) (ρ i) := by
    intro i
    have hle : ∀ j : ℕ, ‖(j : ℝ)‖ ≤ ‖(j : ℝ) ^ 3‖ := by
      intro j
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos j with h | h
      · simp [h]
      · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast h
        have h2 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ h1
        calc (j : ℝ) = j * 1 := by ring
          _ ≤ j * j ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = j ^ 3 := by ring
    exact ⟨(hthird i).1.mono (measurable_of_countable _).aestronglyMeasurable
        (ae_of_all _ fun k => hle k.1),
      (hthird i).2.mono (measurable_of_countable _).aestronglyMeasurable
        (ae_of_all _ fun k => hle k.2)⟩
  have hmpos' : ∀ i, 0 < ∫ k, (k.1 : ℝ) ∂ρ i ∧ 0 < ∫ k, (k.2 : ℝ) ∂ρ i := fun i =>
    ⟨(hm i) ▸ hmpos i 0, (hm' i) ▸ hmpos i 1⟩
  have hfdd : ∀ n (k : ℕ) (t : Fin k → ℝ≥0),
      Measure.map (fun w i => Z n (t i) w) (P n) = Measure.map (fun w i => Z₀ n (t i) w) P₀ :=
    fun n k t => twoType_fdd_unique rate hrate ρ hmean hmpos' (P n) P₀ (Z n) (Z₀ n) (hZ n) (hbr n)
      _ (hinit n) (hinit₀ n) k t
  have hK3 := fun n => twoType_path_functional_law_eq (P n) P₀ (Z n) (Z₀ n)
    (hZ n).1 (hbr n).1 (hZ n).2.1 (hbr n).2.1 (hfdd n) ν μ η n
  -- the path map
  have hVc : ∀ w, Continuous (fun t => V t w) := hdiff.2.1
  let Φ : Ω₀ → MainTT.CP × (ℕ → MainTT.DP) := fun w =>
    (⟨fun t => V t w, hVc w⟩, fun n => ⟨fun t => MainTT.Lf ν μ η n (Z₀ n) t w,
      MainTT.Lf_cadlag (Z₀ n) (hbr n).1 (hbr n).2.1 ν μ η n w⟩)
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_pi_lambda _ fun t => hdiff.1 t).subtype_mk
    · exact measurable_pi_lambda _ fun n =>
        (measurable_pi_lambda _ fun t => MainTT.Lf_meas (Z₀ n) (hbr n).1 ν μ η n t).subtype_mk
  -- decay
  have hdecP : ∀ T : ℝ≥0, 0 < T → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ∃ t : ℝ≥0, t ≤ T ∧
        ε < |Y n t w - Y n 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|}) atTop (𝓝 0) := by
    intro T _ ε hε
    refine (MainTT.tendsto_measure_zero P₀ (fun n => {w | ∃ t : ℝ≥0, t ≤ T ∧
        ε < |twoTypeMode μ n (Z₀ n) t w - twoTypeMode μ n (Z₀ n) 0 w *
          Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|})
      (fun n => MainTT.meas_exists_lt _ (MainTT.dec_meas (Z₀ n) (hbr n).1 μ n η)
        (fun w => MainTT.dec_rc (Z₀ n) (hbr n).2.1 μ n η w) T ε) ?_).congr
      (fun n => ((hK3 n).2.1 T ε).symm)
    filter_upwards [hdecay] with w hw
    filter_upwards [hw T ε hε] with n hn
    rintro ⟨t, ht, hlt⟩
    exact absurd (hn t ht) (not_lt.2 hlt.le)
  refine ⟨Measure.map Φ P₀, Measure.isProbabilityMeasure_map hΦ.aemeasurable,
    ?_, ?_, ?_, ?_, hdecP, ?_, ?_⟩
  · -- marginals
    intro n
    rw [Measure.map_map (show Measurable (fun q : MainTT.CP × (ℕ → MainTT.DP) => (q.2 n).val) from
      measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_snd)) hΦ]
    exact (hK3 n).1.symm
  · -- diffusion law
    refine ⟨fun t => MainTT.meas_ev1 t, fun q => q.1.2, ?_, ?_⟩
    · rw [Measure.map_map (MainTT.meas_ev1 0) hΦ]
      exact hdiff.2.2.1
    · intro f hf hfc s t hst k r hr h hh
      exact MainTT.integral_map_or_zero hΦ.aemeasurable _
        (hdiff.2.2.2 f hf hfc s t hst k r hr h hh)
  · -- nonnegativity
    have h1 : ∀ᵐ q ∂(Measure.map Φ P₀), q ∈ MainTT.Gnn :=
      (ae_map_iff hΦ.aemeasurable MainTT.Gnn_meas).2
        (hnonneg.mono fun w hw => Set.mem_iInter.2 fun q => hw _)
    exact h1.mono fun q hq => MainTT.Gnn_sub q hq
  · -- convergence
    have h1 : ∀ᵐ q ∂(Measure.map Φ P₀), q ∈ MainTT.Gcv := by
      refine (ae_map_iff hΦ.aemeasurable MainTT.Gcv_meas).2 (hconv.mono fun w hw => ?_)
      refine Set.mem_iInter.2 fun N => Set.mem_iInter.2 fun k => Set.mem_iUnion.2 ?_
      obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hw N (1 / (k + 1)) Nat.one_div_pos_of_nat)
      exact ⟨n0, Set.mem_iInter.2 fun n => Set.mem_iInter.2 fun hn t ht =>
        (hn0 n hn t ht).le⟩
    exact h1.mono fun q hq => MainTT.Gcv_sub q hq
  · -- integrated drift
    intro t₁ t₂ ht₁ ht₁₂ f
    have hg : Measurable (fun q : MainTT.CP × (ℕ → MainTT.DP) =>
        f (q.1.val t₂ 1 - q.1.val t₁ 1)) :=
      f.continuous.measurable.comp (((MainTT.cont_coord 1).measurable.comp
        (MainTT.meas_ev1 t₂)).sub ((MainTT.cont_coord 1).measurable.comp (MainTT.meas_ev1 t₁)))
    rw [integral_map hΦ.aemeasurable hg.aestronglyMeasurable]
    refine Tendsto.congr (fun n => ((hK3 n).2.2 t₁ t₂ f).symm) ?_
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp
        (MainTT.J_meas (Z₀ n) (hbr n).1 μ n _ _ _)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun w => f.norm_coe_le_norm _) ?_
    filter_upwards [hconv, hdecay] with w hw1 hw2
    exact (f.continuous.tendsto _).comp (MainTT.drift_lim Z₀ (fun n => (hbr n).1)
      (fun n => (hbr n).2.1) ν μ η hη V w (|μ 0| * z 0 + |μ 1| * z 1)
      (fun n => by rw [MainTT.tm_eq, mul_zero]; exact MainTT.Y0_bound μ z n _ (hinit₀ n w))
      hw1 hw2 t₁ t₂ ht₁ (ht₁.trans ht₁₂))
  · -- reconstruction
    intro T hT ε hε
    have hd : d ≠ 0 := by
      intro h
      have h2 : ν 0 * (μ 0 * μ 1) < 0 := mul_neg_of_pos_of_neg (hνpos 0) hμsign
      have h3 : 0 ≤ μ 0 ^ 2 * ν 1 := by have := hνpos 1; positivity
      have h4 : ν 0 * μ 1 - μ 0 * ν 1 = 0 := h
      have h5 : ν 0 * (μ 0 * μ 1) = μ 0 ^ 2 * ν 1 := by linear_combination μ 0 * h4
      linarith
    have hd' : 0 < |d| := abs_pos.2 hd
    have hε' : 0 < ε * |d| / ν 1 := by have := hνpos 1; positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hdecP T hT _ hε')
      (fun _ => zero_le) (fun n => measure_mono ?_)
    rintro w ⟨t, ht, hlt⟩
    refine ⟨t, ht, ?_⟩
    have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have key : ((Z n ((n + 1 : ℕ) * t) w).1 : ℝ) / (n + 1 : ℕ) -
        (μ 1 * X n t w - ν 1 * Y n 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))) / d =
        -(ν 1 / d) * (Y n t w - Y n 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))) := by
      exact MainTT.recon_alg _ _ _ _ _ _ _ _ _ _ hN hd rfl
    rw [key, abs_mul, abs_neg, abs_div, abs_of_pos (hνpos 1)] at hlt
    rw [div_lt_iff₀ (hνpos 1)]
    have := mul_lt_mul_of_pos_right hlt hd'
    calc ε * |d| < ν 1 / |d| * |Y n t w - Y n 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))| * |d| :=
          this
      _ = |Y n t w - Y n 0 w * Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))| * ν 1 := by
          field_simp
