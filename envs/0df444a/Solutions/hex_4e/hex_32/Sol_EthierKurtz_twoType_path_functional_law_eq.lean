-- Prove2me | solution 1 for EthierKurtz.twoType_path_functional_law_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T11:44:01.065394+00:00
-- url     : https://prove2.me/submissions/0f734b7f-39cf-471f-a9ce-e97e29e176f3

import Mathlib
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_74.hex_b8.Def_EthierKurtz_twoTypeMode

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff

namespace K3TwoType

open EthierKurtz

/-- Equality of laws of pointwise limits of finite-coordinate functionals. -/
theorem key {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℝ≥0 → Ω → ℕ × ℕ) (Z' : ℝ≥0 → Ω' → ℕ × ℕ)
    (hZ : ∀ t, Measurable (Z t)) (hZ' : ∀ t, Measurable (Z' t))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      Measure.map (fun w i => Z (t i) w) P = Measure.map (fun w i => Z' (t i) w) P')
    (S : ℕ → Finset ℝ≥0) (G : ℕ → (ℝ≥0 → ℕ × ℕ) → E)
    (hG : ∀ k x y, (∀ t ∈ S k, x t = y t) → G k x = G k y)
    (A : Ω → E) (A' : Ω' → E)
    (hA : ∀ w, Tendsto (fun k => G k (fun t => Z t w)) atTop (𝓝 (A w)))
    (hA' : ∀ w, Tendsto (fun k => G k (fun t => Z' t w)) atTop (𝓝 (A' w))) :
    Measurable A ∧ Measurable A' ∧ Measure.map A P = Measure.map A' P' := by
  classical
  -- finite-dimensional laws indexed by finsets
  have hfin : ∀ S : Finset ℝ≥0, Measure.map (fun w (i : S) => Z i w) P =
      Measure.map (fun w (i : S) => Z' i w) P' := by
    intro S
    let e := S.equivFin
    have hg : Measurable (fun (y : Fin S.card → ℕ × ℕ) (i : S) => y (e i)) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have h1 : (fun w (i : S) => Z i w) =
        (fun (y : Fin S.card → ℕ × ℕ) (i : S) => y (e i)) ∘
          (fun w j => Z (e.symm j : ℝ≥0) w) := by
      funext w i; simp
    have h2 : (fun w (i : S) => Z' i w) =
        (fun (y : Fin S.card → ℕ × ℕ) (i : S) => y (e i)) ∘
          (fun w j => Z' (e.symm j : ℝ≥0) w) := by
      funext w i; simp
    rw [h1, h2, ← Measure.map_map hg (measurable_pi_lambda _ (fun j => hZ _)),
      ← Measure.map_map hg (measurable_pi_lambda _ (fun j => hZ' _)), hfdd]
  let Φ : ∀ k, (S k → ℕ × ℕ) → E := fun k y =>
    G k (fun t => if h : t ∈ S k then y ⟨t, h⟩ else 0)
  have hΦ : ∀ k, Measurable (Φ k) := fun k => measurable_of_countable _
  have hAk : ∀ k, (fun w => G k (fun t => Z t w)) = Φ k ∘ (fun w (i : S k) => Z i w) := by
    intro k; funext w
    exact hG k _ _ (fun t ht => by simp [ht])
  have hAk' : ∀ k, (fun w => G k (fun t => Z' t w)) = Φ k ∘ (fun w (i : S k) => Z' i w) := by
    intro k; funext w
    exact hG k _ _ (fun t ht => by simp [ht])
  have hAkm : ∀ k, Measurable (fun w => G k (fun t => Z t w)) := fun k => by
    rw [hAk]; exact (hΦ k).comp (measurable_pi_lambda _ (fun i => hZ _))
  have hAkm' : ∀ k, Measurable (fun w => G k (fun t => Z' t w)) := fun k => by
    rw [hAk']; exact (hΦ k).comp (measurable_pi_lambda _ (fun i => hZ' _))
  have hAm : Measurable A := measurable_of_tendsto_metrizable hAkm (tendsto_pi_nhds.2 hA)
  have hAm' : Measurable A' := measurable_of_tendsto_metrizable hAkm' (tendsto_pi_nhds.2 hA')
  have hmapk : ∀ k, Measure.map (fun w => G k (fun t => Z t w)) P =
      Measure.map (fun w => G k (fun t => Z' t w)) P' := by
    intro k
    rw [hAk, hAk', ← Measure.map_map (hΦ k) (measurable_pi_lambda _ (fun i => hZ _)),
      ← Measure.map_map (hΦ k) (measurable_pi_lambda _ (fun i => hZ' _)), hfin]
  refine ⟨hAm, hAm', ?_⟩
  have : IsProbabilityMeasure (Measure.map A P) := Measure.isProbabilityMeasure_map hAm.aemeasurable
  have : IsProbabilityMeasure (Measure.map A' P') := Measure.isProbabilityMeasure_map hAm'.aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hAm.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hAm'.aemeasurable f.continuous.aestronglyMeasurable]
  have T1 : Tendsto (fun k => ∫ w, f (G k (fun t => Z t w)) ∂P) atTop (𝓝 (∫ w, f (A w) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => (f.continuous.measurable.comp (hAkm k)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun w => f.norm_coe_le_norm _)
      (ae_of_all _ fun w => (f.continuous.tendsto _).comp (hA w))
  have T2 : Tendsto (fun k => ∫ w, f (G k (fun t => Z' t w)) ∂P') atTop
      (𝓝 (∫ w, f (A' w) ∂P')) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => (f.continuous.measurable.comp (hAkm' k)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun w => f.norm_coe_le_norm _)
      (ae_of_all _ fun w => (f.continuous.tendsto _).comp (hA' w))
  have heq : ∀ k, ∫ w, f (G k (fun t => Z t w)) ∂P = ∫ w, f (G k (fun t => Z' t w)) ∂P' := by
    intro k
    rw [← integral_map (hAkm k).aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_map (hAkm' k).aemeasurable f.continuous.aestronglyMeasurable, hmapk]
  simp_rw [heq] at T1
  exact tendsto_nhds_unique T1 T2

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


noncomputable def phi (v : Fin 2 → ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  (v 0 * p.1 + v 1 * p.2) / (n + 1 : ℕ)

lemma tm_eq {Ω : Type*} (v : Fin 2 → ℝ) (n : ℕ) (Z : ℝ≥0 → Ω → ℕ × ℕ) (t : ℝ≥0) (w : Ω) :
    twoTypeMode v n Z t w = phi v n (Z ((n + 1 : ℕ) * t) w) := rfl

noncomputable def r (k : ℕ) (s : ℝ) : ℝ≥0 := (⌈(2 : ℝ≥0) ^ k * s.toNNReal⌉₊ : ℝ≥0) / 2 ^ k

lemma tendsto_div_pow (c : ℝ≥0) : Tendsto (fun j : ℕ => c / 2 ^ j) atTop (𝓝 0) := by
  have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)).const_mul c
  simpa [div_eq_mul_inv, inv_pow] using this

lemma r_ge (k : ℕ) (s : ℝ) : s.toNNReal ≤ r k s := by
  unfold r
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact Nat.le_ceil _

lemma r_lt (k : ℕ) (s : ℝ) : r k s < s.toNNReal + 1 / 2 ^ k := by
  unfold r
  have hq : (0 : ℝ≥0) < 2 ^ k := by positivity
  rw [div_lt_iff₀ hq, add_mul, one_div, inv_mul_cancel₀ hq.ne', mul_comm]
  exact Nat.ceil_lt_add_one (zero_le)

lemma r_tendsto (s : ℝ) : Tendsto (fun k => r k s) atTop (𝓝[≥] s.toNNReal) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => r_ge k s⟩
  have h := (tendsto_div_pow 1).const_add s.toNNReal
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => r_ge k s) (fun k => (r_lt k s).le)

lemma r_le (k : ℕ) (s : ℝ) : r k s ≤ s.toNNReal + 1 := by
  refine (r_lt k s).le.trans (add_le_add le_rfl ?_)
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

lemma r_meas (k : ℕ) : Measurable (r k) := by
  unfold r
  exact ((measurable_of_countable _).comp
    (Nat.measurable_ceil.comp (measurable_const.mul measurable_real_toNNReal))).div_const _

noncomputable def grid (n k : ℕ) (B : ℝ≥0) : Finset ℝ≥0 :=
  (Finset.range (⌈(2 : ℝ≥0) ^ k * B⌉₊ + 1)).image (fun (j : ℕ) => ((n + 1 : ℕ) : ℝ≥0) * ((j : ℝ≥0) / 2 ^ k))

lemma mem_grid (n k : ℕ) (B : ℝ≥0) (s : ℝ) (hs : s ≤ B) :
    ((n + 1 : ℕ) : ℝ≥0) * r k s ∈ grid n k B := by
  unfold grid r
  refine Finset.mem_image.2 ⟨_, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_mono ?_)), rfl⟩
  exact mul_le_mul_of_nonneg_left (Real.toNNReal_le_iff_le_coe.2 hs) zero_le

lemma integral_congr_grid (v : Fin 2 → ℝ) (n k : ℕ) (c : ℝ) (a b B : ℝ≥0) (ha : a ≤ B)
    (hb : b ≤ B) (S : Finset ℝ≥0) (hS : grid n k B ⊆ S) (x y : ℝ≥0 → ℕ × ℕ)
    (hxy : ∀ t ∈ S, x t = y t) :
    ∫ s in (a : ℝ)..(b : ℝ), c * phi v n (x ((n + 1 : ℕ) * r k s)) =
      ∫ s in (a : ℝ)..(b : ℝ), c * phi v n (y ((n + 1 : ℕ) * r k s)) := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hsB : s ≤ B := by
    have := (Set.mem_uIcc.1 hs)
    rcases this with h | h
    · exact h.2.trans (by exact_mod_cast hb)
    · exact h.2.trans (by exact_mod_cast ha)
  simp only [hxy _ (hS (mem_grid n k B s hsB))]

lemma integral_tendsto {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (hZc : HasCadlagPaths Z)
    (v : Fin 2 → ℝ) (n : ℕ) (c : ℝ) (a b : ℝ≥0) (w : Ω) :
    Tendsto (fun k => ∫ s in (a : ℝ)..(b : ℝ), c * phi v n (Z ((n + 1 : ℕ) * r k s) w)) atTop
      (𝓝 (∫ s in (a : ℝ)..(b : ℝ), c * twoTypeMode v n Z s.toNNReal w)) := by
  obtain ⟨C, hC⟩ := bound_Icc Z hZc w (((n + 1 : ℕ) : ℝ≥0) * (max a b + 1))
    (fun q => c * phi v n q)
  have hpath : Measurable (fun u => Z u w) := hZm.comp (measurable_id.prodMk measurable_const)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun k => ?_) (Eventually.of_forall fun k => ae_of_all _ fun s hs => ?_)
    intervalIntegrable_const (ae_of_all _ fun s hs => ?_)
  · exact (measurable_const.mul ((measurable_of_countable (phi v n)).comp
      (hpath.comp (measurable_const.mul (r_meas k))))).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    apply hC
    apply mul_le_mul_of_nonneg_left _ zero_le
    refine (r_le k s).trans (add_le_add ?_ le_rfl)
    have h1 : s ≤ max (a : ℝ) b := (Set.mem_uIoc.1 hs).elim (fun h => h.2.trans (le_max_right _ _))
      (fun h => h.2.trans (le_max_left _ _))
    rw [Real.toNNReal_le_iff_le_coe]
    exact_mod_cast h1
  · have h1 : Tendsto (fun k => ((n + 1 : ℕ) : ℝ≥0) * r k s) atTop
        (𝓝[≥] (((n + 1 : ℕ) : ℝ≥0) * s.toNNReal)) :=
      tendsto_nhdsWithin_iff.2 ⟨(tendsto_nhdsWithin_iff.1 (r_tendsto s)).1.const_mul _,
        Eventually.of_forall fun k => mul_le_mul_of_nonneg_left (r_ge k s) zero_le⟩
    have h2 := ((hZc w).1 _).tendsto.comp h1
    exact ((continuous_of_discreteTopology (f := fun q => c * phi v n q)).tendsto _).comp h2


lemma meas_section {Ω : Type*} [MeasurableSpace Ω] (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2)) (t : ℝ≥0) : Measurable (Z t) :=
  hZm.comp (measurable_const.prodMk measurable_id)

lemma part_c {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℝ≥0 → Ω → ℕ × ℕ) (Z' : ℝ≥0 → Ω' → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2))
    (hZ'm : Measurable (fun p : ℝ≥0 × Ω' => Z' p.1 p.2))
    (hZc : HasCadlagPaths Z) (hZ'c : HasCadlagPaths Z')
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      Measure.map (fun w i => Z (t i) w) P = Measure.map (fun w i => Z' (t i) w) P')
    (μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) (t₁ t₂ : ℝ≥0) (f : BoundedContinuousFunction ℝ ℝ) :
      ∫ w, f (∫ s in (t₁ : ℝ)..(t₂ : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w) ∂P =
      ∫ w, f (∫ s in (t₁ : ℝ)..(t₂ : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z' s.toNNReal w) ∂P' := by
  obtain ⟨hAm, hAm', hmap⟩ := key P P' Z Z' (meas_section Z hZm) (meas_section Z' hZ'm) hfdd
    (fun k => grid n k (max t₁ t₂))
    (fun k x => ∫ s in (t₁ : ℝ)..(t₂ : ℝ), ((n + 1 : ℕ) * η : ℝ) * phi μ n (x ((n + 1 : ℕ) * r k s)))
    (fun k x y hxy => integral_congr_grid μ n k _ t₁ t₂ _ (le_max_left _ _) (le_max_right _ _) _
      subset_rfl x y hxy)
    (fun w => ∫ s in (t₁ : ℝ)..(t₂ : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w)
    (fun w => ∫ s in (t₁ : ℝ)..(t₂ : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z' s.toNNReal w)
    (fun w => integral_tendsto Z hZm hZc μ n _ t₁ t₂ w)
    (fun w => integral_tendsto Z' hZ'm hZ'c μ n _ t₁ t₂ w)
  rw [← integral_map hAm.aemeasurable f.continuous.aestronglyMeasurable, hmap,
    integral_map hAm'.aemeasurable f.continuous.aestronglyMeasurable]

/-- the deviation event at time `t` for a path `x` -/
def ev (μ : Fin 2 → ℝ) (n : ℕ) (η ε : ℝ) (x : ℝ≥0 → ℕ × ℕ) (t : ℝ≥0) : Prop :=
  ε < |phi μ n (x ((n + 1 : ℕ) * t)) - phi μ n (x ((n + 1 : ℕ) * 0)) *
    Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|

lemma ev_grid (μ : Fin 2 → ℝ) (n : ℕ) (η ε : ℝ) (x : ℝ≥0 → ℕ × ℕ)
    (hx : ∀ u, ∀ᶠ s in 𝓝[≥] u, x s = x u) (T t : ℝ≥0) (htT : t ≤ T) (ht : ev μ n η ε x t) :
    ∃ j : ℕ, ∃ i : ℕ, i ≤ 2 ^ j ∧ ev μ n η ε x (T * i / 2 ^ j) := by
  rcases eq_or_lt_of_le htT with rfl | hlt
  · exact ⟨0, 1, by simp, by simpa using ht⟩
  have hT : 0 < T := lt_of_le_of_lt zero_le hlt
  have hev : ∀ᶠ s in 𝓝[≥] t, ev μ n η ε x s := by
    have h1 : Tendsto (fun s => ((n + 1 : ℕ) : ℝ≥0) * s) (𝓝[≥] t)
        (𝓝[≥] (((n + 1 : ℕ) : ℝ≥0) * t)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto t).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs =>
          Set.mem_Ici.2 (mul_le_mul_of_nonneg_left (Set.mem_Ici.1 hs) zero_le)⟩
    have h2 : ∀ᶠ s in 𝓝[≥] t, x ((n + 1 : ℕ) * s) = x ((n + 1 : ℕ) * t) := h1.eventually (hx _)
    have h4 : Tendsto (fun s : ℝ≥0 => phi μ n (x ((n + 1 : ℕ) * s))) (𝓝[≥] t)
        (𝓝 (phi μ n (x ((n + 1 : ℕ) * t)))) :=
      tendsto_const_nhds.congr' (h2.mono fun s hs => by simp only [hs])
    have h5 : Continuous (fun s : ℝ≥0 => phi μ n (x ((n + 1 : ℕ) * 0)) *
        Real.exp (-(n + 1 : ℕ) * η * (s : ℝ))) := by fun_prop
    exact (h4.sub ((h5.tendsto t).mono_left nhdsWithin_le_nhds)).abs.eventually_const_lt ht
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hm : t < min u T := lt_min hu hlt
  obtain ⟨j, hj⟩ := (((tendsto_div_pow T).const_add t).eventually_lt_const
    (by rwa [add_zero])).exists
  have hq : (0 : ℝ≥0) < 2 ^ j := by positivity
  have h_le : t ≤ T * (⌈t * 2 ^ j / T⌉₊ : ℝ≥0) / 2 ^ j := by
    rw [le_div_iff₀ hq]
    have := Nat.le_ceil (t * 2 ^ j / T)
    rw [div_le_iff₀ hT] at this
    rw [mul_comm T]; exact this
  have h_lt : T * (⌈t * 2 ^ j / T⌉₊ : ℝ≥0) / 2 ^ j < t + T / 2 ^ j := by
    have := Nat.ceil_lt_add_one (zero_le (a := t * 2 ^ j / T))
    rw [div_lt_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne']
    have h2 := mul_lt_mul_of_pos_left this hT
    rw [mul_add, mul_one, mul_div_cancel₀ _ hT.ne'] at h2
    exact h2
  refine ⟨j, ⌈t * 2 ^ j / T⌉₊, ?_, hsub ⟨h_le, (h_lt.trans hj).trans_le (min_le_left _ _)⟩⟩
  have h := (h_lt.trans hj).trans_le (min_le_right _ _)
  rw [div_lt_iff₀ hq, mul_lt_mul_iff_right₀ hT] at h
  exact_mod_cast h.le

lemma grid_pt_le (T : ℝ≥0) (i j : ℕ) (hi : i ≤ 2 ^ j) : T * i / 2 ^ j ≤ T := by
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) zero_le

lemma part_b {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℝ≥0 → Ω → ℕ × ℕ) (Z' : ℝ≥0 → Ω' → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2))
    (hZ'm : Measurable (fun p : ℝ≥0 × Ω' => Z' p.1 p.2))
    (hZc : HasCadlagPaths Z) (hZ'c : HasCadlagPaths Z')
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      Measure.map (fun w i => Z (t i) w) P = Measure.map (fun w i => Z' (t i) w) P')
    (μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) (T : ℝ≥0) (ε : ℝ) :
    P {w | ∃ t : ℝ≥0, t ≤ T ∧
        ε < |twoTypeMode μ n Z t w - twoTypeMode μ n Z 0 w *
          Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|} =
      P' {w | ∃ t : ℝ≥0, t ≤ T ∧
        ε < |twoTypeMode μ n Z' t w - twoTypeMode μ n Z' 0 w *
          Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|} := by
  classical
  let G : ℕ → (ℝ≥0 → ℕ × ℕ) → ℝ := fun j x =>
    if ∃ i ∈ Finset.range (2 ^ j + 1), ev μ n η ε x (T * i / 2 ^ j) then 1 else 0
  let S : ℕ → Finset ℝ≥0 := fun j =>
    (Finset.range (2 ^ j + 1)).image (fun (i : ℕ) => ((n + 1 : ℕ) : ℝ≥0) * (T * i / 2 ^ j))
  have hG : ∀ j x y, (∀ t ∈ S j, x t = y t) → G j x = G j y := by
    intro j x y hxy
    have h0 : x ((n + 1 : ℕ) * 0) = y ((n + 1 : ℕ) * 0) :=
      hxy _ (Finset.mem_image.2 ⟨0, by simp, by simp⟩)
    have h : (∃ i ∈ Finset.range (2 ^ j + 1), ev μ n η ε x (T * i / 2 ^ j)) ↔
        (∃ i ∈ Finset.range (2 ^ j + 1), ev μ n η ε y (T * i / 2 ^ j)) :=
      exists_congr fun i => and_congr_right fun hi => by
        unfold ev; rw [hxy _ (Finset.mem_image_of_mem _ hi), h0]
    exact if_congr h rfl rfl
  have hconv : ∀ x : ℝ≥0 → ℕ × ℕ, (∀ u, ∀ᶠ s in 𝓝[≥] u, x s = x u) →
      Tendsto (fun j => G j x) atTop
        (𝓝 (if ∃ t : ℝ≥0, t ≤ T ∧ ev μ n η ε x t then 1 else 0)) := by
    intro x hx
    by_cases hE : ∃ t : ℝ≥0, t ≤ T ∧ ev μ n η ε x t
    · rw [if_pos hE]
      obtain ⟨t, htT, ht⟩ := hE
      obtain ⟨j0, i0, hi0, hev⟩ := ev_grid μ n η ε x hx T t htT ht
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨j0, fun j hj => ?_⟩)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      refine (if_pos ⟨i0 * 2 ^ d, Finset.mem_range.2 (Nat.lt_succ_of_le ?_), ?_⟩).symm
      · rw [pow_add]; exact Nat.mul_le_mul_right _ hi0
      · have e : T * ((i0 * 2 ^ d : ℕ) : ℝ≥0) / 2 ^ (j0 + d) = T * i0 / 2 ^ j0 := by
          push_cast; rw [pow_add]; field_simp
        rw [e]; exact hev
    · rw [if_neg hE]
      refine tendsto_const_nhds.congr fun j => (if_neg ?_).symm
      rintro ⟨i, hi, hev⟩
      exact hE ⟨_, grid_pt_le T i j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), hev⟩
  obtain ⟨hAm, hAm', hmap⟩ := key P P' Z Z' (meas_section Z hZm) (meas_section Z' hZ'm) hfdd S G hG
    (fun w => if ∃ t : ℝ≥0, t ≤ T ∧ ev μ n η ε (fun s => Z s w) t then (1 : ℝ) else 0)
    (fun w => if ∃ t : ℝ≥0, t ≤ T ∧ ev μ n η ε (fun s => Z' s w) t then (1 : ℝ) else 0)
    (fun w => hconv _ (fun u => eventually_eq_right Z hZc w u))
    (fun w => hconv _ (fun u => eventually_eq_right Z' hZ'c w u))
  have e1 := Measure.map_apply (μ := P) hAm (measurableSet_singleton (1 : ℝ))
  have e2 := Measure.map_apply (μ := P') hAm' (measurableSet_singleton (1 : ℝ))
  rw [hmap, e2] at e1
  convert e1.symm using 2 <;> ext w <;> simp [ev, tm_eq]


noncomputable def Lf {Ω : Type*} (ν μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) (Z : ℝ≥0 → Ω → ℕ × ℕ)
    (t : ℝ≥0) (w : Ω) : EuclideanSpace ℝ (Fin 2) :=
  twoTypeMode ν n Z t w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (twoTypeMode μ n Z t w +
      ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

lemma part_a_fin {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℝ≥0 → Ω → ℕ × ℕ) (Z' : ℝ≥0 → Ω' → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2))
    (hZ'm : Measurable (fun p : ℝ≥0 × Ω' => Z' p.1 p.2))
    (hZc : HasCadlagPaths Z) (hZ'c : HasCadlagPaths Z')
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      Measure.map (fun w i => Z (t i) w) P = Measure.map (fun w i => Z' (t i) w) P')
    (ν μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) (I : Finset ℝ≥0) :
    Measurable (fun w => I.restrict (fun t => Lf ν μ η n Z t w)) ∧
    Measurable (fun w => I.restrict (fun t => Lf ν μ η n Z' t w)) ∧
    Measure.map (fun w => I.restrict (fun t => Lf ν μ η n Z t w)) P =
      Measure.map (fun w => I.restrict (fun t => Lf ν μ η n Z' t w)) P' := by
  set c : ℝ := ((n + 1 : ℕ) : ℝ) * η with hc
  let B : ℝ≥0 := I.sup id
  let S : ℕ → Finset ℝ≥0 := fun k => grid n k B ∪ I.image (fun t => ((n + 1 : ℕ) : ℝ≥0) * t)
  let G : ℕ → (ℝ≥0 → ℕ × ℕ) → (I → EuclideanSpace ℝ (Fin 2)) := fun k x i =>
    phi ν n (x ((n + 1 : ℕ) * i)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (phi μ n (x ((n + 1 : ℕ) * i)) +
        ∫ s in (0 : ℝ)..((i : ℝ≥0) : ℝ), c * phi μ n (x ((n + 1 : ℕ) * r k s))) •
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hG : ∀ k x y, (∀ t ∈ S k, x t = y t) → G k x = G k y := by
    intro k x y hxy
    funext i
    have hi : x ((n + 1 : ℕ) * i) = y ((n + 1 : ℕ) * i) :=
      hxy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.2))
    have hint := integral_congr_grid μ n k c 0 i B zero_le (Finset.le_sup (f := id) i.2) (S k)
      Finset.subset_union_left x y hxy
    rw [NNReal.coe_zero] at hint
    simp only [G, hi, hint]
  have hconv : ∀ w, Tendsto (fun k => G k (fun t => Z t w)) atTop
        (𝓝 (I.restrict (fun t => Lf ν μ η n Z t w))) := by
    intro w
    refine tendsto_pi_nhds.2 fun i => ?_
    have h := integral_tendsto Z hZm hZc μ n c 0 i w
    rw [NNReal.coe_zero] at h
    exact tendsto_const_nhds.add ((tendsto_const_nhds.add h).smul_const _)
  have hconv' : ∀ w, Tendsto (fun k => G k (fun t => Z' t w)) atTop
        (𝓝 (I.restrict (fun t => Lf ν μ η n Z' t w))) := by
    intro w
    refine tendsto_pi_nhds.2 fun i => ?_
    have h := integral_tendsto Z' hZ'm hZ'c μ n c 0 i w
    rw [NNReal.coe_zero] at h
    exact tendsto_const_nhds.add ((tendsto_const_nhds.add h).smul_const _)
  exact key P P' Z Z' (meas_section Z hZm) (meas_section Z' hZ'm) hfdd S G hG _ _
    hconv hconv'

lemma part_a {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℝ≥0 → Ω → ℕ × ℕ) (Z' : ℝ≥0 → Ω' → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2))
    (hZ'm : Measurable (fun p : ℝ≥0 × Ω' => Z' p.1 p.2))
    (hZc : HasCadlagPaths Z) (hZ'c : HasCadlagPaths Z')
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      Measure.map (fun w i => Z (t i) w) P = Measure.map (fun w i => Z' (t i) w) P')
    (ν μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) :
    Measure.map (fun w t => Lf ν μ η n Z t w) P = Measure.map (fun w t => Lf ν μ η n Z' t w) P' := by
  have H := part_a_fin P P' Z Z' hZm hZ'm hZc hZ'c hfdd ν μ η n
  have hpm : Measurable (fun w t => Lf ν μ η n Z t w) := measurable_pi_lambda _ fun t =>
    (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℝ≥0))).comp (H {t}).1
  have hpm' : Measurable (fun w t => Lf ν μ η n Z' t w) := measurable_pi_lambda _ fun t =>
    (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℝ≥0))).comp (H {t}).2.1
  have h1 := isProjectiveLimit_map (X := fun t w => Lf ν μ η n Z t w) (P := P) hpm.aemeasurable
  have h2 := isProjectiveLimit_map (X := fun t w => Lf ν μ η n Z' t w) (P := P') hpm'.aemeasurable
  have e : (fun I : Finset ℝ≥0 => P.map (fun w => I.restrict (fun t => Lf ν μ η n Z t w))) =
      (fun I => P'.map (fun w => I.restrict (fun t => Lf ν μ η n Z' t w))) :=
    funext fun I => (H I).2.2
  rw [e] at h1
  exact h1.unique h2

end K3TwoType

open EthierKurtz

theorem solution
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℝ≥0 → Ω → ℕ × ℕ) (Z' : ℝ≥0 → Ω' → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2))
    (hZ'm : Measurable (fun p : ℝ≥0 × Ω' => Z' p.1 p.2))
    (hZc : HasCadlagPaths Z) (hZ'c : HasCadlagPaths Z')
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      Measure.map (fun w i => Z (t i) w) P = Measure.map (fun w i => Z' (t i) w) P')
    (ν μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) :
    let L := fun (Z : ℝ≥0 → Ω → ℕ × ℕ) (t : ℝ≥0) (w : Ω) =>
      twoTypeMode ν n Z t w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (twoTypeMode μ n Z t w +
        ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let L' := fun (Z : ℝ≥0 → Ω' → ℕ × ℕ) (t : ℝ≥0) (w : Ω') =>
      twoTypeMode ν n Z t w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (twoTypeMode μ n Z t w +
        ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    Measure.map (fun w t => L Z t w) P = Measure.map (fun w t => L' Z' t w) P' ∧
    (∀ (T : ℝ≥0) (ε : ℝ), P {w | ∃ t : ℝ≥0, t ≤ T ∧
        ε < |twoTypeMode μ n Z t w - twoTypeMode μ n Z 0 w *
          Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|} =
      P' {w | ∃ t : ℝ≥0, t ≤ T ∧
        ε < |twoTypeMode μ n Z' t w - twoTypeMode μ n Z' 0 w *
          Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|}) ∧
    (∀ (t₁ t₂ : ℝ≥0) (f : BoundedContinuousFunction ℝ ℝ),
      ∫ w, f (∫ s in (t₁ : ℝ)..(t₂ : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w) ∂P =
      ∫ w, f (∫ s in (t₁ : ℝ)..(t₂ : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z' s.toNNReal w) ∂P') := by
  intro L L'
  exact ⟨K3TwoType.part_a P P' Z Z' hZm hZ'm hZc hZ'c hfdd ν μ η n,
    fun T ε => K3TwoType.part_b P P' Z Z' hZm hZ'm hZc hZ'c hfdd μ η n T ε,
    fun t₁ t₂ f => K3TwoType.part_c P P' Z Z' hZm hZ'm hZc hZ'c hfdd μ η n t₁ t₂ f⟩
