-- Prove2me | solution 1 for LevyStochCalc.ImportAudit.uniformIntegrable_of_countable_false
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:11:43.581156+00:00
-- url     : https://prove2.me/submissions/d6d14c31-bf29-4074-83ee-f28c2516490e

import Definitions.hex_3c.hex_0d.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F002
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory.SimpleProcess

universe u v

theorem solution : ¬ (∀ {ι : Type u} {Ω : Type v} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
    {X : ι → Ω → ℝ} [OrderBot ι] {T : Set ι} {t : ι}
    [IsFiniteMeasure μ] (hX : IsRealQuasimartingale 𝓕 X μ)
    (hT : T.Countable), UniformIntegrable (fun s : (T ∩ Set.Iic t : Set ι) ↦ X s) 1 μ) := by
  classical
  intro H
  let I := ULift.{u} (WithTop ℕ)
  let O := ULift.{v} ℕ
  let : MeasurableSpace O := ⊤
  let p : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have hp0 : p ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [p] at this
  have hp1 : p ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num [p] at this
  let P : Measure ℕ := geometricMeasure p
  let : IsProbabilityMeasure P := isProbabilityMeasure_geometricMeasure
  let μ : Measure O := P.map ULift.up
  have hup : Measurable (ULift.up : ℕ → O) := measurable_of_countable _
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P ULift.up
  let A (i : I) : Set O := {ω | i.down ≤ (ω.down : WithTop ℕ)}
  have hA (i : I) : MeasurableSet (A i) := by trivial
  have hmono : Antitone A := fun i j hij ω hω => le_trans hij hω
  have htop : A (⊤ : I) = ∅ := by
    ext ω
    change ((⊤ : WithTop ℕ) ≤ (ω.down : WithTop ℕ)) ↔ False
    simp
  have hpos (i : I) (hi : i ≠ ⊤) : 0 < μ.real (A i) := by
    have hd : i.down ≠ ⊤ := by intro he; apply hi; exact ULift.ext _ _ he
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hd
    have ha : (ULift.up n : O) ∈ A i := by
      change i.down ≤ (n : WithTop ℕ)
      rw [← hn]
      exact le_rfl
    have hs : MeasurableSet ({ULift.up n} : Set O) := by trivial
    have hm : μ.real ({ULift.up n} : Set O) = P.real {n} := by
      unfold μ Measure.real
      rw [Measure.map_apply hup hs]
      have he : ULift.up ⁻¹' ({ULift.up n} : Set O) = {n} := by
        ext k
        simp
      rw [he]
    have h := geometricMeasure_real_singleton_pos hp0 hp1 n
    exact h.trans_le (by rw [← hm]; exact measureReal_mono (Set.singleton_subset_iff.mpr ha) (measure_ne_top μ _))
  let g (i : I) (ω : O) := min i.down (ω.down : WithTop ℕ)
  let F : Filtration I (⊤ : MeasurableSpace O) :=
    { seq := fun i => MeasurableSpace.comap (g i) ⊤
      mono' := by
        intro i j hij s hs
        obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
        refine MeasurableSpace.measurableSet_comap.mpr ⟨(fun x => min i.down x) ⁻¹' B, trivial, ?_⟩
        ext ω
        change min i.down (min j.down (ω.down : WithTop ℕ)) ∈ B ↔
          min i.down (ω.down : WithTop ℕ) ∈ B
        rw [← min_assoc, min_eq_left (show i.down ≤ j.down from hij)]
      le' := fun _ => le_top }
  have hAF (i : I) : MeasurableSet[F i] (A i) := by
    refine MeasurableSpace.measurableSet_comap.mpr ⟨{i.down}, trivial, ?_⟩
    ext ω
    change min i.down (ω.down : WithTop ℕ) = i.down ↔ i.down ≤ (ω.down : WithTop ℕ)
    exact min_eq_left_iff
  let X (i : I) : O → ℝ := (A i).indicator (fun _ => (μ.real (A i))⁻¹)
  have hX (i : I) : Integrable (X i) μ := (integrable_const _).indicator (hA i)
  have hXm (i : I) : Measurable[F i] (X i) :=
    measurable_const.indicator (hAF i)
  have hsat (i : I) (s : Set O) (hs : MeasurableSet[F i] s) :
      A i ⊆ s ∨ Disjoint s (A i) := by
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    by_cases h : i.down ∈ B
    · left
      intro ω hω
      change min i.down (ω.down : WithTop ℕ) ∈ B
      rwa [min_eq_left hω]
    · right
      rw [Set.disjoint_left]
      intro ω hω hω'
      apply h
      change min i.down (ω.down : WithTop ℕ) ∈ B at hω
      rwa [min_eq_left hω'] at hω
  have hI (i : I) (s : Set O) (hs : MeasurableSet s) :
      ∫ ω in s, X i ω ∂μ = μ.real (s ∩ A i) * (μ.real (A i))⁻¹ := by
    rw [← integral_indicator hs]
    change (∫ ω, s.indicator ((A i).indicator (fun _ => (μ.real (A i))⁻¹)) ω ∂μ) = _
    rw [Set.indicator_indicator, integral_indicator_const]
    · rfl
    · exact hs.inter (hA i)
  have htot (i : I) : μ.real (A i) * (μ.real (A i))⁻¹ ≤ 1 := by
    by_cases h : i = ⊤
    · simp [h, htop]
    · rw [mul_inv_cancel₀ (hpos i h).ne']
  have hle (i j : I) (hij : i ≤ j) (s : Set O) (hs : MeasurableSet[F i] s) :
      ∫ ω in s, X j ω ∂μ ≤ ∫ ω in s, X i ω ∂μ := by
    have hsm : MeasurableSet s := F.le i s hs
    rw [hI i s hsm, hI j s hsm]
    rcases hsat i s hs with h | h
    · rw [Set.inter_eq_right.mpr h, Set.inter_eq_right.mpr ((hmono hij).trans h)]
      by_cases hi : i = ⊤
      · have hj : j = ⊤ := top_le_iff.mp (hi ▸ hij)
        simp [hi,hj,htop]
      · rw [mul_inv_cancel₀ (hpos i hi).ne']
        exact htot j
    · rw [Set.disjoint_iff_inter_eq_empty.mp h,
        Set.disjoint_iff_inter_eq_empty.mp (h.mono_right (hmono hij))]
      simp
  have hQ : IsRealQuasimartingale F X μ := by
    refine ⟨hXm, hX, fun t => ⟨0, fun S => ?_⟩⟩
    have hstop (i : I) (ω : O) :
        stoppedProcess X (fun _ => (t : WithTop I)) i ω = X (min i t) ω := by
      rcases le_total i t with h | h
      · rw [stoppedProcess_eq_of_le (τ := fun _ => (t : WithTop I)) (i := i) (ω := ω)
          (WithTop.coe_le_coe.2 h), min_eq_left h]
      · rw [stoppedProcess_eq_of_ge (τ := fun _ => (t : WithTop I)) (i := i) (ω := ω)
          (WithTop.coe_le_coe.2 h), min_eq_right h]
        rfl
    have hInt (b : I × I) (hb : b ∈ S.I) :
        Integrable (fun ω => (S.set b).indicator
          (fun ω => X (min b.2 t) ω - X (min b.1 t) ω) ω) μ :=
      ((hX _).sub (hX _)).indicator (F.le b.1 _ (S.measurableSet_set b hb))
    have hterm (b : I × I) (hb : b ∈ S.I) :
        (∫ ω, (S.set b).indicator
          (fun ω => X (min b.2 t) ω - X (min b.1 t) ω) ω ∂μ) ≤ 0 := by
      by_cases ht : t ≤ b.1
      · simp [min_eq_right ht, min_eq_right (ht.trans (S.le_of_mem_I b hb))]
      · have hi : b.1 ≤ t := le_of_not_ge ht
        rw [min_eq_left hi, integral_indicator (F.le b.1 _ (S.measurableSet_set b hb)),
          integral_sub (hX _).integrableOn (hX _).integrableOn]
        exact sub_nonpos.mpr (hle b.1 (min b.2 t)
          (le_min (S.le_of_mem_I b hb) hi) (S.set b) (S.measurableSet_set b hb))
    change (∫ ω, ((S.indicator (1 : ℝ) ● X) t ω) ∂μ) ≤ 0
    calc
      _ = ∫ ω, ∑ b ∈ S.I, (S.set b).indicator
            (fun ω => X (min b.2 t) ω - X (min b.1 t) ω) ω ∂μ := by
        simp only [ElementaryPredictableSet.integral_indicator_apply,
          ContinuousLinearMap.mul_apply', one_mul, hstop]
      _ = ∑ b ∈ S.I, ∫ ω, (S.set b).indicator
            (fun ω => X (min b.2 t) ω - X (min b.1 t) ω) ω ∂μ :=
        integral_finsetSum S.I hInt
      _ ≤ 0 := Finset.sum_nonpos hterm
  have hCount : (Set.univ : Set I).Countable := Set.to_countable _
  have hui := H (ι := I) (Ω := O) (𝓕 := F) (μ := μ) (X := X)
    (T := Set.univ) (t := ⊤) hQ hCount
  obtain ⟨δ,hδ,hui'⟩ := hui.unifIntegrable (ε := (1/2 : ℝ)) (by norm_num)
  let f (n : ℕ) : I := ULift.up (n : WithTop ℕ)
  have hEmpty : (⋂ n : ℕ, A (f n)) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro h
    have hh := h (ω.down+1)
    change ((ω.down+1 : ℕ) : WithTop ℕ) ≤ (ω.down : WithTop ℕ) at hh
    exact (Nat.not_succ_le_self _) (WithTop.coe_le_coe.mp hh)
  have htend : Tendsto (fun n => μ (A (f n))) atTop (𝓝 0) := by
    have H' := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => A (f n))
      (fun n => (hA _).nullMeasurableSet)
      (fun i j hij => hmono (show f i ≤ f j from WithTop.coe_le_coe.mpr hij))
      ⟨0, measure_ne_top μ _⟩
    simpa [hEmpty, Function.comp_def] using H'
  have hev : ∀ᶠ n in atTop, μ (A (f n)) < ENNReal.ofReal δ :=
    htend.eventually_lt_const (by simp [hδ])
  obtain ⟨n, hn⟩ := hev.exists
  have hnt : f n ≠ ⊤ := by
    intro he
    have hh := congrArg ULift.down he
    change (n : WithTop ℕ) = ⊤ at hh
    exact WithTop.coe_ne_top hh
  let k : (Set.univ ∩ Set.Iic (⊤ : I) : Set I) := ⟨f n, Set.mem_inter (Set.mem_univ _) (Set.mem_Iic.mpr le_top)⟩
  have hbound := hui' k (A (f n)) (hA _) hn.le
  have he : (A (f n)).indicator (X (f n)) = X (f n) := by
    ext ω
    by_cases h : ω ∈ A (f n) <;> simp [X,h]
  change eLpNorm ((A (f n)).indicator (X (f n))) 1 μ ≤ _ at hbound
  rw [he] at hbound
  change eLpNorm ((A (f n)).indicator (fun _ => (μ.real (A (f n)))⁻¹)) 1 μ ≤ _ at hbound
  rw [eLpNorm_indicator_const (hA _) (by norm_num) (by norm_num)] at hbound
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one] at hbound
  rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos (hpos _ hnt),
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _),
    ENNReal.inv_mul_cancel (by
      intro h; have := hpos _ hnt; simp [Measure.real,h] at this) (measure_ne_top μ _)] at hbound
  norm_num at hbound
