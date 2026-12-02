-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.solves24_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:02:45.938751+00:00
-- url     : https://prove2.me/submissions/930c7c6a-94d6-4e46-8d3b-f461cccc8cb7

import Mathlib
import Definitions.hex_4b.hex_09.Def_PowerOfDUniversality_Diffusion_Limit

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.Cont24D

open PowerOfDUniversality.Diffusion

/-- An everywhere right-continuous real function is Borel measurable. -/
lemma measurable_of_rightCont (g : ℝ → ℝ) (hg : ∀ s, ContinuousWithinAt g (Ici s) s) :
    Measurable g := by
  set φ : ℕ → ℝ → ℝ := fun n s => ((⌈s * 2 ^ n⌉ : ℤ) : ℝ) / 2 ^ n with hφ
  have hmeas : ∀ n, Measurable (fun s => g (φ n s)) := by
    intro n
    have h1 : Measurable (fun z : ℤ => g ((z : ℝ) / 2 ^ n)) := measurable_of_countable _
    exact h1.comp (Int.measurable_ceil.comp (measurable_id.mul_const _))
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun s => ?_)
  have hpos : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  have hge : ∀ n, s ≤ φ n s := fun n => by
    simp only [hφ]
    rw [le_div_iff₀ (hpos n)]
    exact Int.le_ceil _
  have hle : ∀ n, φ n s ≤ s + 1 / 2 ^ n := fun n => by
    simp only [hφ]
    rw [div_le_iff₀ (hpos n), add_mul, one_div, inv_mul_cancel₀ (hpos n).ne']
    exact (Int.ceil_lt_add_one _).le
  have hlim : Tendsto (fun n => φ n s) atTop (𝓝 s) := by
    have h2 : Tendsto (fun n : ℕ => s + 1 / (2 : ℝ) ^ n) atTop (𝓝 s) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      simpa [one_div, inv_pow] using this.const_add s
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hge hle
  have hlim' : Tendsto (fun n => φ n s) atTop (𝓝[Ici s] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => hge n⟩
  exact (hg s).tendsto.comp hlim'

/-- A function right-continuous on `[0, ∞)` is a.e.-strongly measurable on `[0, T]`. -/
lemma aesm_of_rightCont (f : ℝ → ℝ) (hf : ∀ s, 0 ≤ s → ContinuousWithinAt f (Ici s) s)
    (T : ℝ) : AEStronglyMeasurable f (volume.restrict (Icc 0 T)) := by
  set g : ℝ → ℝ := fun s => f (max s 0) with hgdef
  have hg : ∀ s, ContinuousWithinAt g (Ici s) s := by
    intro s
    rcases le_or_gt 0 s with hs | hs
    · have : ContinuousWithinAt (fun r => f (max r 0)) (Ici s) s := by
        apply (hf s hs).congr_of_eventuallyEq
        · filter_upwards [self_mem_nhdsWithin] with r hr
          simp only [mem_Ici] at hr
          simp [max_eq_left (hs.trans hr)]
        · simp [max_eq_left hs]
      exact this
    · apply (continuousWithinAt_const (b := f 0)).congr_of_eventuallyEq
      · have : Ico s 0 ∈ 𝓝[Ici s] s := Ico_mem_nhdsGE hs
        filter_upwards [this] with r hr
        simp [hgdef, max_eq_right hr.2.le]
      · simp [hgdef, max_eq_right hs.le]
  have hgm := measurable_of_rightCont g hg
  refine hgm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simp [hgdef, max_eq_left hs.1]

lemma integrableOn_of_rightCont (f : ℝ → ℝ) (hf : ∀ s, 0 ≤ s → ContinuousWithinAt f (Ici s) s)
    (hb : ∀ T, ∃ B, ∀ s ∈ Icc 0 T, |f s| ≤ B) (T : ℝ) : IntegrableOn f (Icc 0 T) := by
  obtain ⟨B, hB⟩ := hb T
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := by infer_instance
  refine Integrable.of_bound (aesm_of_rightCont f hf T) B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simpa [Real.norm_eq_abs] using hB s hs

lemma primitive_cont (f : ℝ → ℝ) (hint : ∀ T, IntegrableOn f (Icc 0 T)) :
    ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, f r) (Ici 0) := by
  intro s hs
  have hs' : (0 : ℝ) ≤ s := hs
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := s + 1)
    (f := f) (by rw [uIcc_of_le (by linarith)]; exact hint (s + 1))
  rw [uIcc_of_le (by linarith)] at hc
  apply (hc s ⟨hs', by linarith⟩).mono_of_mem_nhdsWithin
  exact mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith : s < s + 1)))
    (fun r hr => ⟨hr.1, hr.2.le⟩)

/-- A càdlàg real path is bounded on `[0, t]`. -/
lemma cadlag_bdd (f : ℝ → ℝ) (hf : BellWilliams2001.ThresholdPolicy.IsCadlag f) (t : ℝ) :
    ∃ B : ℝ, ∀ s ∈ Set.Icc 0 t, |f s| ≤ B := by
  have hK : IsCompact (Set.Icc (0 : ℝ) t) := isCompact_Icc
  refine hK.induction_on (p := fun S => ∃ B : ℝ, ∀ s ∈ S, |f s| ≤ B) ⟨0, by simp⟩
    (fun S T hST ⟨B, hB⟩ => ⟨B, fun s hs => hB s (hST hs)⟩)
    (fun S T ⟨B, hB⟩ ⟨C, hC⟩ => ⟨max B C, fun s hs => by
      rcases hs with hs | hs
      · exact (hB s hs).trans (le_max_left _ _)
      · exact (hC s hs).trans (le_max_right _ _)⟩) ?_
  intro x hx
  -- right neighbourhood
  have hr : ∀ᶠ y in 𝓝[≥] x, |f y - f x| < 1 := by
    have := (hf.1 x hx.1).tendsto
    have h2 := Metric.tendsto_nhds.mp this 1 one_pos
    simpa [Real.dist_eq] using h2
  obtain ⟨u, hu, hru⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hr
  -- left neighbourhood
  obtain ⟨v, l, hv, hlv⟩ : ∃ v l : ℝ, v < x ∧ ∀ y ∈ Set.Ioo v x, 0 ≤ y → |f y - l| < 1 := by
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · exact ⟨x - 1, 0, by linarith, fun y hy hy0 => absurd hy.2 (by linarith)⟩
    · obtain ⟨l, hl⟩ := hf.2 x h0
      have h2 := Metric.tendsto_nhds.mp hl 1 one_pos
      have h3 : ∀ᶠ y in 𝓝[<] x, |f y - l| < 1 := by simpa [Real.dist_eq] using h2
      obtain ⟨v, hv, hlv⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp h3
      exact ⟨v, l, hv, fun y hy _ => hlv hy⟩
  refine ⟨Set.Icc 0 t ∩ Set.Ioo v u, inter_mem_nhdsWithin _ (Ioo_mem_nhds hv hu), ?_⟩
  refine ⟨max (|f x| + 1) (|l| + 1), fun y hy => ?_⟩
  rcases lt_or_ge y x with hyx | hyx
  · have := hlv y ⟨hy.2.1, hyx⟩ hy.1.1
    have : |f y| ≤ |l| + 1 := by
      have := abs_sub_abs_le_abs_sub (f y) l; linarith
    exact this.trans (le_max_right _ _)
  · have := hru ⟨hyx, hy.2.2⟩
    have : |f y| ≤ |f x| + 1 := by
      have := abs_sub_abs_le_abs_sub (f y) (f x); simp only [Set.mem_ofPred_eq] at *; linarith
    exact this.trans (le_max_left _ _)


theorem solves24_continuous (β : ℝ) (k : ℕ) (w : ℝ → ℝ) (x : Fin k → ℝ) (Q : ℝ → ℕ → ℝ)
    (U : ℝ → ℝ) (h : Solves24 β k w x Q U) (hw : ContinuousOn w (Ici 0)) :
    (∀ i : ℕ, ContinuousOn (fun s => Q s i) (Ici 0)) ∧ ContinuousOn U (Ici 0) := by
  obtain ⟨hzero, hinit, hcad, hUcad, hUnn, ⟨hUmono, hμ⟩, hQ1le, heq1, heq2, heqi⟩ := h
  have hz : ∀ i, ¬ (1 ≤ i ∧ i ≤ k) → ∀ r, 0 ≤ r → Q r i = 0 := fun i hi r hr => by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; exact (hzero r hr).1
    · exact (hzero r hr).2 i (by omega)
  have hrc : ∀ i, ∀ s, 0 ≤ s → ContinuousWithinAt (fun r => Q r i) (Ici s) s := by
    intro i s hs
    by_cases hi : 1 ≤ i ∧ i ≤ k
    · exact (hcad i hi.1 hi.2).1 s hs
    · apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact hz i hi r (hs.trans hr)
      · exact hz i hi s hs
  have hbd : ∀ i, ∀ T, ∃ B, ∀ s ∈ Icc 0 T, |Q s i| ≤ B := by
    intro i T
    by_cases hi : 1 ≤ i ∧ i ≤ k
    · exact cadlag_bdd (fun s => Q s i) (hcad i hi.1 hi.2) T
    · exact ⟨0, fun s hs => by rw [hz i hi s hs.1]; simp⟩
  have hint : ∀ i T, IntegrableOn (fun s => Q s i) (Icc 0 T) := fun i T =>
    integrableOn_of_rightCont _ (hrc i) (hbd i) T
  -- continuity of `V = Q̄₁ + U₁`
  have hI1 := primitive_cont (fun s => -Q s 1 + Q s 2) fun T => (hint 1 T).neg.add (hint 2 T)
  have hV : ContinuousOn (fun s => Q s 1 + U s) (Ici 0) := by
    have hR : ContinuousOn (fun s => Q 0 1 + Real.sqrt 2 * w s - β * s +
        ∫ r in (0 : ℝ)..s, (-Q r 1 + Q r 2)) (Ici 0) :=
      ((continuousOn_const.add (continuousOn_const.mul hw)).sub
        (continuousOn_const.mul continuousOn_id)).add hI1
    refine hR.congr fun s hs => ?_
    have := heq1 s hs
    simp only
    linarith
  -- continuity of `U`
  have hU : ContinuousOn U (Ici 0) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := hs
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · subst h0; exact hUcad.1 0 le_rfl
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_iff_continuous_left_right.mpr ⟨?_, hUcad.1 s hs0⟩
    apply continuousWithinAt_Iio_iff_Iic.mp
    set f : ℝ → ℝ := fun t => U (max t 0) with hf
    have hevU : ∀ᶠ r in 𝓝[<] s, f r = U r := by
      filter_upwards [Ioo_mem_nhdsLT hpos] with r hr
      simp [hf, max_eq_left hr.1.le]
    have hfs : f s = U s := by simp [hf, max_eq_left hs0]
    have hL := hUmono.tendsto_leftLim s
    suffices hLeq : Function.leftLim f s = U s by
      rw [hLeq] at hL
      exact hL.congr' hevU
    by_contra hne
    have hle : Function.leftLim f s ≤ f s := hUmono.leftLim_le le_rfl
    rw [hfs] at hle
    have hlt : Function.leftLim f s < U s := lt_of_le_of_ne hle hne
    -- `Q̄₁` has left limit `V(s) − leftLim f s ≤ 0`
    have hVl : Tendsto (fun r => Q r 1 + U r) (𝓝[<] s) (𝓝 (Q s 1 + U s)) := by
      apply (hV s hs).tendsto.mono_left
      apply nhdsWithin_le_of_mem
      exact mem_of_superset (Ioo_mem_nhdsLT hpos) (fun r hr => le_of_lt hr.1)
    have hQl : Tendsto (fun r => Q r 1) (𝓝[<] s)
        (𝓝 (Q s 1 + U s - Function.leftLim f s)) := by
      have := hVl.sub hL
      apply this.congr'
      filter_upwards [hevU] with r hr
      show Q r 1 + U r - f r = Q r 1; rw [hr]; ring
    have hle0 : Q s 1 + U s - Function.leftLim f s ≤ 0 := by
      apply le_of_tendsto hQl
      filter_upwards [Ioo_mem_nhdsLT hpos] with r hr
      exact hQ1le r hr.1.le
    have hneg : Q s 1 < 0 := by linarith
    -- the Stieltjes measure charges `{s}`
    set F := hUmono.stieltjesFunction
    have hF : (F : ℝ → ℝ) = Function.rightLim f := funext fun x => hUmono.stieltjesFunction_eq x
    have hRf : Tendsto f (𝓝[>] s) (𝓝 (f s)) := by
      have h1 := (hUcad.1 s hs0).tendsto
      have h2 : Tendsto U (𝓝[>] s) (𝓝 (U s)) := h1.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      rw [hfs]
      apply h2.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [hf, max_eq_left (hs0.trans (le_of_lt hr))]
    have hFs : F s = U s := by
      rw [hF, rightLim_eq_of_tendsto hRf, hfs]
    have hFl : Function.leftLim (F : ℝ → ℝ) s = Function.leftLim f s := by
      rw [hF]; exact leftLim_rightLim hL
    have hsing := F.measure_singleton s
    rw [hFs, hFl] at hsing
    have hpos' : 0 < F.measure {s} := by
      rw [hsing]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hsub : ({s} : Set ℝ) ⊆ {t : ℝ | 0 ≤ t ∧ Q t 1 < 0} := by
      intro r hr; rw [mem_singleton_iff] at hr; subst hr; exact ⟨hs0, hneg⟩
    have := measure_mono (μ := F.measure) hsub
    rw [hμ] at this
    exact absurd (lt_of_lt_of_le hpos' this) (lt_irrefl 0)
  refine ⟨fun i => ?_, hU⟩
  rcases Nat.lt_or_ge i 3 with hi3 | hi3
  · interval_cases i
    · exact continuousOn_const.congr fun s hs => (hzero s hs).1
    · refine (hV.sub hU).congr fun s hs => ?_
      simp
    · have hI2 := primitive_cont (fun s => Q s 2 - Q s 3) fun T => (hint 2 T).sub (hint 3 T)
      refine (((continuousOn_const (c := Q 0 2)).add hU).sub hI2).congr fun s hs => ?_
      exact heq2 s hs
  · by_cases hik : i ≤ k
    · have hIi := primitive_cont (fun s => Q s i - Q s (i + 1))
        fun T => (hint i T).sub (hint (i + 1) T)
      refine ((continuousOn_const (c := Q 0 i)).sub hIi).congr fun s hs => ?_
      exact heqi i hi3 hik s hs
    · exact continuousOn_const.congr fun s hs => hz i (by omega) s hs

end PowerOfDUniversality.Diffusion.Cont24D

open PowerOfDUniversality.Diffusion in
theorem solution (β : ℝ) (k : ℕ) (w : ℝ → ℝ) (x : Fin k → ℝ) (Q : ℝ → ℕ → ℝ)
    (U : ℝ → ℝ) (h : Solves24 β k w x Q U) (hw : ContinuousOn w (Ici 0)) :
    (∀ i : ℕ, ContinuousOn (fun s => Q s i) (Ici 0)) ∧ ContinuousOn U (Ici 0) :=
  PowerOfDUniversality.Diffusion.Cont24D.solves24_continuous β k w x Q U h hw
