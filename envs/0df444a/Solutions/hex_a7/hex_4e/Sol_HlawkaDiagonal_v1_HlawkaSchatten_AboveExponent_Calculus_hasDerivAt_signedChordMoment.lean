-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.hasDerivAt_signedChordMoment
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T01:35:13.553317+00:00
-- url     : https://prove2.me/submissions/5522cd04-eac4-423a-97b2-b81cdea8094f

import Definitions.hex_ef.hex_e5.Def_HlawkaDiagonal_v1_ChordMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

open TopologicalSpace MeasureTheory Filter Metric Set
open scoped Topology Filter ContDiff
namespace HlawkaDiagonal_v1
section Partial
variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
private lemma ContDiffOn.fderiv_right {f : E → F → G} {s : Set E} {u : Set F} (hu : IsOpen u) {n : ℕ∞ω}
    (hf : ContDiffOn 𝕜 (n + 1) f.uncurry (s ×ˢ u)) :
    ContDiffOn 𝕜 n (fun x : E × F ↦ fderiv 𝕜 (f x.1) x.2) (s ×ˢ u) := by
  refine .congr (fun x hx ↦ ?_) fun x hx ↦ (fderivWithin_of_isOpen hu hx.2).symm
  exact .fderivWithin (f := fun x y ↦ f x.1 y)
    ((hf x hx).comp (f := fun x ↦ (x.1.1, x.2)) (x, x.2) (by fun_prop) (by grind [MapsTo]))
      contDiffWithinAt_snd hu.uniqueDiffOn le_rfl hx (by grind)

/-- Continuous differentiability of the partial derivative of a function `E × F → G` (given by its
curried form `f : E → F → G`) with respect to the left factor `E`. If `f` is Cⁿ⁺¹ on `u ×ˢ s` and
`u` is open, `fun x : E × F ↦ fderiv 𝕜 (fun y ↦ f y x.2) x.1` is at least Cⁿ on `u ×ˢ s`. -/
private lemma ContDiffOn.fderiv_left {f : E → F → G} {u : Set E} (hu : IsOpen u) {s : Set F} {n : ℕ∞ω}
    (hf : ContDiffOn 𝕜 (n + 1) f.uncurry (u ×ˢ s)) :
    ContDiffOn 𝕜 n (fun x : E × F ↦ fderiv 𝕜 (fun y ↦ f y x.2) x.1) (u ×ˢ s) := by
  have hf' : ContDiffOn 𝕜 (n + 1) (fun x y ↦ f y x).uncurry (s ×ˢ u) := by
    exact hf.comp (ContinuousLinearEquiv.prodComm _ _ _).contDiff.contDiffOn <| mapsTo_swap_prod _ _
  exact (HlawkaDiagonal_v1.ContDiffOn.fderiv_right hu hf').comp (ContinuousLinearEquiv.prodComm _ _ _).contDiff.contDiffOn <|
    mapsTo_swap_prod _ _
end Partial
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {H' : Type*} [NormedAddCommGroup H'] [NormedSpace 𝕜 H'] [MeasurableSpace H']
  [OpensMeasurableSpace H']
private theorem hasFDerivAt_integral_of_continuousOn_fderiv [TopologicalSpace α]
    [OpensMeasurableSpace α] {F : H → α → E} {x₀ : H} {u : Set H} (hu : u ∈ 𝓝 x₀) {k s : Set α}
    (hk : IsCompact k) (hs : MeasurableSet s) (hs' : μ s ≠ ⊤) (hsk : s ⊆ k)
    (hF₁ : ContinuousOn F.uncurry (u ×ˢ k))
    (hF₂ : ∀ a ∈ k, DifferentiableOn 𝕜 (fun x ↦ F x a) u)
    (hF₃ : ContinuousOn (fun x ↦ fderiv 𝕜 (fun y ↦ F y x.2) x.1) (u ×ˢ k)) :
    HasFDerivAt (fun x => ∫ a in s, F x a ∂μ)
      (∫ a in s, fderiv 𝕜 (fun x ↦ F x a) x₀ ∂μ) x₀ := by
  have hxu := mem_of_mem_nhds hu
  let F' := fun x : H × α ↦ ‖fderiv 𝕜 (fun y ↦ F y x.2) x.1‖
  have hF' : ContinuousOn F' _ := continuous_norm.comp_continuousOn hF₃
  -- via a compactness argument, find an `ε > 0` such that `F'` is bounded on `ball x₀ ε × k`
  let ⟨v, hxv, hvu, hv, B, hB⟩ :
      ∃ v : Set H, x₀ ∈ v ∧ v ⊆ u ∧ IsOpen v ∧ ∃ B, ∀ x ∈ v ×ˢ k, F' x < B := by
    let ⟨B, hB⟩ := (isCompact_singleton.prod hk).bddAbove_image <|
      hF'.mono <| prod_mono_left <| singleton_subset_iff.2 hxu
    have ⟨v, hv, hv'⟩ := generalized_tube_lemma_left (s := {x₀}) isCompact_singleton
      hk (s' := u) (n := F' ⁻¹' (Iio (B + 1))) (by
        refine nhdsSetWithin_mono_left ?_ <| hF'.preimage_mem_nhdsSetWithin_of_mem_nhdsSet
          (t := Iic B) (u := Iio (B + 1)) <| isOpen_Iio.mem_nhdsSet.2 (by simp)
        intro x hx
        exact ⟨prod_mono_left (by simp [hxu]) hx, mem_upperBounds.1 hB _ <| mem_image_of_mem _ hx⟩)
    rw [nhdsSetWithin_singleton, nhdsWithin_eq_nhds.mpr hu] at hv
    obtain ⟨w, hwuv, hw, hxw⟩ := _root_.mem_nhds_iff.mp <| Filter.inter_mem hu hv
    exact ⟨w, hxw, hwuv.trans inter_subset_left, hw, B + 1,
      fun x hx ↦ hv' <| prod_mono_left (hwuv.trans inter_subset_right) hx⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ ↦ B)
    (F' := fun x a ↦ fderiv 𝕜 (fun x ↦ F x a) x) (hv.mem_nhds hxv)
  · refine eventually_of_mem hu fun x hx ↦ ?_
    apply (hF₁.uncurry_left _ hx).aestronglyMeasurable_of_subset_isCompact hk hs hsk
  · apply (hF₁.uncurry_left _ hxu).integrableOn_of_subset_isCompact hk hs hsk hs'
  · apply (hF₃.uncurry_left _ hxu).aestronglyMeasurable_of_subset_isCompact hk hs hsk
  · filter_upwards [ae_restrict_mem hs] with a ha x hx using (hB (x, a) ⟨hx, hsk ha⟩).le
  · apply integrableOn_const hs'
  · filter_upwards [ae_restrict_mem hs] with a ha x hx
    apply DifferentiableAt.hasFDerivAt
    exact (hF₂ a (hsk ha) x (hvu hx)).differentiableAt (mem_nhds_iff.mpr ⟨_, hvu, hv, hx⟩)

/-- A version of `hasFDerivAt_integral_of_continuousOn_fderiv` where `α` is required to be Hausdorff
but `s` is not required to be measurable. -/
private theorem hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space [TopologicalSpace α] [T2Space α]
    [OpensMeasurableSpace α] {F : H → α → E} {x₀ : H} {u : Set H} (hu : u ∈ 𝓝 x₀) {k s : Set α}
    (hk : IsCompact k) (hs' : μ s ≠ ⊤) (hsk : s ⊆ k)
    (hF₁ : ContinuousOn F.uncurry (u ×ˢ k))
    (hF₂ : ∀ a ∈ k, DifferentiableOn 𝕜 (fun x ↦ F x a) u)
    (hF₃ : ContinuousOn (fun x ↦ fderiv 𝕜 (fun y ↦ F y x.2) x.1) (u ×ˢ k)) :
    HasFDerivAt (fun x => ∫ a in s, F x a ∂μ)
      (∫ a in s, fderiv 𝕜 (fun x ↦ F x a) x₀ ∂μ) x₀ := by
  have : μ.restrict (k ∩ toMeasurable μ s) = μ.restrict s :=
    Measure.restrict_inter_toMeasurable hs' hk.measurableSet hsk
  simp only [← this]
  apply hasFDerivAt_integral_of_continuousOn_fderiv hu hk
    (hk.measurableSet.inter (measurableSet_toMeasurable _ _)) ?_ inter_subset_left hF₁ hF₂ hF₃
  apply ((measure_mono inter_subset_right).trans_lt ?_).ne
  rw [measure_toMeasurable]
  exact hs'.lt_top

/-- A convenient special case of `hasFDerivAt_integral_of_continuousOn_fderiv`:
if `f.uncurry : H × H' → E` is continuously differentiable on `u ×ˢ k` for a neighbourhood `u`
of `x₀` and a compact set `k`, then for any finite-measure set `s ⊆ k` a derivative of
`fun x => ∫ a in s, f x a ∂μ` in `x₀` can be computed as
`∫ a in s, fderiv 𝕜 (fun x ↦ f x a) x₀ ∂μ`. -/
private theorem hasFDerivAt_integral_of_contDiffOn {μ : Measure H'} {f : H → H' → E} {x₀ : H}
    {u : Set H} (hu : u ∈ 𝓝 x₀) {k s : Set H'}
    (hk : IsCompact k) (hs' : μ s ≠ ⊤) (hsk : s ⊆ k)
    (hF : ContDiffOn 𝕜 1 f.uncurry (u ×ˢ k)) :
    HasFDerivAt (fun x => ∫ a in s, f x a ∂μ) (∫ a in s, fderiv 𝕜 (fun x ↦ f x a) x₀ ∂μ) x₀ := by
  wlog hu' : IsOpen u with h
  · have ⟨u', hu'⟩ := _root_.mem_nhds_iff.1 hu
    exact h (hu'.2.1.mem_nhds hu'.2.2) hk hs' hsk (hF.mono <| prod_mono_left hu'.1) hu'.2.1
  refine hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space hu hk hs' hsk hF.continuousOn
    (fun a ha ↦ hF.differentiableOn_one.comp (by fun_prop)
      fun x hx ↦ (⟨hx, ha⟩ : (x, a) ∈ _ ×ˢ _)) ?_
  exact (HlawkaDiagonal_v1.ContDiffOn.fderiv_left hu' (n := 0) hF).continuousOn
end HlawkaDiagonal_v1
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open MeasureTheory Set
private theorem moment_chord_pos {z t : ℝ} (hz : z < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t * z := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hmul := mul_pos htpos (sub_pos.mpr hz)
  nlinarith [ht.2]
private theorem moment_monomial_integral (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ k) = 1 / ((k : ℝ) + 1) := by
  have hden : (k : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ (k + 1) / ((k : ℝ) + 1)) (x ^ k) x := by
    convert! (hasDerivAt_pow (k + 1) x).div_const ((k : ℝ) + 1) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hden]
  have hc : Continuous (fun t : ℝ => t ^ k) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _hx => hder x) (hc.intervalIntegrable (0 : ℝ) 1)
  simpa only [one_pow, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero] using hint
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

open MeasureTheory Set HlawkaDiagonal_v1 HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

theorem solution (v a : ℝ) (k : ℕ) {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun u => signedChordMoment v a k u)
      (-a * signedChordMoment v (a - 1) (k + 1) z) z := by
  let F : ℝ → ℝ → ℝ := fun u t => (1 - (1 + v) * t) * t ^ k * (1 - t * u) ^ a
  let slope : ℝ → ℝ := fun t =>
    -a * ((1 - (1 + v) * t) * t ^ (k + 1) * (1 - t * z) ^ (a - 1))
  have hbase : ContDiff ℝ 1 (fun w : ℝ × ℝ => 1 - w.2 * w.1) := by fun_prop
  have hweight : ContDiff ℝ 1 (fun w : ℝ × ℝ => (1 - (1 + v) * w.2) * w.2 ^ k) := by
    fun_prop
  have hCF : ContDiffOn ℝ 1 F.uncurry (Iio (1 : ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    change ContDiffOn ℝ 1
      (fun w : ℝ × ℝ => ((1 - (1 + v) * w.2) * w.2 ^ k) * (1 - w.2 * w.1) ^ a) _
    exact hweight.contDiffOn.mul (hbase.contDiffOn.rpow_const_of_ne
      (fun w hw => (moment_chord_pos hw.1 hw.2).ne'))
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun u => F u t) (slope t) z := by
    have hb : HasDerivAt (fun u : ℝ => 1 - t * u) (-t) z := by
      convert! (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).const_mul t) using 1
      simp only [zero_sub, mul_one]
    have hr := hb.rpow_const (p := a) (Or.inl (moment_chord_pos hz ht).ne')
    convert hr.const_mul ((1 - (1 + v) * t) * t ^ k) using 1 <;> first
    | rfl
    | simp only [slope, pow_succ]
      ring
  have hparam := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
    (f := F) (s := Ioc (0 : ℝ) 1) (isOpen_Iio.mem_nhds hz)
    (k := Icc (0 : ℝ) 1) isCompact_Icc
    (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤) Ioc_subset_Icc_self hCF
  have hDcont : ContinuousOn (fun t : ℝ => fderiv ℝ (fun u => F u t) z) (Icc (0 : ℝ) 1) := by
    exact (hCF.fderiv_left isOpen_Iio (n := 0)).continuousOn.comp
      ((continuous_const.prodMk continuous_id).continuousOn) (fun _ ht => ⟨hz, ht⟩)
  have hDint : IntegrableOn (fun t : ℝ => fderiv ℝ (fun u => F u t) z) (Ioc (0 : ℝ) 1) :=
    hDcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd := hparam.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hDint (1 : ℝ)] at hd
  have hvalue : (∫ t in Ioc (0 : ℝ) 1, fderiv ℝ (fun u => F u t) z 1) =
      -a * signedChordMoment v (a - 1) (k + 1) z := by
    calc
      _ = ∫ t in Ioc (0 : ℝ) 1, slope t := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [(hder t (Ioc_subset_Icc_self ht)).hasFDerivAt.fderiv]
        simp
      _ = _ := by
        unfold signedChordMoment
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        dsimp only [slope]
        rw [integral_const_mul]
  rw [hvalue] at hd
  have hfun : (fun u => signedChordMoment v a k u) =
      (fun u => ∫ t in Ioc (0 : ℝ) 1, F u t) := by
    funext u
    exact intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
  rw [hfun]
  exact hd
