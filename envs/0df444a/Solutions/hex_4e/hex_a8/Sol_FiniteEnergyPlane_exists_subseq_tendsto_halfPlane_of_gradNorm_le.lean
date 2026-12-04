-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_tendsto_halfPlane_of_gradNorm_le
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T18:34:45.537435+00:00
-- url     : https://prove2.me/submissions/7168e99f-c904-4532-82b6-f71537f3b09a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_a5.hex_80.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion
import Theorems.hex_86.hex_2d.Thm_FiniteEnergyPlane_exists_isCompact_mapsTo_halfPlane_of_gradNorm_le
import Theorems.hex_ec.hex_86.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_halfPlane_of_gradNorm_le
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem bpco_main (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1, ContDiffOn ℝ ∞ w {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q → ∀ m : ℕ, TendstoUniformlyOn
        (fun j => iteratedFDerivWithin ℝ m (v (φ j)) {z | 0 ≤ z.im})
        (iteratedFDerivWithin ℝ m w {z | 0 ≤ z.im}) atTop Q := by
  obtain ⟨hJa, -, -, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hHcn : ∀ z : ℂ, 0 < z.im → {z : ℂ | 0 ≤ z.im} ∈ 𝓝 z := fun z hz =>
    Filter.mem_of_superset (hopen.mem_nhds hz) fun x (hx : 0 < x.im) => (le_of_lt hx : 0 ≤ x.im)
  have hs : Convex ℝ {z : ℂ | 0 ≤ z.im} := convex_halfSpace_im_ge 0
  have hs' : (interior {z : ℂ | 0 ≤ z.im}).Nonempty :=
    ⟨Complex.I, mem_interior_iff_mem_nhds.2 (hHcn _ (by simp))⟩
  have hHc : UniqueDiffOn ℝ {z : ℂ | 0 ≤ z.im} := uniqueDiffOn_convex hs hs'
  -- uniform bounds, then extraction
  have hbnd := exists_bound_iteratedFDerivWithin_halfPlane_of_gradNorm_le H hH J hJ e ρ he K hK
    hKρ hK₀ v R hR hv hv₀ hhol hb hgrad
  obtain ⟨φ, hφ, w, hwsm, hconv⟩ :=
    exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion hs hs' v R hR hv hbnd
  -- images in a compact set away from 0
  have hS : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ energySurface H := by
    intro k x hx
    obtain ⟨z, hz, hzx⟩ := hb k x hx
    rw [← hzx]
    exact he.2.2.1 (hKρ hz)
  have himg := exists_isCompact_mapsTo_halfPlane_of_gradNorm_le H hH v R hR
    (fun k => (hv k).of_le (by simp)) hv₀ hS hgrad
  -- uniform convergence of values and first derivatives
  have hU0 : ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q →
      TendstoUniformlyOn (fun j => v (φ j)) w atTop Q := by
    intro Q hQ hQc
    have h := (continuousMultilinearCurryFin0 ℝ ℂ (V 1)).isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hconv Q hQ hQc 0)
    simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using h
  have hU1 : ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q →
      TendstoUniformlyOn (fun j => fderivWithin ℝ (v (φ j)) {z : ℂ | 0 ≤ z.im})
        (fderivWithin ℝ w {z : ℂ | 0 ≤ z.im}) atTop Q := by
    intro Q hQ hQc
    have h := (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hconv Q hQ hQc 1)
    have key : ∀ f : ℂ → V 1, ∀ x ∈ Q, continuousMultilinearCurryFin1 ℝ ℂ (V 1)
        (iteratedFDerivWithin ℝ 1 f {z : ℂ | 0 ≤ z.im} x) = fderivWithin ℝ f {z : ℂ | 0 ≤ z.im} x := by
      intro f x hx
      ext y
      rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply (hHc x (hQ hx))]
      rfl
    exact (h.congr (Eventually.of_forall fun j x hx => key _ x hx)).congr_right
      fun x hx => key w x hx
  have hval : ∀ z : ℂ, 0 ≤ z.im → Tendsto (fun j => v (φ j) z) atTop (𝓝 (w z)) := by
    intro z hz
    have hzs : ({z} : Set ℂ) ⊆ {z : ℂ | 0 ≤ z.im} := Set.singleton_subset_iff.2 hz
    exact (hU0 _ hzs isCompact_singleton).tendsto_at rfl
  have hder : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun j => fderiv ℝ (v (φ j)) z) atTop (𝓝 (fderiv ℝ w z)) := by
    intro z hz
    have hzs : ({z} : Set ℂ) ⊆ {z : ℂ | 0 ≤ z.im} := Set.singleton_subset_iff.2 hz.le
    have := (hU1 _ hzs isCompact_singleton).tendsto_at (Set.mem_singleton z)
    simpa only [fderivWithin_of_mem_nhds (hHcn z hz)] using this
  -- w does not vanish
  have hw0 : ∀ z : ℂ, 0 ≤ z.im → w z ≠ 0 := by
    intro z hz
    have hzs : ({z} : Set ℂ) ⊆ {z : ℂ | 0 ≤ z.im} := Set.singleton_subset_iff.2 hz
    obtain ⟨K', hK'c, hK'0, hev⟩ := himg {z} hzs isCompact_singleton
    have hmem : w z ∈ K' := hK'c.isClosed.mem_of_tendsto (hval z hz)
      ((hφ.tendsto_atTop.eventually hev).mono fun j hj => hj rfl)
    exact hK'0 hmem
  refine ⟨φ, hφ, w, hwsm, hw0, ?_, hconv⟩
  -- J̃-holomorphy of the limit
  intro z hz
  have hz' : (0 : ℝ) < z.im := hz
  have hwd : DifferentiableAt ℝ w z :=
    (hwsm.differentiableOn (by simp) z hz'.le).differentiableAt (hHcn z hz')
  refine ⟨hwd, ?_⟩
  have hOo : IsOpen {y : V 1 | y ≠ 0} := isOpen_ne
  have hJc : ContinuousAt (Jtilde H J) (w z) :=
    (hJa.2.1.continuousOn.continuousAt (hOo.mem_nhds (hw0 z hz'.le)))
  have hA : Tendsto (fun j => Jtilde H J (v (φ j) z)) atTop (𝓝 (Jtilde H J (w z))) :=
    hJc.tendsto.comp (hval z hz'.le)
  have happly : ∀ c : ℂ, Tendsto (fun j => fderiv ℝ (v (φ j)) z c) atTop (𝓝 (fderiv ℝ w z c)) :=
    fun c => ((ContinuousLinearMap.apply ℝ (V 1) c).continuous.tendsto _).comp (hder z hz')
  have hlim : Tendsto (fun j => JHolomorphic.dbarJ (Jtilde H J) (v (φ j)) z) atTop
      (𝓝 (JHolomorphic.dbarJ (Jtilde H J) w z)) := by
    unfold JHolomorphic.dbarJ
    refine (happly 1).add ?_
    exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (hA.prodMk_nhds (happly Complex.I))
  have hRφ : Tendsto (fun j => R (φ j)) atTop atTop := hR.comp hφ.tendsto_atTop
  have hev0 : ∀ᶠ j in atTop, JHolomorphic.dbarJ (Jtilde H J) (v (φ j)) z = 0 := by
    filter_upwards [hRφ.eventually_gt_atTop ‖z‖] with j hj
    exact (hhol (φ j) z ⟨hz', hj⟩).2
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev0.mono fun j hj => hj.symm))

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1, ContDiffOn ℝ ∞ w {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q → ∀ m : ℕ, TendstoUniformlyOn
        (fun j => iteratedFDerivWithin ℝ m (v (φ j)) {z | 0 ≤ z.im})
        (iteratedFDerivWithin ℝ m w {z | 0 ≤ z.im}) atTop Q :=
  FiniteEnergyPlane.bpco_main H hH J hJ e ρ he K hK hKρ hK₀ v R hR hv hv₀ hhol hb hgrad
