-- Prove2me | solution 1 for FiniteEnergyPlane.isJHolomorphicOn_tangent_fderivWithin_halfDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T11:02:25.68487+00:00
-- url     : https://prove2.me/submissions/c871e5d7-561f-4766-a4f3-0f9a81f63524

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_8f.hex_45.Thm_JHolomorphic_isJHolomorphicOn_tangent



namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

theorem isJHolomorphicOn_tangent_fderivWithin_halfDisk_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (u : ℂ → E)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O) :
    JHolomorphic.IsJHolomorphicOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
      {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im}
      (fun z => (u z, fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)) := by
  have hopen : IsOpen {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} :=
    (isOpen_lt continuous_norm continuous_const).and (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} ⊆ {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} :=
    fun z hz => ⟨hz.1, hz.2.le⟩
  have hH := JHolomorphic.isJHolomorphicOn_tangent J O hJ _ hopen u (hu.mono hsub) hhol
    (hmaps.mono_left hsub) 1
  intro z hz
  have heq : (fun w => (u w, fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} w 1)) =ᶠ[𝓝 z]
      (fun w => (u w, fderiv ℝ u w 1)) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hw) hsub)]
  obtain ⟨hdiff, hdb⟩ := hH z hz
  refine ⟨heq.differentiableAt_iff.2 hdiff, ?_⟩
  unfold JHolomorphic.dbarJ at hdb ⊢
  have hval : fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z = fderiv ℝ u z :=
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hopen.mem_nhds hz) hsub)
  rw [heq.fderiv_eq]
  simpa only [hval] using hdb

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (u : ℂ → E)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O) :
    JHolomorphic.IsJHolomorphicOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
      {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im}
      (fun z => (u z, fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1)) :=
  isJHolomorphicOn_tangent_fderivWithin_halfDisk_aux J O hJ u hu hhol hmaps
