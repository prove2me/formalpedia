-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T18:39:30.603092+00:00
-- url     : https://prove2.me/submissions/6c34c56d-7576-4c18-b853-a8393fefaeae

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach



set_option autoImplicit false

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

theorem exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : F → E) (U : Set F) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn f K) (hbij : ∀ p ∈ K, Function.Bijective (fderiv ℝ f p)) :
    ∃ O : Set F, ∃ W : Set E, ∃ g : E → F, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ IsOpen W ∧
      Set.MapsTo f O W ∧ Set.MapsTo g W O ∧ (∀ p ∈ O, g (f p) = p) ∧ (∀ y ∈ W, f (g y) = y) ∧
      ContDiffOn ℝ ∞ g W ∧ ∀ p ∈ O, Function.Bijective (fderiv ℝ f p) := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hCLE : ∀ p, Function.Bijective (fderiv ℝ f p) →
      ∃ L : F ≃L[ℝ] E, (L : F →L[ℝ] E) = fderiv ℝ f p := by
    intro p hp
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ f p : F →ₗ[ℝ] E) hp).toContinuousLinearEquiv, ?_⟩
    ext y
    rfl
  have hcd : ∀ p ∈ U, ContDiffAt ℝ ∞ f p := fun p hp => hf.contDiffAt (hU.mem_nhds hp)
  have hdiff : ∀ p ∈ U, HasFDerivAt f (fderiv ℝ f p) p := fun p hp =>
    ((hcd p hp).differentiableAt (by simp)).hasFDerivAt
  -- the open set of points of `U` with bijective derivative
  set B : Set F := {p | p ∈ U ∧ Function.Bijective (fderiv ℝ f p)} with hB
  have hBo : IsOpen B := by
    have h1 : B = U ∩ (fun p => fderiv ℝ f p) ⁻¹'
        Set.range ((↑) : (F ≃L[ℝ] E) → F →L[ℝ] E) := by
      ext p
      simp only [hB, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_range]
      constructor
      · rintro ⟨hpU, hp⟩
        obtain ⟨L, hL⟩ := hCLE p hp
        exact ⟨hpU, L, hL⟩
      · rintro ⟨hpU, L, hL⟩
        refine ⟨hpU, ?_⟩
        rw [← hL]
        exact L.bijective
    rw [h1]
    exact (hf.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  have hstrict : ∀ p ∈ B, ∃ L : F ≃L[ℝ] E, HasFDerivAt f (L : F →L[ℝ] E) p ∧
      HasStrictFDerivAt f (L : F →L[ℝ] E) p := by
    intro p hp
    obtain ⟨L, hL⟩ := hCLE p hp.2
    have hf' : HasFDerivAt f (L : F →L[ℝ] E) p := by rw [hL]; exact hdiff p hp.1
    exact ⟨L, hf', (hcd p hp.1).hasStrictFDerivAt' hf' (by simp)⟩
  have hKB : K ⊆ B := fun p hp => ⟨hKU hp, hbij p hp⟩
  -- injectivity on a neighbourhood of `K`
  have hloc : ∀ p ∈ K, ∃ u ∈ 𝓝 p, Set.InjOn f u := by
    intro p hp
    obtain ⟨L, _, hs⟩ := hstrict p (hKB hp)
    set P := hs.toOpenPartialHomeomorph f with hP
    exact ⟨P.source, P.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source, P.injOn⟩
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet hK
    (fun p hp => (hcd p (hKU hp)).continuousAt) hloc
  set O : Set F := interior t ∩ B with hO
  have hOo : IsOpen O := isOpen_interior.inter hBo
  have hKO : K ⊆ O := fun p hp => ⟨subset_interior_iff_mem_nhdsSet.2 ht hp, hKB hp⟩
  have hOU : O ⊆ U := fun p hp => hp.2.1
  have injO : Set.InjOn f O := htinj.mono fun p hp => interior_subset hp.1
  set W : Set E := f '' O with hW
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨L, _, hs⟩ := hstrict p hp.2
    rw [← hs.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hOo.mem_nhds hp)
  set g : E → F := Function.invFunOn f O with hg
  have hgO : Set.MapsTo g W O := by
    rintro y ⟨p, hp, rfl⟩
    exact Function.invFunOn_mem ⟨p, hp, rfl⟩
  have hfg : ∀ y ∈ W, f (g y) = y := by
    rintro y ⟨p, hp, rfl⟩
    exact Function.invFunOn_eq ⟨p, hp, rfl⟩
  refine ⟨O, W, g, hOo, hKO, hOU, hWo, fun p hp => ⟨p, hp, rfl⟩, hgO,
    fun p hp => injO.leftInvOn_invFunOn hp, hfg, ?_, fun p hp => hp.2.2⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨L, hf', hs⟩ := hstrict p hp.2
  have hcdp := hcd p hp.2.1
  have hh := hcdp.to_localInverse hf' (by simp)
  have h1 := hcdp.localInverse_apply_image hf' (by simp)
  have ev1 : ∀ᶠ y in 𝓝 (f p), f (hcdp.localInverse hf' (by simp) y) = y :=
    (hcdp.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse
  have ev2 : ∀ᶠ y in 𝓝 (f p), hcdp.localInverse hf' (by simp) y ∈ O :=
    hh.continuousAt.preimage_mem_nhds (by rw [h1]; exact hOo.mem_nhds hp)
  have ev3 : ∀ᶠ y in 𝓝 (f p), y ∈ W := hWo.mem_nhds ⟨p, hp, rfl⟩
  have heq : g =ᶠ[𝓝 (f p)] hcdp.localInverse hf' (by simp) := by
    filter_upwards [ev1, ev2, ev3] with y hy1 hy2 hy3
    exact injO (hgO hy3) hy2 (by rw [hfg y hy3, hy1])
  exact (hh.congr_of_eventuallyEq heq).contDiffWithinAt

end FiniteEnergyPlane

open FiniteEnergyPlane

open Topology
open scoped ContDiff

theorem solution {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (f : F → E) (U : Set F) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinj : Set.InjOn f K) (hbij : ∀ p ∈ K, Function.Bijective (fderiv ℝ f p)) :
    ∃ O : Set F, ∃ W : Set E, ∃ g : E → F, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ IsOpen W ∧
      Set.MapsTo f O W ∧ Set.MapsTo g W O ∧ (∀ p ∈ O, g (f p) = p) ∧ (∀ y ∈ W, f (g y) = y) ∧
      ContDiffOn ℝ ∞ g W ∧ ∀ p ∈ O, Function.Bijective (fderiv ℝ f p) :=
  exists_contDiffOn_inverse_of_injOn_of_bijective_fderiv_aux f U hU hf K hK hKU hinj hbij
