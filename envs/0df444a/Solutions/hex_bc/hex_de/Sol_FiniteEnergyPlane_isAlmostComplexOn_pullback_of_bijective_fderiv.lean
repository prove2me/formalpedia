-- Prove2me | solution 1 for FiniteEnergyPlane.isAlmostComplexOn_pullback_of_bijective_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T20:48:20.528637+00:00
-- url     : https://prove2.me/submissions/7fd86eef-167e-44ec-a1c1-bfc2604cc478

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp



set_option autoImplicit false

namespace FiniteEnergyPlane

open scoped ContDiff

theorem isAlmostComplexOn_pullback_of_bijective_fderiv_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (J : E → E →L[ℝ] E) (W : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J W) (f : F → E) (O : Set F) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hfW : Set.MapsTo f O W)
    (hbij : ∀ p ∈ O, Function.Bijective (fderiv ℝ f p)) :
    JHolomorphic.IsAlmostComplexOn
        (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) O ∧
      (∀ (U : Set ℂ) (u : ℂ → F), Set.MapsTo u U O → (∀ z ∈ U, DifferentiableAt ℝ u z) →
        JHolomorphic.IsJHolomorphicOn J U (fun z => f (u z)) →
        JHolomorphic.IsJHolomorphicOn
          (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) U u) ∧
      ∀ p ∈ O, ∀ L : Submodule ℝ F,
        IsCompl (L.map (fderiv ℝ f p : F →ₗ[ℝ] E))
          ((L.map (fderiv ℝ f p : F →ₗ[ℝ] E)).map (J (f p) : E →ₗ[ℝ] E)) →
        IsCompl L (L.map (((fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p)) :
          F →L[ℝ] F) : F →ₗ[ℝ] F)) := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hCLE : ∀ p ∈ O, ∃ Lp : F ≃L[ℝ] E, (Lp : F →L[ℝ] E) = fderiv ℝ f p := by
    intro p hp
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ f p : F →ₗ[ℝ] E) (hbij p hp)).toContinuousLinearEquiv,
      ?_⟩
    ext y
    rfl
  have hfd : ∀ p ∈ O, DifferentiableAt ℝ f p := fun p hp =>
    (hf.differentiableOn (by simp) p hp).differentiableAt (hO.mem_nhds hp)
  have hJsq : ∀ y ∈ W, ∀ x, J y (J y x) = -x := by
    intro y hy x
    have := congrArg (fun T : E →L[ℝ] E => T x) (hJ.2.2 y hy)
    simpa using this
  refine ⟨⟨hO, ?_, ?_⟩, ?_, ?_⟩
  · -- smoothness
    have hD : ContDiffOn ℝ ∞ (fun p => fderiv ℝ f p) O :=
      hf.fderiv_of_isOpen hO (le_of_eq (by norm_cast))
    have hinv : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ f p).inverse) O := by
      intro p hp
      obtain ⟨Lp, hLp⟩ := hCLE p hp
      have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ f p) := by
        rw [← hLp]; exact contDiffAt_map_inverse Lp
      exact h1.comp_contDiffWithinAt p (hD p hp)
    exact hinv.clm_comp ((hJ.2.1.comp hf hfW).clm_comp hD)
  · -- square is -1
    intro p hp
    obtain ⟨Lp, hLp⟩ := hCLE p hp
    beta_reduce
    rw [← hLp, ContinuousLinearMap.inverse_equiv]
    ext x
    simp [hJsq _ (hfW hp)]
  · -- holomorphy
    intro U u hu hud hhol z hz
    refine ⟨hud z hz, ?_⟩
    obtain ⟨Lp, hLp⟩ := hCLE (u z) (hu hz)
    obtain ⟨-, h0⟩ := hhol z hz
    have hchain : fderiv ℝ (fun z => f (u z)) z = (fderiv ℝ f (u z)).comp (fderiv ℝ u z) :=
      fderiv_comp (g := f) (f := u) z (hfd _ (hu hz)) (hud z hz)
    have h1 : fderiv ℝ (fun z => f (u z)) z 1 +
        J (f (u z)) (fderiv ℝ (fun z => f (u z)) z Complex.I) = 0 := h0
    rw [hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hLp] at h1
    have h2 := congrArg Lp.symm h1
    rw [map_add, map_zero, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h2
    show fderiv ℝ u z 1 + ((fderiv ℝ f (u z)).inverse.comp ((J (f (u z))).comp
      (fderiv ℝ f (u z)))) (fderiv ℝ u z Complex.I) = 0
    rw [← hLp, ContinuousLinearMap.inverse_equiv]
    simpa using h2
  · -- total reality
    intro p hp L hL
    obtain ⟨Lp, hLp⟩ := hCLE p hp
    rw [← hLp] at hL ⊢
    rw [ContinuousLinearMap.inverse_equiv]
    set e := Submodule.orderIsoMapComap (Lp.symm.toLinearEquiv) with he
    have h1 : e (L.map ((Lp : F →L[ℝ] E) : F →ₗ[ℝ] E)) = L := by
      rw [he, Submodule.orderIsoMapComap_apply, ← Submodule.map_comp]
      convert Submodule.map_id L
      ext x
      simp
    have h2 : e ((L.map ((Lp : F →L[ℝ] E) : F →ₗ[ℝ] E)).map (J (f p) : E →ₗ[ℝ] E)) =
        L.map ((((Lp.symm : E →L[ℝ] F).comp ((J (f p)).comp (Lp : F →L[ℝ] E))) :
          F →L[ℝ] F) : F →ₗ[ℝ] F) := by
      rw [he, Submodule.orderIsoMapComap_apply, ← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
    have := And.intro (hL.1.map_orderIso e) (hL.2.map_orderIso e)
    rw [h1, h2] at this
    exact ⟨this.1, this.2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (J : E → E →L[ℝ] E) (W : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J W) (f : F → E) (O : Set F) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hfW : Set.MapsTo f O W)
    (hbij : ∀ p ∈ O, Function.Bijective (fderiv ℝ f p)) :
    JHolomorphic.IsAlmostComplexOn
        (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) O ∧
      (∀ (U : Set ℂ) (u : ℂ → F), Set.MapsTo u U O → (∀ z ∈ U, DifferentiableAt ℝ u z) →
        JHolomorphic.IsJHolomorphicOn J U (fun z => f (u z)) →
        JHolomorphic.IsJHolomorphicOn
          (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) U u) ∧
      ∀ p ∈ O, ∀ L : Submodule ℝ F,
        IsCompl (L.map (fderiv ℝ f p : F →ₗ[ℝ] E))
          ((L.map (fderiv ℝ f p : F →ₗ[ℝ] E)).map (J (f p) : E →ₗ[ℝ] E)) →
        IsCompl L (L.map (((fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p)) :
          F →L[ℝ] F) : F →ₗ[ℝ] F)) :=
  isAlmostComplexOn_pullback_of_bijective_fderiv_aux J W hJ f O hO hf hfW hbij
