-- Prove2me | solution 1 for FiniteEnergyPlane.exists_straighteningChart_of_injective_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T00:41:28.62995+00:00
-- url     : https://prove2.me/submissions/3e4535ef-6e9f-428d-b56b-ee77f6896261

import Mathlib



/-! FLAT: a local chart of the ambient space that straightens an immersion. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem exists_straighteningChart_of_injective_fderiv_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (y₀ : F) (hy₀ : y₀ ∈ U) (hinj : Function.Injective (fderiv ℝ f y₀)) :
    ∃ (A : F →L[ℝ] E) (Φ Ψ : E → E) (S T : Set E),
      Function.Injective A ∧ IsOpen S ∧ IsOpen T ∧ A y₀ ∈ S ∧
      ContDiffOn ℝ ∞ Φ S ∧ ContDiffOn ℝ ∞ Ψ T ∧ Set.MapsTo Φ S T ∧ Set.MapsTo Ψ T S ∧
      (∀ x ∈ S, Ψ (Φ x) = x) ∧ (∀ x ∈ T, Φ (Ψ x) = x) ∧
      (∀ x ∈ S, Function.Bijective (fderiv ℝ Φ x)) ∧
      ∀ y : F, A y ∈ S → y ∈ U ∧ Φ (A y) = f y ∧ (fderiv ℝ Φ (A y)).comp A = fderiv ℝ f y := by
  classical
  set A : F →L[ℝ] E := fderiv ℝ f y₀ with hA
  -- a continuous left inverse of `A`
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (A : F →ₗ[ℝ] E)
    (LinearMap.ker_eq_bot.2 hinj)
  set P : E →L[ℝ] F := LinearMap.toContinuousLinearMap g with hP
  have hPA : ∀ y, P (A y) = y := fun y => by
    have := congrArg (fun h : F →ₗ[ℝ] F => h y) hg
    simpa [hP] using this
  set S₀ : Set E := P ⁻¹' U with hS₀
  have hS₀o : IsOpen S₀ := hU.preimage P.continuous
  set Φ : E → E := fun x => f (P x) + (x - A (P x)) with hΦ
  have hfd : ∀ y ∈ U, HasFDerivAt f (fderiv ℝ f y) y := fun y hy =>
    ((hf.differentiableOn (by simp)) y hy).differentiableAt (hU.mem_nhds hy) |>.hasFDerivAt
  have hΦd : ∀ x ∈ S₀, HasFDerivAt Φ
      ((fderiv ℝ f (P x)).comp P + (ContinuousLinearMap.id ℝ E - A.comp P)) x := by
    intro x hx
    have h1 : HasFDerivAt (fun x => f (P x)) ((fderiv ℝ f (P x)).comp P) x :=
      (hfd (P x) hx).comp x P.hasFDerivAt
    have h2 : HasFDerivAt (fun x : E => x - A (P x)) (ContinuousLinearMap.id ℝ E - A.comp P) x :=
      (hasFDerivAt_id x).sub ((A.comp P).hasFDerivAt)
    exact h1.add h2
  have hΦs : ContDiffOn ℝ ∞ Φ S₀ := by
    have h1 : ContDiffOn ℝ ∞ (fun x => f (P x)) S₀ :=
      hf.comp P.contDiff.contDiffOn (fun x hx => hx)
    have h2 : ContDiff ℝ ∞ (fun x : E => x - A (P x)) := contDiff_id.sub (A.comp P).contDiff
    exact h1.add h2.contDiffOn
  set x₀ : E := A y₀ with hx₀
  have hx₀S : x₀ ∈ S₀ := by simp [hS₀, hx₀, hPA, hy₀]
  have hD0 : (fderiv ℝ f (P x₀)).comp P + (ContinuousLinearMap.id ℝ E - A.comp P) =
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) := by
    rw [hx₀, hPA, ← hA]; ext x; simp
  have hΦ0 : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x₀ := by
    rw [← hD0]; exact hΦd x₀ hx₀S
  have hΦc : ContDiffAt ℝ ∞ Φ x₀ := hΦs.contDiffAt (hS₀o.mem_nhds hx₀S)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := hΦc.toOpenPartialHomeomorph Φ hΦ0 hn with he
  have hecoe : (e : E → E) = Φ := rfl
  -- the open set where the derivative is invertible
  have hfdc : ContinuousOn (fderiv ℝ Φ) S₀ := hΦs.continuousOn_fderiv_of_isOpen hS₀o (by simp)
  set S : Set E := e.source ∩ (S₀ ∩ (fun x => (fderiv ℝ Φ x).det) ⁻¹' {0}ᶜ) with hS
  have hSo : IsOpen S :=
    e.open_source.inter ((ContinuousLinearMap.continuous_det.comp_continuousOn hfdc).isOpen_inter_preimage
      hS₀o isOpen_compl_singleton)
  have hbij : ∀ x ∈ S, Function.Bijective (fderiv ℝ Φ x) := by
    intro x hx
    have hdet : (fderiv ℝ Φ x).det ≠ 0 := hx.2.2
    have hu : IsUnit ((fderiv ℝ Φ x : E →ₗ[ℝ] E)) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    exact (Module.End.isUnit_iff _).1 hu
  have hx₀S' : x₀ ∈ S := by
    refine ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hΦc hΦ0 hn, hx₀S, ?_⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [(hΦ0).fderiv]
    show ¬ LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 0
    rw [LinearMap.det_id]; exact one_ne_zero
  set T : Set E := e.target ∩ e.symm ⁻¹' S with hT
  have hTo : IsOpen T := e.isOpen_inter_preimage_symm hSo
  refine ⟨A, Φ, e.symm, S, T, ?_, hSo, hTo, hx₀S', ?_, ?_, ?_, ?_, ?_, ?_, hbij, ?_⟩
  · intro a b hab
    have := congrArg P hab
    rwa [hPA, hPA] at this
  · exact hΦs.mono fun x hx => hx.2.1
  · intro y hy
    have hyS : e.symm y ∈ S := hy.2
    have hcd : ContDiffAt ℝ ∞ Φ (e.symm y) := hΦs.contDiffAt (hS₀o.mem_nhds hyS.2.1)
    have hd := hΦd _ hyS.2.1
    set L := LinearEquiv.ofBijective (fderiv ℝ Φ (e.symm y) : E →ₗ[ℝ] E) (hbij _ hyS) with hL
    set Lc : E ≃L[ℝ] E := L.toContinuousLinearEquiv with hLc
    have hd' : HasFDerivAt Φ (Lc : E →L[ℝ] E) (e.symm y) := by
      have : (Lc : E →L[ℝ] E) = fderiv ℝ Φ (e.symm y) := by ext v; rfl
      rw [this]; exact hd.differentiableAt.hasFDerivAt
    exact (e.contDiffAt_symm hy.1 hd' hcd).contDiffWithinAt
  · intro x hx
    refine ⟨e.map_source hx.1, ?_⟩
    simp only [Set.mem_preimage]
    rw [← hecoe, e.left_inv hx.1]; exact hx
  · intro y hy; exact hy.2
  · intro x hx; rw [← hecoe]; exact e.left_inv hx.1
  · intro y hy; rw [← hecoe]; exact e.right_inv hy.1
  · intro y hy
    have hyU : y ∈ U := by simpa [hS₀, hPA] using hy.2.1
    refine ⟨hyU, by simp [hΦ, hPA], ?_⟩
    rw [(hΦd _ hy.2.1).fderiv]
    ext v
    simp [hPA]

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (y₀ : F) (hy₀ : y₀ ∈ U) (hinj : Function.Injective (fderiv ℝ f y₀)) :
    ∃ (A : F →L[ℝ] E) (Φ Ψ : E → E) (S T : Set E),
      Function.Injective A ∧ IsOpen S ∧ IsOpen T ∧ A y₀ ∈ S ∧
      ContDiffOn ℝ ∞ Φ S ∧ ContDiffOn ℝ ∞ Ψ T ∧ Set.MapsTo Φ S T ∧ Set.MapsTo Ψ T S ∧
      (∀ x ∈ S, Ψ (Φ x) = x) ∧ (∀ x ∈ T, Φ (Ψ x) = x) ∧
      (∀ x ∈ S, Function.Bijective (fderiv ℝ Φ x)) ∧
      ∀ y : F, A y ∈ S → y ∈ U ∧ Φ (A y) = f y ∧ (fderiv ℝ Φ (A y)).comp A = fderiv ℝ f y :=
  exists_straighteningChart_of_injective_fderiv_aux f U hU hf y₀ hy₀ hinj
