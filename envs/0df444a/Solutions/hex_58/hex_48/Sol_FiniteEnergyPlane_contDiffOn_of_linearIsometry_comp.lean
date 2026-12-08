-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_of_linearIsometry_comp
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-08T16:31:47.420863+00:00
-- url     : https://prove2.me/submissions/c269d866-b440-4b10-a11a-8f5fadbf2c80

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib

open Set Filter Topology
open scoped ContDiff

/-!
# D-N child (codomain restriction): smoothness through a linear isometry

If `ι : S →ₗᵢ E` is a linear isometry from a complete space and `ι ∘ G` is `C^n` on an open set,
then `G` is `C^n` there.
-/


namespace FiniteEnergyPlane

universe u

/-- A linear isometry from a complete space has closed range. -/
lemma DNiso_isClosed_range {S E : Type u} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : S →ₗᵢ[ℝ] E) :
    IsClosed (LinearMap.range ι.toLinearMap : Set E) := by
  have : (LinearMap.range ι.toLinearMap : Set E) = Set.range ι := LinearMap.coe_range _
  rw [this]
  exact ι.isometry.isClosedEmbedding.isClosed_range

lemma DNiso_hasFDerivAt {X S E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : S →ₗᵢ[ℝ] E) {G : X → S} {x : X}
    (hd : DifferentiableAt ℝ (ι ∘ G) x) :
    ∃ L : X →L[ℝ] S, HasFDerivAt G L x ∧
      ι.toContinuousLinearMap.comp L = fderiv ℝ (ι ∘ G) x := by
  set D := fderiv ℝ (ι ∘ G) x
  have hmem : ∀ h, D h ∈ LinearMap.range ι.toLinearMap := by
    intro h
    have hc : HasDerivAt (fun t : ℝ => (ι ∘ G) (x + t • h)) (D h) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
      have h2 : HasFDerivAt (ι ∘ G) D (x + (0 : ℝ) • h) := by simpa using hd.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have ht := hasDerivAt_iff_tendsto_slope.1 hc
    refine (DNiso_isClosed_range ι).mem_of_tendsto ht (Eventually.of_forall fun t => ?_)
    rw [slope_def_module]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact ⟨G (x + t • h), rfl⟩
    · exact ⟨G (x + (0 : ℝ) • h), rfl⟩
  let e := ι.equivRange
  let L : X →L[ℝ] S :=
    (e.symm.toLinearIsometry.toContinuousLinearMap).comp
      (D.codRestrict (LinearMap.range ι.toLinearMap) hmem)
  have he : ∀ y : LinearMap.range ι.toLinearMap, ι (e.symm y) = (y : E) := by
    intro y
    calc ι (e.symm y) = ((e (e.symm y)) : E) := rfl
      _ = y := by rw [e.apply_symm_apply]
  have hL : ∀ h, ι (L h) = D h := fun h => he _
  refine ⟨L, ?_, ContinuousLinearMap.ext hL⟩
  have hD := hd.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hD ⊢
  refine Asymptotics.IsLittleO.of_norm_left ?_
  have hD' := hD.norm_left
  refine hD'.congr_left fun h => ?_
  rw [← ι.norm_map]
  simp only [map_sub, hL]
  rfl

theorem contDiffOn_of_linearIsometry_comp_nat :
    ∀ (n : ℕ) {X S E : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : S →ₗᵢ[ℝ] E) {G : X → S} {U : Set X},
    IsOpen U → ContDiffOn ℝ n (ι ∘ G) U → ContDiffOn ℝ n G U
  | 0, X, S, E, _, _, _, _, _, _, _, ι, G, U, _, h => by
      rw [Nat.cast_zero, contDiffOn_zero] at h ⊢
      exact (ι.isometry.isUniformInducing.isInducing.continuousOn_iff).2 h
  | n + 1, X, S, E, _, _, _, _, _, _, _, ι, G, U, hU, h => by
      have h' := (contDiffOn_succ_iff_fderiv_of_isOpen (n := (n : WithTop ℕ∞)) hU).1 h
      obtain ⟨hdiff, -, hcd⟩ := h'
      have hex : ∀ x ∈ U, ∃ L : X →L[ℝ] S, HasFDerivAt G L x ∧
          ι.toContinuousLinearMap.comp L = fderiv ℝ (ι ∘ G) x := fun x hx =>
        DNiso_hasFDerivAt ι ((hdiff x hx).differentiableAt (hU.mem_nhds hx))
      have hGd : DifferentiableOn ℝ G U := fun x hx =>
        (hex x hx).choose_spec.1.differentiableAt.differentiableWithinAt
      let ιL : (X →L[ℝ] S) →ₗᵢ[ℝ] (X →L[ℝ] E) :=
        { toLinearMap := (ContinuousLinearMap.compL ℝ X S E ι.toContinuousLinearMap).toLinearMap
          norm_map' := fun L => ι.norm_toContinuousLinearMap_comp }
      have hcomp : ContDiffOn ℝ n (ιL ∘ fderiv ℝ G) U := by
        refine hcd.congr fun x hx => ?_
        obtain ⟨L, hL, hLe⟩ := hex x hx
        show ι.toContinuousLinearMap.comp (fderiv ℝ G x) = fderiv ℝ (ι ∘ G) x
        rw [hL.fderiv, hLe]
      have := contDiffOn_of_linearIsometry_comp_nat n ιL hU hcomp
      exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).2 ⟨hGd, by simp, this⟩

/-- **Smoothness through a linear isometry.** -/
theorem contDiffOn_of_linearIsometry_comp_aux {X S E : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : S →ₗᵢ[ℝ] E) {G : X → S} {U : Set X}
    (hU : IsOpen U) (h : ContDiffOn ℝ ∞ (ι ∘ G) U) : ContDiffOn ℝ ∞ G U :=
  contDiffOn_infty.2 fun n => contDiffOn_of_linearIsometry_comp_nat n ι hU (contDiffOn_infty.1 h n)

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff


section SolU

universe u

theorem solution {X S E : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : S →ₗᵢ[ℝ] E) {G : X → S} {U : Set X}
    (hU : IsOpen U) (h : ContDiffOn ℝ ∞ (ι ∘ G) U) : ContDiffOn ℝ ∞ G U :=
  contDiffOn_of_linearIsometry_comp_aux ι hU h

end SolU
