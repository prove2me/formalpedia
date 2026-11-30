-- Prove2me | solution 1 for IdentifiableAlignment.alignment_map_is_isomorphism
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:05:53.548946+00:00
-- url     : https://prove2.me/submissions/cba4df2a-3950-4c41-a746-cdcd21032728

import Mathlib
import Definitions.hex_29.hex_34.Def_IdentifiableAlignment_Basic

open MeasureTheory ProbabilityTheory Set Filter Topology Bundle
open scoped ENNReal ContDiff Manifold

namespace IdentifiableAlignment

theorem _root_.solution {d : ℕ} [NeZero d] {M Za Zb : Type*}
    [MetricSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : M => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ConnectedSpace M]
    [MetricSpace Za] [ChartedSpace (EuclideanHalfSpace d) Za] [IsManifold (𝓡∂ d) ∞ Za]
    [RiemannianBundle (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Za => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Za] [MeasurableSpace Za] [BorelSpace Za]
    [MetricSpace Zb] [ChartedSpace (EuclideanHalfSpace d) Zb] [IsManifold (𝓡∂ d) ∞ Zb]
    [RiemannianBundle (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ d) ∞ (EuclideanSpace ℝ (Fin d)) (fun x : Zb => TangentSpace (𝓡∂ d) x)]
    [IsRiemannianManifold (𝓡∂ d) Zb] [MeasurableSpace Zb] [BorelSpace Zb]
    (P : Measure M) [IsProbabilityMeasure P] (hP : HasSmoothPosDensity d P)
    (fa : Za ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M) (fb : Zb ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ M)
    (hfa : IsModelCoordinates fa) (hfb : IsModelCoordinates fb) :
    (∀ A : Za → Zb, ⇑fb ∘ A = ⇑fa ↔ A = alignMap fa fb) ∧
    ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (alignMap fa fb) ∧
    (∀ (z : Za) (v w : TangentSpace (𝓡∂ d) z),
      riemInner (alignMap fa fb z) (mfderiv (𝓡∂ d) (𝓡∂ d) (alignMap fa fb) z v)
        (mfderiv (𝓡∂ d) (𝓡∂ d) (alignMap fa fb) z w) = riemInner z v w) ∧
    (latentLaw P fa).map (alignMap fa fb) = latentLaw P fb ∧
    IsMMIso (latentLaw P fa) (latentLaw P fb) (alignMap fa fb) := by
  classical
  have hc : ⇑fb ∘ alignMap fa fb = ⇑fa := by ext z; simp [alignMap]
  have hs : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (alignMap fa fb) := fb.symm.contMDiff.comp fa.contMDiff
  have hm : (latentLaw P fa).map (alignMap fa fb) = latentLaw P fb := by
    unfold latentLaw
    rw [Measure.map_map hs.continuous.measurable fa.symm.continuous.measurable]
    congr 1
    ext x
    simp [alignMap]
  refine ⟨?_, hs, ?_, hm, fb.symm.bijective.comp fa.bijective, ?_, hm⟩
  · intro A
    constructor
    · intro h
      funext z
      exact fb.injective ((congrFun h z).trans (congrFun hc z).symm)
    · rintro rfl
      exact hc
  · intro z v w
    rw [hfb, hfa z]
    have H := fun u => mfderiv_comp_apply z (fb.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) z) u
    change riemInner ((⇑fb ∘ alignMap fa fb) z) _ _ = _
    simp only [← H]
    exact congrArg (fun f : Za → M => riemInner (f z)
      (mfderiv (𝓡∂ d) (𝓡∂ d) f z v) (mfderiv (𝓡∂ d) (𝓡∂ d) f z w)) hc
  · suffices H : Isometry (⇑fa) ∧ Isometry (⇑fb) by
      intro x y
      change edist (alignMap fa fb x) (alignMap fa fb y) = edist x y
      rw [← H.2.edist_eq (alignMap fa fb x) (alignMap fa fb y)]
      simpa [alignMap] using H.1.edist_eq x y
    constructor
    · have speed (c : unitInterval → Za) (hc' : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 c) (t : unitInterval) :
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) (⇑fa ∘ c) t 1‖ₑ = ‖mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1‖ₑ := by
        rw [mfderiv_comp_apply t (fa.mdifferentiable (by simp) _) (hc'.mdifferentiable (by simp) t)]
        apply enorm_eq_iff_norm_eq.mpr
        let v := mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1
        have h := hfa (c t) v v
        let w := mfderiv (𝓡∂ d) (𝓡∂ d) fa (c t) v
        change inner ℝ v v = inner ℝ w w at h
        simp only [real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
      intro x y
      simp only [IsRiemannianManifold.out (I := 𝓡∂ d), Manifold.riemannianEDist]
      apply le_antisymm <;> apply le_iInf <;> intro γ <;> apply le_iInf <;> intro hγ
      · let δ := γ.map fa.continuous
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fa.contMDiff.of_le (by simp)).comp hγ
        refine (iInf₂_le δ hδ).trans ?_
        exact lintegral_mono fun t => (speed γ hγ t).le
      · let δ : Path x y := (γ.map fa.symm.continuous).cast (by simp) (by simp)
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fa.symm.contMDiff.of_le (by simp)).comp hγ
        have he : ⇑fa ∘ ⇑δ = ⇑γ := by funext t; exact fa.apply_symm_apply _
        refine (iInf₂_le δ hδ).trans ?_
        apply lintegral_mono
        intro t
        exact ((speed δ hδ t).symm.trans (congrArg (fun f : unitInterval → M =>
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) f t 1‖ₑ) he)).le
    · have speed (c : unitInterval → Zb) (hc' : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 c) (t : unitInterval) :
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) (⇑fb ∘ c) t 1‖ₑ = ‖mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1‖ₑ := by
        rw [mfderiv_comp_apply t (fb.mdifferentiable (by simp) _) (hc'.mdifferentiable (by simp) t)]
        apply enorm_eq_iff_norm_eq.mpr
        let v := mfderiv (𝓡∂ 1) (𝓡∂ d) c t 1
        have h := hfb (c t) v v
        let w := mfderiv (𝓡∂ d) (𝓡∂ d) fb (c t) v
        change inner ℝ v v = inner ℝ w w at h
        simp only [real_inner_self_eq_norm_sq] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm
      intro x y
      simp only [IsRiemannianManifold.out (I := 𝓡∂ d), Manifold.riemannianEDist]
      apply le_antisymm <;> apply le_iInf <;> intro γ <;> apply le_iInf <;> intro hγ
      · let δ := γ.map fb.continuous
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fb.contMDiff.of_le (by simp)).comp hγ
        refine (iInf₂_le δ hδ).trans ?_
        exact lintegral_mono fun t => (speed γ hγ t).le
      · let δ : Path x y := (γ.map fb.symm.continuous).cast (by simp) (by simp)
        have hδ : ContMDiff (𝓡∂ 1) (𝓡∂ d) 1 δ := (fb.symm.contMDiff.of_le (by simp)).comp hγ
        have he : ⇑fb ∘ ⇑δ = ⇑γ := by funext t; exact fb.apply_symm_apply _
        refine (iInf₂_le δ hδ).trans ?_
        apply lintegral_mono
        intro t
        exact ((speed δ hδ t).symm.trans (congrArg (fun f : unitInterval → M =>
          ‖mfderiv (𝓡∂ 1) (𝓡∂ d) f t 1‖ₑ) he)).le

end IdentifiableAlignment
