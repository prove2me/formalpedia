-- Prove2me | solution 1 for IdentifiableAlignment.identifiable_iff_symmetry_breaking
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:05:37.78836+00:00
-- url     : https://prove2.me/submissions/faa95e83-3498-4205-9084-7616784cb042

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
    (∀ T : Za → Zb, IsMMIso (latentLaw P fa) (latentLaw P fb) T ↔
      ∃ S : M → M, IsSymmetry P S ∧ T = ⇑fb.symm ∘ S ∘ ⇑fa) ∧
    ((∀ T : Za → Zb, IsMMIso (latentLaw P fa) (latentLaw P fb) T → T = alignMap fa fb) ↔
      SymmetryBreaking P) := by
  classical
  have H : Isometry (⇑fa) ∧ Isometry (⇑fb) := by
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
  have hia : Isometry (⇑fa.symm) := fun x y => by
    rw [← H.1.edist_eq]; simp
  have hib : Isometry (⇑fb.symm) := fun x y => by
    rw [← H.2.edist_eq]; simp
  have ma : (latentLaw P fa).map fa = P := by
    unfold latentLaw
    rw [Measure.map_map fa.continuous.measurable fa.symm.continuous.measurable]
    simpa [Function.comp_def] using (Measure.map_id (μ := P))
  have mb : (latentLaw P fb).map fb = P := by
    unfold latentLaw
    rw [Measure.map_map fb.continuous.measurable fb.symm.continuous.measurable]
    simpa [Function.comp_def] using (Measure.map_id (μ := P))
  have conj (T : Za → Zb) : IsMMIso (latentLaw P fa) (latentLaw P fb) T ↔
      ∃ S : M → M, IsSymmetry P S ∧ T = ⇑fb.symm ∘ S ∘ ⇑fa := by
    constructor
    · rintro ⟨bij, hi, hm⟩
      refine ⟨⇑fb ∘ T ∘ ⇑fa.symm, ⟨fb.bijective.comp (bij.comp fa.symm.bijective),
        H.2.comp (hi.comp hia), ?_⟩, ?_⟩
      · rw [← Measure.map_map fb.continuous.measurable (hi.continuous.measurable.comp fa.symm.continuous.measurable),
          ← Measure.map_map hi.continuous.measurable fa.symm.continuous.measurable]
        change ((latentLaw P fa).map T).map fb = P
        rw [hm, mb]
      · ext x
        simp [Function.comp_def]
    · rintro ⟨S, ⟨bij, hi, hm⟩, rfl⟩
      refine ⟨fb.symm.bijective.comp (bij.comp fa.bijective), hib.comp (hi.comp H.1), ?_⟩
      rw [← Measure.map_map fb.symm.continuous.measurable (hi.continuous.measurable.comp fa.continuous.measurable),
          ← Measure.map_map hi.continuous.measurable fa.continuous.measurable, ma, hm]
      rfl
  refine ⟨conj, ?_⟩
  constructor
  · intro h S hs
    have eqn := h _ ((conj _).mpr ⟨S,hs,rfl⟩)
    funext x
    have e := congrArg (fun f : Za → Zb => fb (f (fa.symm x))) eqn
    simpa [alignMap, Function.comp_def] using e
  · intro h T ht
    obtain ⟨S,hs,rfl⟩ := (conj T).mp ht
    rw [h S hs]
    rfl

end IdentifiableAlignment
