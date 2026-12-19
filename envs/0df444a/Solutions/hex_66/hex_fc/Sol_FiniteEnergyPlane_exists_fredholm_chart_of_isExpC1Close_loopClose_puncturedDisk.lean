-- Prove2me | solution 1 for FiniteEnergyPlane.exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T08:07:06.338342+00:00
-- url     : https://prove2.me/submissions/e6fde5ef-7627-4bda-8746-f99e2b901819
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_28.hex_8d.Thm_FiniteEnergyPlane_exists_isGraphChart_lift_puncturedDisk
import Theorems.hex_23.hex_e0.Thm_FiniteEnergyPlane_graphDbarOp_capture_of_isExpC1Close_loopClose_puncturedDisk
import Theorems.hex_93.hex_64.Thm_FiniteEnergyPlane_graphDbarOp_contDiffOn_puncturedDisk
import Theorems.hex_17.hex_69.Thm_FiniteEnergyPlane_graphDbarOp_isFredholm_puncturedDisk
import Theorems.hex_0d.hex_58.Thm_FiniteEnergyPlane_graphDbarOp_fderiv_range_eq_top_puncturedDisk
import Mathlib.MeasureTheory.Measure.SeparableMeasure



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖)
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ (E Z : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (_ : CompleteSpace Z) (U : Set (Λ × E)) (F : Λ × E → Z) (x₀ : E),
      IsOpen U ∧ (p₀, x₀) ∈ U ∧ ContDiffOn ℝ 1 F U ∧ F (p₀, x₀) = 0 ∧
      (fderiv ℝ F (p₀, x₀)).range = ⊤ ∧
      ((fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
      FredholmBanach.index ((fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0 ∧
      ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ W ∈ 𝓝 (p₀, x₀),
        ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
          (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
            HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
          ∃ x : E, (p, x) ∈ W ∧ F (p, x) = 0 := by
  obtain ⟨c, Φ, hΦ, hlift⟩ := exists_isGraphChart_lift_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
  have hcap := graphDbarOp_capture_of_isExpC1Close_loopClose_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ hlift
  obtain ⟨U, hU, hU0, hF, hF0⟩ := graphDbarOp_contDiffOn_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨hfr, hind⟩ := graphDbarOp_isFredholm_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  have hon := graphDbarOp_fderiv_range_eq_top_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth hrich p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  have hcard : 1 ≤ (Γ₀.card : ℤ) := by exact_mod_cast hΓ₀.card_pos
  haveI : CompleteSpace (cylW2p Γ₀) := by
    unfold cylW2p; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : CompleteSpace (cylW1p Γ₀) := by
    unfold cylW1p; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : SFinite (cylDiskMeasure Γ₀) := by unfold cylDiskMeasure; infer_instance
  haveI : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  haveI : MeasureTheory.IsSeparable (cylDiskMeasure Γ₀) := inferInstance
  haveI : SecondCountableTopology (CylLp Γ₀ ℂ) := inferInstance
  haveI : SecondCountableTopology (ℂ [×1]→L[ℝ] ℂ) :=
    (continuousMultilinearCurryFin1 ℝ ℂ ℂ).toHomeomorph.secondCountableTopology
  haveI : SecondCountableTopology (CylLp Γ₀ (ℂ [×1]→L[ℝ] ℂ)) := inferInstance
  haveI : SecondCountableTopology (ℂ →L[ℝ] (ℂ [×1]→L[ℝ] ℂ)) :=
    ((ContinuousLinearEquiv.refl ℝ ℂ).arrowCongr
      (continuousMultilinearCurryFin1 ℝ ℂ ℂ).toContinuousLinearEquiv).toHomeomorph.secondCountableTopology
  haveI : SecondCountableTopology (ℂ [×2]→L[ℝ] ℂ) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ).toHomeomorph.secondCountableTopology
  haveI : SecondCountableTopology (CylLp Γ₀ (ℂ [×2]→L[ℝ] ℂ)) := inferInstance
  haveI : SecondCountableTopology (cylW2p Γ₀) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : TopologicalSpace.SeparableSpace (cylW2p Γ₀) := inferInstance
  refine ⟨cylW2p Γ₀, cylW1p Γ₀, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, U, graphDbarOp H J Φ Γ₀, 0, hU, hU0, hF, hF0,
    hon, hfr, by omega, ?_⟩
  intro α hα
  obtain ⟨r₀, hr₀, h⟩ := hcap α hα
  exact ⟨r₀, hr₀, h⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (hrich : ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
      (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
        IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
          omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖)
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1)) :
    ∃ (E Z : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (_ : CompleteSpace Z) (U : Set (Λ × E)) (F : Λ × E → Z) (x₀ : E),
      IsOpen U ∧ (p₀, x₀) ∈ U ∧ ContDiffOn ℝ 1 F U ∧ F (p₀, x₀) = 0 ∧
      (fderiv ℝ F (p₀, x₀)).range = ⊤ ∧
      ((fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ Λ E)).IsFredholm ∧
      FredholmBanach.index ((fderiv ℝ F (p₀, x₀)).comp (ContinuousLinearMap.inr ℝ Λ E)) < 0 ∧
      ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ W ∈ 𝓝 (p₀, x₀),
        ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
          Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
          0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
          (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
          ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
          (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
            HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
          ∃ x : E, (p, x) ∈ W ∧ F (p, x) = 0 :=
  exists_fredholm_chart_of_isExpC1Close_loopClose_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth hrich p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀
