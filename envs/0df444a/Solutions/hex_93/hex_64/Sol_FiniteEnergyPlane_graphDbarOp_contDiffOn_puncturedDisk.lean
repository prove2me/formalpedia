-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarOp_contDiffOn_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-13T21:21:34.830582+00:00
-- url     : https://prove2.me/submissions/05970b52-acb4-49e8-87dd-42c06d2d8577
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_49.hex_cd.Thm_FiniteEnergyPlane_graphDbarMap_contDiffOn_puncturedDisk
import Theorems.hex_63.hex_93.Thm_FiniteEnergyPlane_graphDbarMap_mem_cylW1p_puncturedDisk
import Theorems.hex_4f.hex_43.Thm_FiniteEnergyPlane_graphDbarMap_zero_of_isJHolomorphicOn
import Theorems.hex_2b.hex_bc.Thm_FiniteEnergyPlane_contDiffOn_nat_of_linearIsometry_comp
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



/-!
# Kreg 9364cb34: glue
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 1000000 in
theorem graphDbarOp_contDiffOn_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ U : Set (Λ × cylW2p Γ₀), IsOpen U ∧ ((p₀, 0) : Λ × cylW2p Γ₀) ∈ U ∧
      ContDiffOn ℝ 1 (graphDbarOp H J Φ Γ₀) U ∧ graphDbarOp H J Φ Γ₀ (p₀, 0) = 0 := by
  obtain ⟨U₁, hU₁, hm₁, hA⟩ := graphDbarMap_contDiffOn_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨U₂, hU₂, hm₂, hB⟩ := graphDbarMap_mem_cylW1p_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  have hop : ∀ q ∈ U₁ ∩ U₂, ((graphDbarOp H J Φ Γ₀ q : cylW1p Γ₀) : CylJet1 Γ₀) =
      graphDbarMap Φ (Jtilde H (J q.1)) Γ₀ (q.2 : CylJet2 Γ₀) := fun q hq => by
    rw [graphDbarOp, dif_pos (hB q hq.2)]
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hm₁, hm₂⟩, ?_, ?_⟩
  · haveI : CompleteSpace (cylW1p Γ₀) :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have h1 : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞)
        ((cylW1p Γ₀).subtypeₗᵢ ∘ graphDbarOp H J Φ Γ₀) (U₁ ∩ U₂) := by
      refine (hA.mono Set.inter_subset_left).congr fun q hq => ?_
      exact hop q hq
    simpa using contDiffOn_nat_of_linearIsometry_comp 1 (cylW1p Γ₀).subtypeₗᵢ
      (hU₁.inter hU₂) h1
  · refine Subtype.ext ?_
    rw [hop _ ⟨hm₁, hm₂⟩]
    obtain ⟨hc, R, hR, hsm, hbij, hΦ0, -, -⟩ := hΦ
    have hcp := hcomp p₀ hp₀
    obtain ⟨hac, -⟩ := jtilde_isAlmostComplexOn H hH (J p₀) hcp
    obtain ⟨-, -, hne, hhol, -⟩ := hu₀
    have hsub : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) :=
      fun z hz => ⟨ball_subset_ball hR.le hz.1, hz.2⟩
    have hcl : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
      fun z hz => ⟨ball_subset_closedBall hz.1, hz.2⟩
    have hO : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) :=
      (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball
    have hz0 : ((0 : cylW2p Γ₀) : CylJet2 Γ₀) = 0 := rfl
    show graphDbarMap Φ (Jtilde H (J p₀)) Γ₀ ((0 : cylW2p Γ₀) : CylJet2 Γ₀) = 0
    rw [hz0]
    refine graphDbarMap_zero_of_isJHolomorphicOn Φ _ Γ₀ u₀ (fun z hz => ⟨?_, ?_⟩)
      (fun z hz => hΦ0 z (hcl z hz)) (fun z hz => hac.2.2 (u₀ z) (hne z (hcl z hz))) hhol
    · have hmem : ((z, 0) : ℂ × ℂ) ∈ (ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c :=
        ⟨hsub z hz, mem_ball_self hc⟩
      exact ((hsm.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp))
    · exact (hbij z (hsub z hz) 0 (mem_ball_self hc)).2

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
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ U : Set (Λ × cylW2p Γ₀), IsOpen U ∧ ((p₀, 0) : Λ × cylW2p Γ₀) ∈ U ∧
      ContDiffOn ℝ 1 (graphDbarOp H J Φ Γ₀) U ∧ graphDbarOp H J Φ Γ₀ (p₀, 0) = 0 :=
  graphDbarOp_contDiffOn_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
