-- Prove2me | solution 1 for FiniteEnergyPlane.exists_embedded_fastPlane_of_spanningDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T12:10:01.843433+00:00
-- url     : https://prove2.me/submissions/4503f2ac-007e-401e-9c6b-aeb178aad147
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_d3.hex_b5.Thm_FiniteEnergyPlane_exists_embeddedHoloDisk_near_elliptic
import Theorems.hex_43.hex_65.Thm_FiniteEnergyPlane_exists_xiClose_forall_not_puncturedDisk
import Theorems.hex_39.hex_a1.Thm_FiniteEnergyPlane_exists_seq_disk_tendsto_trivialCylinder
import Theorems.hex_78.hex_4e.Thm_FiniteEnergyPlane_energy_le_diskArea
import Theorems.hex_ba.hex_ec.Thm_FiniteEnergyPlane_exists_rescaled_limit_of_tendsto_trivialCylinder
import Theorems.hex_84.hex_42.Thm_FiniteEnergyPlane_piDs_ne_zero_of_tendsto_trivialCylinder
import Theorems.hex_2d.hex_70.Thm_FiniteEnergyPlane_isFastPlane_and_isEmbeddedPlane_of_rescaled_limit



/-! Sketch of the SFT XIII goal over milestones 7, 10, 13, 6, 14, 15 and the child
`isFastPlane_and_isEmbeddedPlane_of_rescaled_limit`. -/
namespace FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem exists_embedded_fastPlane_of_spanningDisk_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsPrime)
    (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀) (C : ℝ)
    (hC : diskArea e < ENNReal.ofReal C)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3) :
    ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧ ∃ u₀ : ℂ → V 1,
      IsFastPlane H J u₀ ∧ IsNondegenerateEnd H u₀ cylInf P 1 ∧ IsEmbeddedPlane u₀ := by
  obtain ⟨e', he', -, -, hC', J₀, hJ₀, k, ε, hε, hnear⟩ :=
    exists_embeddedHoloDisk_near_elliptic H hH P e z₀ he C hC Set.univ Filter.univ_mem
  obtain ⟨⟨ρ, hρ, hz₀⟩, -⟩ := id he'
  obtain ⟨J, hJ, hclose, hno⟩ :=
    exists_xiClose_forall_not_puncturedDisk H hH e' ρ hρ z₀ hz₀ C hQ J₀ hJ₀ k ε hε
  obtain ⟨u₀, hu₀, hdis⟩ := hnear J hJ hclose
  have mono : ∀ {A B : Set ℂ} {Γ : Finset ℂ} {u : ℂ → V 1}, A ⊆ B →
      IsDiskCurve H J e' z₀ A Γ u → IsDiskCurve H J e' z₀ B Γ u := by
    rintro A B Γ u hAB ⟨h₁, h₂, h₃, h₄, h₅, c, h₆, h₇⟩
    exact ⟨h₁, h₂, h₃, h₄, h₅, c, fun t => ⟨hAB (h₆ t).1, (h₆ t).2⟩, h₇⟩
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 ρ := closedBall_subset_ball hρ.2.1
  obtain ⟨u, hu, hdis', hconv⟩ := exists_seq_disk_tendsto_trivialCylinder H hH J hJ P hP e' z₀ he' C hC'
    (fun Q h => (hQ Q h).1) (fun Γ u hΓ hu => hno Γ u hΓ (mono hsub hu)) u₀ hu₀ hdis
  have hfin : ∀ n, IsFiniteEnergyCurve H J (ball 0 1) (u n) := fun n => by
    obtain ⟨⟨-, h₂, h₃, h₄, h₅, -⟩, -⟩ := hu n
    simp only [Finset.coe_empty, Set.diff_empty] at h₂ h₃ h₄ h₅
    exact ⟨h₂.mono ball_subset_closedBall, fun z hz => h₃ z (ball_subset_closedBall hz), h₄, h₅⟩
  have hE : ∀ n, energy H (ball 0 1) (u n) ≤ ENNReal.ofReal C := fun n => by
    have := energy_le_diskArea H hH J hJ P e' z₀ he' ∅ (u n)
      (mono ball_subset_closedBall (hu n).1) (by simp)
    simp only [Finset.coe_empty, Set.diff_empty] at this
    exact this.trans hC'.le
  have hloc : JHolomorphic.TendstoCInftyLocOn u (trivialCylinder P) (ball 0 1 \ {0}) := by
    intro K hK hKc m
    refine ((hconv K (hK.trans (Set.diff_subset_diff_left ball_subset_closedBall)) hKc m).congr
      (Eventually.of_forall fun n x hx => ?_)).congr_right fun x hx => ?_
    all_goals
      rw [← iteratedFDerivWithin_univ]
      refine iteratedFDerivWithin_congr_set ?_ m
      exact eventuallyEq_univ.2 (mem_of_superset (isOpen_ball.mem_nhds (hK hx).1) ball_subset_closedBall)
  obtain ⟨φ, hφ, z, δ, c, Γ, v, hz, hδ, hδ₀, hv, hvf, hvP, hvE, hΓ⟩ :=
    exists_rescaled_limit_of_tendsto_trivialCylinder H hH J hJ P hP C (fun Q h => (hQ Q h).1) u hfin
      hE hloc
  have hpi := piDs_ne_zero_of_tendsto_trivialCylinder H hH J hJ P e' z₀ he' u
    (fun n => (hu n).1) hconv
  obtain ⟨h₁, h₂⟩ := isFastPlane_and_isEmbeddedPlane_of_rescaled_limit H hH J hJ P hP e' z₀ he' C hC' hQ
    u hu hdis' hconv hpi φ hφ z δ c Γ v hz hδ hδ₀ hv hvf hvP hvE hΓ
  exact ⟨J, hJ, v, h₁, hvP, h₂⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (C : ℝ) (hC : diskArea e < ENNReal.ofReal C)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3) :
    ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧ ∃ u₀ : ℂ → V 1,
      IsFastPlane H J u₀ ∧ IsNondegenerateEnd H u₀ cylInf P 1 ∧ IsEmbeddedPlane u₀ :=
  exists_embedded_fastPlane_of_spanningDisk_aux H hH P hP e z₀ he C hC hQ
