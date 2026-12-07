-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiffOn_holoDisk_family_of_linearization_onto
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T18:52:50.12003+00:00
-- url     : https://prove2.me/submissions/ddb94bb7-988f-48d7-b131-3160eb4b6d45
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Theorems.hex_6c.hex_3c.Thm_FiniteEnergyPlane_exists_boundary_chart_of_isEmbeddedHoloDisk
import Theorems.hex_8f.hex_5e.Thm_FiniteEnergyPlane_exists_contDiffOn_curve_of_fderiv_surjective
import Theorems.hex_8f.hex_97.Thm_FiniteEnergyPlane_contDiffOn_chartDbarOp_of_isEmbeddedHoloDisk
import Theorems.hex_3b.hex_38.Thm_FiniteEnergyPlane_fderiv_chartDbarOp_diskJet2
import Theorems.hex_2d.hex_89.Thm_FiniteEnergyPlane_surjective_of_apply_diskJet2_eq_linearization
import Theorems.hex_72.hex_d4.Thm_FiniteEnergyPlane_exists_holoDisk_family_of_chartDbarOp_curve
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! Sketch of Hofer (1993) Theorem 17 (the `C^l` family) over the boundary chart, the implicit function
theorem for curves, and the chart Cauchy–Riemann operator on `W^{2,4}_T` (smoothness, derivative,
onto with finite-dimensional kernel, curve of zeros to family). -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem diskLpOrZero_eq_zero_of_eqOn {X : Type*} [NormedAddCommGroup X] (g : ℂ → X)
    (hg : Set.EqOn g 0 (ball 0 1)) : diskLpOrZero g = 0 := by
  unfold diskLpOrZero
  split_ifs with h
  · have hae : g =ᵐ[diskMeasure] (0 : ℂ → X) :=
      (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => hg hz)
    rw [MemLp.toLp_congr h MemLp.zero hae]
    exact MemLp.toLp_zero _
  · rfl

theorem diskJet1_eq_zero_of_eqOn (g : ℂ → V 1) (hg : Set.EqOn g 0 (ball 0 1)) :
    diskJet1 g = 0 := by
  have h1 : Set.EqOn (iteratedFDeriv ℝ 1 g) 0 (ball 0 1) := by
    intro z hz
    have hev : g =ᶠ[𝓝 z] (0 : ℂ → V 1) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => hg hw
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) 1).eq_of_nhds]
    simp
  simp only [diskJet1, diskLpOrZero_eq_zero_of_eqOn g hg, diskLpOrZero_eq_zero_of_eqOn _ h1]
  rfl

theorem exists_linearMap_ker_detect {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : E →L[ℝ] F)
    (hfin : FiniteDimensional ℝ (LinearMap.ker (D : E →ₗ[ℝ] F))) :
    ∃ π₀ : E →ₗ[ℝ] LinearMap.ker (D : E →ₗ[ℝ] F), ∀ x, D x = 0 → π₀ x = 0 → x = 0 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (D : E →ₗ[ℝ] F))
  refine ⟨Submodule.projectionOnto _ C hC, fun x hx hπ => ?_⟩
  have hxK : x ∈ LinearMap.ker (D : E →ₗ[ℝ] F) := hx
  have h1 := Submodule.projectionOnto_apply_left hC ⟨x, hxK⟩
  rw [hπ] at h1
  exact (congrArg Subtype.val h1).symm

theorem exists_contDiffOn_holoDisk_family_of_linearization_onto_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (ξ : ℂ → V 1) (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1))
    (hξb : ∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξk : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = 0)
    (l : ℕ) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u₀ z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0) = ξ z) ∧
      ∀ τ ∈ Set.Ioo (-ε) ε, ∃ c : ℝ → ℂ,
        ContDiffOn ℝ ∞ (fun z => Φ (τ, z)) (closedBall 0 1) ∧
        JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Φ (τ, z)) ∧
        Continuous c ∧ ∀ t, c t ∈ ball (0 : ℂ) 1 ∧ Φ (τ, ccwLoop 1 t) = e (c t) := by
  obtain ⟨r, K, Φ, γS, hr, hK, hΦ, hΦ0, hγS, hγSK, hγSb, -⟩ :=
    exists_boundary_chart_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
  have hξT : ξ ∈ diskTangentSections e c₀ := ⟨hξ, hξb⟩
  have hmem : diskJet2 ξ ∈ diskW2p e c₀ :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ξ, hξT, rfl⟩)
  haveI : CompleteSpace (diskW2p e c₀) :=
    (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  haveI : CompleteSpace diskW1p :=
    (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  obtain ⟨εN, hεN, hfN, hf0⟩ :=
    contDiffOn_chartDbarOp_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ Φ r hr
      hΦ fun z hz => (hΦ0 z hz).1
  have hdiff : DifferentiableAt ℝ (chartDbarOp e c₀ Φ (Jtilde H J₀)) 0 :=
    (hfN.contDiffAt (ball_mem_nhds 0 hεN)).differentiableAt (by simp)
  have hDD := fun η hη hm => fderiv_chartDbarOp_diskJet2 H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀
    Φ r hr hΦ hΦ0 hdiff η hη hm
  obtain ⟨hsurj, hfin⟩ :=
    surjective_of_apply_diskJet2_eq_linearization H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ honto
      (fderiv ℝ (chartDbarOp e c₀ Φ (Jtilde H J₀)) 0) hDD
  obtain ⟨δ, hδ, hR⟩ :=
    exists_holoDisk_family_of_chartDbarOp_curve H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ Φ γS r K
      hr hK hΦ hΦ0 hγS hγSK hγSb ξ hξT hmem l
  have hk : fderiv ℝ (chartDbarOp e c₀ Φ (Jtilde H J₀)) 0 ⟨_, hmem⟩ = 0 := by
    apply Subtype.ext
    rw [hDD ξ hξT hmem]
    exact diskJet1_eq_zero_of_eqOn _ fun z hz => hξk z hz
  obtain ⟨π₀, hker⟩ := exists_linearMap_ker_detect
    (fderiv ℝ (chartDbarOp e c₀ Φ (Jtilde H J₀)) 0) hfin
  obtain ⟨s, hs, γ, hγ, hγ0, hγd, hγt⟩ :=
    exists_contDiffOn_curve_of_fderiv_surjective (chartDbarOp e c₀ Φ (Jtilde H J₀)) (min εN δ)
      (lt_min hεN hδ) (hfN.mono (ball_subset_ball (min_le_left _ _))) hf0 hsurj
      π₀ hker _ hk
  exact hR s γ hs hγ hγ0 hγd fun t ht =>
    ⟨ball_subset_ball (min_le_right _ _) (hγt t ht).1, (hγt t ht).2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀)
    (honto : ∀ f : ℂ → V 1, ContDiffOn ℝ ∞ f (closedBall 0 1) →
      ∃ ξ : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) ∧
        (∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = f z)
    (ξ : ℂ → V 1) (hξ : ContDiffOn ℝ ∞ ξ (closedBall 0 1))
    (hξb : ∀ t, ξ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)))
    (hξk : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • ξ) z) 0 = 0)
    (l : ℕ) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u₀ z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) (0, z) (1, 0) = ξ z) ∧
      ∀ τ ∈ Set.Ioo (-ε) ε, ∃ c : ℝ → ℂ,
        ContDiffOn ℝ ∞ (fun z => Φ (τ, z)) (closedBall 0 1) ∧
        JHolomorphic.IsJHolomorphicOn (Jtilde H J₀) (ball 0 1) (fun z => Φ (τ, z)) ∧
        Continuous c ∧ ∀ t, c t ∈ ball (0 : ℂ) 1 ∧ Φ (τ, ccwLoop 1 t) = e (c t) :=
  exists_contDiffOn_holoDisk_family_of_linearization_onto_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ honto
    ξ hξ hξb hξk l
