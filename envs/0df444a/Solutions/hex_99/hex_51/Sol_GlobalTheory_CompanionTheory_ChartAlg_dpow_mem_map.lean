-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.dpow_mem_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:44:18.831775+00:00
-- url     : https://prove2.me/submissions/d17e1611-4301-4334-847a-5808595d7abb

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Theorems.hex_51.hex_36.Thm_GlobalTheory_CompanionTheory_ChartAlg_dividedPowerFiltration_mul
import Theorems.hex_c7.hex_e8.Thm_GlobalTheory_CompanionTheory_ChartAlg_dpow_mem_pdP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J)
variable {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I)
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution (f : R →+* B) (δ : DividedPowers (I.map f)) (h : IsDPMorphism γ δ f) {x : B}
    (hx : x ∈ I.map f) : ∀ n, δ.dpow n x ∈ (pdP γ n).map f := by
  have gen : ∀ a ∈ I, ∀ n, δ.dpow n (f a) ∈ (pdP γ n).map f := fun a ha n => by
    rw [h.2 a ha]
    exact Ideal.mem_map_of_mem f (dpow_mem_pdP γ n ha)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩ n
    exact gen a ha n
  · intro n
    have := gen 0 I.zero_mem n
    rwa [map_zero] at this
  · intro x y hx hy ihx ihy n
    rw [δ.dpow_add hx hy]
    refine Ideal.sum_mem _ fun k hk => ?_
    have e : k.1 + k.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hk
    have h1 := Ideal.mul_mem_mul (ihx k.1) (ihy k.2)
    rw [← Ideal.map_mul] at h1
    have h2 := Ideal.map_mono (f := f) (dividedPowerFiltration_mul γ k.1 k.2) h1
    rwa [e] at h2
  · intro a x hx ih n
    rw [smul_eq_mul, δ.dpow_mul hx]
    exact Ideal.mul_mem_left _ _ (ih n)
end GlobalTheory.CompanionTheory.ChartAlg
