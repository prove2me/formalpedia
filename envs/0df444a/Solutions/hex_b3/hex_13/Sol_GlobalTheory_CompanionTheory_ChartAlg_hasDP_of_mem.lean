-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartAlg.hasDP_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:56.169276+00:00
-- url     : https://prove2.me/submissions/56b2d13f-a3ac-4af3-86ae-36128d244f1b

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates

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
variable {B : Type} [CommRing B]
namespace GlobalTheory.CompanionTheory.ChartAlg
theorem _root_.solution {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I) (f : R →+* B) {x : B}
    (hx : x ∈ I.map f) : HasDP (I.map f) x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨fun n => f (γ.dpow n a), by simp [γ.dpow_zero ha],
      fun n hn => Ideal.mem_map_of_mem f (γ.dpow_mem hn ha), fun n => ?_⟩
    rw [← map_natCast f, ← map_mul, γ.factorial_mul_dpow_eq_pow ha, map_pow]
  · refine ⟨fun n => if n = 0 then 1 else 0, by simp, fun n hn => by simp [hn], fun n => ?_⟩
    rcases n with _ | n <;> simp
  · rintro x x' _ _ ⟨y, h0, h1, h2⟩ ⟨y', h0', h1', h2'⟩
    refine ⟨fun n => ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, y k.1 * y' k.2, by simp [h0, h0'],
      fun n hn => Ideal.sum_mem _ fun k hk => ?_, fact_sum x x' y y' h2 h2'⟩
    by_cases hk1 : k.1 = 0
    · have hk2 : k.2 ≠ 0 := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hk
        omega
      exact Ideal.mul_mem_left _ _ (h1' _ hk2)
    · exact Ideal.mul_mem_right _ _ (h1 _ hk1)
  · rintro a x _ ⟨y, h0, h1, h2⟩
    refine ⟨fun n => a ^ n * y n, by simp [h0], fun n hn => Ideal.mul_mem_left _ _ (h1 n hn), fun n => ?_⟩
    rw [smul_eq_mul, mul_pow, ← h2 n]
    ring
end GlobalTheory.CompanionTheory.ChartAlg
