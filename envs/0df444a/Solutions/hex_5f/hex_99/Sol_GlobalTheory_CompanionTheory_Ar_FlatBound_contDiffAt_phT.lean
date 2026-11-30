-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlatBound.contDiffAt_phT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:44.122093+00:00
-- url     : https://prove2.me/submissions/ba4756c0-da3e-4c4b-aa58-8425933b050d

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_56.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PotentialBoundedPshBoth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlatBound
variable {e : ℕ} {σ : Type} (S : PB.AnSys e σ) (a : σ)
namespace GlobalTheory.CompanionTheory.Ar.FlatBound
theorem _root_.solution {t : ℝ} (ht : 0 < t) (ht' : t ≤ S.t₀) (j : Fin S.A.n) {y : Fin e → ℂ}
    (hy : y ∈ (S.A.chart j).target) : ContDiffAt ℝ 2 (S.phT a t ∘ (S.A.chart j).symm) y := by
  have hs := ((S.reg a).2.2 t ht ht').1 j
  have hmem : (S.A.chart j).target ∩ (S.A.chart j).symm ⁻¹' Set.univ ∈ 𝓝 y := by
    simpa using (S.A.chart j).open_target.mem_nhds hy
  exact (hs.contDiffAt hmem).of_le (by first | exact WithTop.coe_le_coe.mpr le_top | simp)
end GlobalTheory.CompanionTheory.Ar.FlatBound
