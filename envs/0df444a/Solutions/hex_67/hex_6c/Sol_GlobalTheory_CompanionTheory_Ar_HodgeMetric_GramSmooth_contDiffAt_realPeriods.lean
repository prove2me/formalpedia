-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.contDiffAt_realPeriods
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:26:02.667723+00:00
-- url     : https://prove2.me/submissions/c0c502a9-76ad-44be-9cf2-89aa4aab966a

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
import Theorems.hex_80.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_contDiffAt_period
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
open Matrix Filter Topology GroundTheory.Heights₂.Heights.Regular
open scoped ContDiff
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
theorem _root_.solution {n a : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ)
    (b : Fin g ⊕ Fin g → Λ) {w : Fin n → ℂ} (hw : w ∈ logCover L.a_le) (s i : Fin g ⊕ Fin g) :
    ContDiffAt ℝ ∞ (fun w => realPeriods (fun i => L.P w (b i)) s i) w := by
  have h := contDiffAt_pi.1 (contDiffAt_period L (b i) hw)
  rcases s with k | k
  · exact Complex.reCLM.contDiff.contDiffAt.comp w (h k)
  · exact Complex.imCLM.contDiff.contDiffAt.comp w (h k)
end GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
