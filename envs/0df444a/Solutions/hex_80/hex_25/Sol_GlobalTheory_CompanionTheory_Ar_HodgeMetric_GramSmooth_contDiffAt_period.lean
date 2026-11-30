-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.contDiffAt_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:22.323161+00:00
-- url     : https://prove2.me/submissions/3c393cc0-ae17-41e8-aae6-1f0e819655da

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
import Theorems.hex_e3.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_isOpen_cover
import Theorems.hex_53.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_S7_cca_contDiffOn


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
theorem _root_.solution {n a : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ) (x : Λ)
    {w : Fin n → ℂ} (hw : w ∈ logCover L.a_le) : ContDiffAt ℝ ∞ (fun w => L.P w x) w :=
  ((ReciprocityTheory.ChartRestriction.DS.S7.cca_contDiffOn (isOpen_cover L.a_le) (L.hol x)).contDiffAt
    ((isOpen_cover L.a_le).mem_nhds hw)).restrict_scalars ℝ
end GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
