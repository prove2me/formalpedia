-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.Holo.analytic_pH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:33:32.758004+00:00
-- url     : https://prove2.me/submissions/a4454be1-ec25-477a-b0d7-45420b48e781

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_a8.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFirst
import Definitions.hex_04.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionRegular
import Theorems.hex_a3.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Holo_analytic_pMat
import Theorems.hex_89.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Holo_analytic_mul_entry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Holo
open GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
variable {Ψ : Type} {N j n e : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.Holo
theorem _root_.solution (keep : Ψ × Fin N → Prop) (s : Set (Fin e → ℂ)) (h : Ψ → Matrix (Fin N) (Fin N) ℂ)
    (ε : Fin n ⊕ PIdx j keep ≃ Fin e) (τ : Ψ) (a b : Fin N) :
    AnalyticOnNhd ℂ (fun w => pH keep h ε τ w a b) s := by
  unfold pH
  exact analytic_mul_entry (fun _ => h τ) _ (fun _ _ => analyticOnNhd_const)
    (analytic_pMat keep s ε τ) a b
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Holo
