-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh.blockDiag_transvection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:36:47.089143+00:00
-- url     : https://prove2.me/submissions/2088cb21-4f89-4690-8d20-289b38f452e1

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticSpaceNonempty
import Definitions.hex_e5.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijective
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbit
import Definitions.hex_f6.hex_29.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointInMultiprojectivePoints
import Definitions.hex_28.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionThirdStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_c6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietyFirstStatement
import Definitions.hex_55.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionFifth
import Theorems.hex_3c.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_LcFam_isBlockDiag_elem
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh
variable {N j : ℕ} {ca cb : Fin N}
theorem _root_.solution (hb : ((cb : ℕ) < N - j ↔ (ca : ℕ) < N - j)) (t : ℂ) :
    IsBlockDiag j (1 + Matrix.single cb ca t : Matrix (Fin N) (Fin N) ℂ) := by
  first
  | exact (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.LcFam.isBlockDiag_elem ⟨(fun hh1 => ((hb).mp hh1)), (fun hh2 => ((hb).mpr ((hb).mp hh1)))⟩ t)
  | (intros; exact (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.LcFam.isBlockDiag_elem ⟨(fun hh1 => ((hb).mp hh1)), (fun hh2 => ((hb).mpr ((hb).mp hh1)))⟩ t))
  | (apply GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.LcFam.isBlockDiag_elem <;> first | assumption | infer_instance)
