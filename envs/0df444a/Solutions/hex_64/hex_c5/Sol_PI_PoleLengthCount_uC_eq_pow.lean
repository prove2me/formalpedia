-- Prove2me | solution 1 for PI.PoleLengthCount.uC_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:19:59.643442+00:00
-- url     : https://prove2.me/submissions/6df1ac11-e4ee-41ab-a85f-399c20c60a5b

import Definitions.hex_bc.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Vanish
import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_e7.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_ColDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.PoleLengthCount
theorem _root_.solution (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (col : Fin G.N) {k : ℕ}
    (α : Mon (WeightFamilies.dimY D j) k) :
    PoleLengthBounds.uC G la col α.1 = toOsK X la G.w (PoleLengthBounds.wfr G la col) ^ k := by
  have h := α.2
  rw [Finset.Nat.mem_antidiagonalTuple] at h
  rw [PoleLengthBounds.uC, Finset.prod_pow_eq_pow_sum, h]
end PI.PoleLengthCount
