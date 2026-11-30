-- Prove2me | solution 1 for PI.PoleLengthCount.intD_yPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:27:36.32714+00:00
-- url     : https://prove2.me/submissions/2204dbca-ebf6-4f2a-8429-c32a3f50dfcc

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
import Theorems.hex_5b.hex_9a.Thm_PI_PoleLengthCount_intD_prod
import Theorems.hex_31.hex_19.Thm_PI_PoleLengthCount_intD_pow
import Theorems.hex_b0.hex_1b.Thm_PI_PoleLengthCount_intD_sfr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
variable {Q}
namespace PI.PoleLengthCount
theorem _root_.solution (hC : Q.InCurve) (u : Fin G.N → OsK X la G.w) (hu : uSpec G la u)
    (ho : ∀ (ζ : PtsG G la) col, 0 ≤ ord (unifO X la G.N) ζ (u col)) (α : Fin (WeightFamilies.dimY D j) → ℕ) :
    IntD G la (yPow X la G.w α : Lw X la G.w) := by
  have e : (yPow X la G.w α : Lw X la G.w) = ∏ i, (sfr X la G.w i.succ : Lw X la G.w) ^ α i := by
    unfold yPow
    push_cast
    rfl
  rw [e]
  exact intD_prod hC _ _ fun i _ => intD_pow hC (intD_sfr hC u hu ho i.succ) _
end PI.PoleLengthCount
