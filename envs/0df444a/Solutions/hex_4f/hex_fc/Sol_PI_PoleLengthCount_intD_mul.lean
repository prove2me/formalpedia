-- Prove2me | solution 1 for PI.PoleLengthCount.intD_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:54:33.921935+00:00
-- url     : https://prove2.me/submissions/62a36ba6-044c-4932-93c3-d428f525dd96

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
import Theorems.hex_f1.hex_cf.Thm_PI_PoleLengthCount_ord_sum_nonneg
import Theorems.hex_1c.hex_e1.Thm_PI_PoleLengthCount_ord_mul_nonneg
import Theorems.hex_49.hex_3a.Thm_PI_HJP_H_mul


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
theorem _root_.solution (hC : Q.InCurve) {f1 f2 : Lw X la G.w} (h1 : IntD G la f1) (h2 : IntD G la f2) :
    IntD G la (f1 * f2) := by
  intro γ
  choose g1 hg1 ho1 using h1
  choose g2 hg2 ho2 using h2
  refine ⟨∑ q ∈ antidiagonal γ, g1 q.1 * g2 q.2, ?_, fun ζ => ?_⟩
  · show _ = PI.HJP.H X la G.w γ (f1 * f2)
    rw [PI.HJP.H_mul]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hg1, hg2]
    rfl
  · rw [map_sum]
    refine ord_sum_nonneg hC ζ _ _ fun q _ => ?_
    rw [map_mul]
    exact ord_mul_nonneg hC ζ (ho1 _ ζ) (ho2 _ ζ)
end PI.PoleLengthCount
