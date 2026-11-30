-- Prove2me | solution 1 for PoleLengthBounds.uBall_of_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:53.329309+00:00
-- url     : https://prove2.me/submissions/17300bb8-c8c0-4ba0-8c8c-75238ca114d3

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_9f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_EqZeroOfOrdTop
import Theorems.hex_dc.hex_70.Thm_PoleLengthBounds_ord_uC_eq_zero
import Theorems.hex_7d.hex_ee.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isDVRAt_of_curve
import Theorems.hex_15.hex_32.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_curve
import Theorems.hex_b2.hex_1d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_ballO_iff
import Theorems.hex_e9.hex_0e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ordV_smul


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
open PoleLengthBounds
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PoleLengthBounds
theorem _root_.solution (hCol : Column) : UBall := by
  unfold UBall
  intro D B P j X ka wL wF G la Q S CRm T c hOk hw α b hb
  have hC : Q.InCurve := hOk.2.1
  have hU := isUnif_of_curve Q hC
  have : ∀ ζ : PtsG G la, IsDVRAt ζ := fun ζ => isDVRAt_of_curve Q hC ζ
  unfold LocalPointData.A0 at hb ⊢
  rw [mem_ballO_iff Q.c hU hC.2.2]
  intro ζ
  obtain ⟨jj, hjj⟩ := (hCol G la Q S CRm T c hOk hw ζ).2
  have h1 := (mem_ballO_iff Q.c hU hC.2.2 _).1 (hb jj) ζ
  rw [ordV_smul Q.c ζ hU hC.2.2, ord_uC_eq_zero Q hC ζ jj α hjj, zero_add] at h1
  exact h1
end PoleLengthBounds
