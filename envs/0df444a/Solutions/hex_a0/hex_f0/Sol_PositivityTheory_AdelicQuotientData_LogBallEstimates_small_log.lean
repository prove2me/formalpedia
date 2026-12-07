-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.LogBallEstimates.small_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:48:16.596975+00:00
-- url     : https://prove2.me/submissions/98189397-2eba-41b9-b26a-ba2b6185c2ca

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_4c.hex_53.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LogBallEstimates
import Theorems.hex_19.hex_c9.Thm_PositivityTheory_AdelicQuotientData_LogBallEstimates_neg_log_le
import Theorems.hex_f7.hex_dc.Thm_PositivityTheory_AdelicQuotientData_LogBallEstimates_small_power_bound
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.LogBallEstimates
namespace PositivityTheory.AdelicQuotientData.LogBallEstimates
theorem _root_.solution {t b ε c C : ℝ} (t0 : 0 < t) (t1 : t < 1) (hε : 0 < ε) (hb : 2 * ε ≤ b + 1)
    (hc : 0 ≤ c) (h : c ≤ C * t) : c * t ^ b * |Real.log t| ≤ |C| * (1 + ε⁻¹) * min t t⁻¹ ^ ε := by
  rw [min_eq_left (t1.le.trans (one_le_inv₀ t0 |>.2 t1.le))]
  have h1 := small_power_bound t0 t1 hε hb hc h
  have hl : |Real.log t| ≤ t ^ (-ε) / ε := by
    rw [abs_of_neg (Real.log_neg t0 t1)]; exact neg_log_le t0 hε
  have e : t ^ (2 * ε) * (t ^ (-ε) / ε) = t ^ ε * ε⁻¹ := by
    rw [mul_div_assoc', ← Real.rpow_add t0, div_eq_mul_inv]; ring_nf
  have h3 : 0 ≤ |C| * t ^ ε := by positivity
  calc c * t ^ b * |Real.log t| ≤ |C| * t ^ (2 * ε) * (t ^ (-ε) / ε) := by
        gcongr
    _ = |C| * t ^ ε * ε⁻¹ := by rw [mul_assoc, e]; ring
    _ ≤ |C| * t ^ ε + |C| * t ^ ε * ε⁻¹ := by linarith
    _ = |C| * (1 + ε⁻¹) * t ^ ε := by ring
end PositivityTheory.AdelicQuotientData.LogBallEstimates
