-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.LogBallEstimates.bddBelow_support_primePowerComponent_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:14:55.789173+00:00
-- url     : https://prove2.me/submissions/6d969b0a-4b31-4d6f-ad84-787f1d8c333b

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_4c.hex_53.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LogBallEstimates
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
theorem _root_.solution {t ε c C : ℝ} (t0 : 0 < t) (t1 : t < 1) (hc : 0 ≤ c) (h : c ≤ C) :
    c * t ^ ε ≤ |C| * min t t⁻¹ ^ ε := by
  rw [min_eq_left (t1.le.trans (one_le_inv₀ t0 |>.2 t1.le))]
  exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self C)) (by positivity)
end PositivityTheory.AdelicQuotientData.LogBallEstimates
