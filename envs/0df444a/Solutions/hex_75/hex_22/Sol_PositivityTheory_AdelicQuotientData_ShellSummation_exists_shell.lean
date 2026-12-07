-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.ShellSummation.exists_shell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:11:56.584787+00:00
-- url     : https://prove2.me/submissions/9a3a2a4b-18b4-435c-84d8-607a52209bdc

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_ca.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_VolumeShellOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open PositivityTheory.AdelicQuotientData.ShellSummation
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.ShellSummation
theorem _root_.solution (a D : ℝ) (ha : 0 < a) (hD : 0 < D) :
    ∃ j : ℤ, Real.exp (a * j) ≤ D ∧ D < Real.exp (a * j) * Real.exp a := by
  refine ⟨⌊Real.log D / a⌋, ?_, ?_⟩
  · have h := Int.floor_le (Real.log D / a)
    rw [le_div_iff₀ ha] at h
    calc Real.exp (a * ⌊Real.log D / a⌋) ≤ Real.exp (Real.log D) :=
          Real.exp_le_exp.mpr (by linarith [mul_comm a (⌊Real.log D / a⌋ : ℝ)])
      _ = D := Real.exp_log hD
  · have h := Int.lt_floor_add_one (Real.log D / a)
    rw [div_lt_iff₀ ha] at h
    rw [← Real.exp_add]
    calc D = Real.exp (Real.log D) := (Real.exp_log hD).symm
      _ < _ := Real.exp_lt_exp.mpr (by linarith [mul_comm a (⌊Real.log D / a⌋ : ℝ)])
end PositivityTheory.AdelicQuotientData.ShellSummation
