-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.ExponentialDecomposition.exp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:29.62048+00:00
-- url     : https://prove2.me/submissions/d5386199-4413-436f-b506-82d2dd2044fc

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_27.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ExponentialDecomposition
import Theorems.hex_4e.hex_cf.Thm_PositivityTheory_AdelicQuotientData_ExponentialDecomposition_torusPow_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_38.hex_93.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_torusPow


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
open PositivityTheory.AdelicQuotientData.ExponentialDecomposition
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
namespace PositivityTheory.AdelicQuotientData.ExponentialDecomposition
theorem _root_.solution : Iwasawa.iwasawaExponent F n 1 = 0 := by
  have := Iwasawa.iwasawaExponent_torusPow F n 0
  rwa [torusPow_zero] at this
end PositivityTheory.AdelicQuotientData.ExponentialDecomposition
