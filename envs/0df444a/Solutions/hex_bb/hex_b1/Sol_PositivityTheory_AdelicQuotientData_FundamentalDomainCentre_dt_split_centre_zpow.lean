-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.FundamentalDomainCentre.dt_split_centre_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:22:45.470486+00:00
-- url     : https://prove2.me/submissions/b04bfbd5-0331-4a81-adb8-a85bba034433

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_36.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_FundamentalDomainCentre
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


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
attribute [local instance] GlobalTheory.CuspRep.CuspidalL2GL.discreteTopology_latticeGL
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
set_option synthInstance.maxHeartbeats 400000
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
theorem _root_.solution (hD : D0) (n : ℤ) :
    Dt (splitCentre E k 1 ^ n) = Real.exp ((k : ℝ) * (Module.finrank ℚ E : ℝ) * (n : ℝ)) := by
  rw [← GlobalTheory.CuspRep.CuspidalL2GL.splitCentre_intCast]
  exact (hD E k).2.2.2.2.2.2.1 n
end PositivityTheory.AdelicQuotientData.FundamentalDomainCentre
