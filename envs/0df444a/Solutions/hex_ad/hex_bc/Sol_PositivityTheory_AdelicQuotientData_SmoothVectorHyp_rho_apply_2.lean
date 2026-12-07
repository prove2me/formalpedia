-- Prove2me | solution 2 for PositivityTheory.AdelicQuotientData.SmoothVectorHyp.rho_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T13:20:32.475663+00:00
-- url     : https://prove2.me/submissions/51e33bea-99c0-409a-b998-120573452ae7

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_c5.hex_d6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SmoothVectorHyp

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
open PositivityTheory.AdelicQuotientData.SmoothVectorHyp
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
theorem solution (H : Hyp E k) (M : ℕ) (h g : GA E k) (x : XB E k) :
    rho H M h x g = ((wt M (g * h) / wt M g : ℝ) : ℂ) * x (g * h) := by
  exact rfl
