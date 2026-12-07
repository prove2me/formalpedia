-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PoissonCutoffAlgebra.psi_nontriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:02.623484+00:00
-- url     : https://prove2.me/submissions/bf72b1b1-d858-4e98-9c3b-30947ccc531a

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_80.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualOfCovolumeOne
import Definitions.hex_73.hex_5a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PoissonCutoffAlgebra
import Theorems.hex_54.hex_82.Thm_PositivityTheory_AdelicQuotientData_PoissonCutoffAlgebra_exists_pl
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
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
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PoissonCutoffAlgebra
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.PoissonCutoffAlgebra
theorem _root_.solution {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) : ∃ a : Ad E, ψ a ≠ 1 := by
  obtain ⟨w⟩ := exists_pl (E := E)
  obtain ⟨y, hy⟩ := hψ.loc w
  exact ⟨_, hy⟩
end PositivityTheory.AdelicQuotientData.PoissonCutoffAlgebra
