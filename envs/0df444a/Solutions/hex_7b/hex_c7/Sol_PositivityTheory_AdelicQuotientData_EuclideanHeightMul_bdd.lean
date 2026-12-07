-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.EuclideanHeightMul.bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:13:22.798224+00:00
-- url     : https://prove2.me/submissions/bd7ec5b3-a605-43a4-b746-d6ea2eb59b9b

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_6a.hex_8d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_EuclideanHeightMul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open PositivityTheory.AdelicQuotientData.EuclideanHeightMul
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.EuclideanHeightMul
theorem _root_.solution (hpos : ∀ (g : GA E k) ξ, ξ ≠ 0 → 0 < ht g ξ) (g : GA E k) :
    BddBelow (Set.range fun ξ : {ξ : Fin k → E // ξ ≠ 0} => ht g ξ.1) :=
  ⟨0, by rintro _ ⟨ξ, rfl⟩; exact (hpos g ξ.1 ξ.2).le⟩
end PositivityTheory.AdelicQuotientData.EuclideanHeightMul
