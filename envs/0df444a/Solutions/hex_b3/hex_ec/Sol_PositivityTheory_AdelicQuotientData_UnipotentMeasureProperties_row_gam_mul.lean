-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.row_gam_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:09.03202+00:00
-- url     : https://prove2.me/submissions/61736277-a06c-45d4-a43b-637206a279c3

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_49.hex_9b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentMeasureProperties
import Theorems.hex_ed.hex_d7.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_row_of_one
import Theorems.hex_91.hex_cc.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_gam_spec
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
open PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
variable {R : Type} [CommRing R] {k : ℕ}
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
theorem _root_.solution {j : ℕ} (hjk : j ≤ k) {p : GL (Fin k) E} (hp : IsMir (j - 1) p) (ξ : RowT E k j)
    (i c : Fin k) (hi : (i : ℕ) + 1 = j) : (p * gam ξ).val i c = ξ.1 c := by
  rw [row_of_one (fun l => hp i l (Or.inl (by omega))) c]
  exact (gam_spec hjk ξ).2 i c hi
end PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
