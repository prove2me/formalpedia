-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PKEq1.sph_rowint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:06:38.459562+00:00
-- url     : https://prove2.me/submissions/6f7a8f48-f20c-4c75-85bd-534504c08961

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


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
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open scoped ValuativeRel
open scoped ValuativeRel
namespace PositivityTheory.AdelicQuotientData.PKEq1
theorem _root_.solution {w : Pl E} (r : Fin k → w.adicCompletion E) (hr : ∀ c, r c ∈ 𝒪[w.adicCompletion E])
    (M : Matrix (Fin k) (Fin k) (w.adicCompletion E)) (hM : ∀ i j, M i j ∈ 𝒪[w.adicCompletion E]) (c : Fin k) :
    (∑ j, r j * M j c) ∈ 𝒪[w.adicCompletion E] :=
  Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hr j) (hM j c)
end PositivityTheory.AdelicQuotientData.PKEq1
