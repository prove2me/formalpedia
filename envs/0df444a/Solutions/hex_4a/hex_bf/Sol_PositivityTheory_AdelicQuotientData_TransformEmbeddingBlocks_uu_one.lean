-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks.uu_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:46:57.985052+00:00
-- url     : https://prove2.me/submissions/8cadde56-196a-478c-b1a1-41affd254a2f

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquiv
import Definitions.hex_45.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TransformEmbeddingBlocks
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
open PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
variable {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
theorem _root_.solution {a : ℕ} (j : ℕ) : UU j (1 : GA E a) := by
  refine ⟨fun i c h => ?_, fun i => ?_, fun i c _ => rfl⟩
  · exact Matrix.one_apply_ne (ne_of_gt h)
  · exact Matrix.one_apply_eq i
end PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
