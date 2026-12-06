-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks.blkU_apply_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:25:01.229515+00:00
-- url     : https://prove2.me/submissions/ef7b9365-22b6-4ed3-b5c7-e99601c39f90

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquiv
import Definitions.hex_45.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TransformEmbeddingBlocks
import Theorems.hex_66.hex_d1.Thm_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_blkU_apply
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
theorem _root_.solution {R : Type} [CommRing R] {a r n : ℕ} (x : UnipotentBlockColumnIndex a r n → R) (i c : Fin a)
    (h : ∀ t : UnipotentBlockColumnIndex a r n, ¬ (t.1.1 = i ∧ t.1.2 = c)) :
    (blkU x).val i c = (1 : Matrix (Fin a) (Fin a) R) i c := by
  rw [blkU_apply, Finset.sum_eq_zero, add_zero]
  intro t _
  rw [if_neg (h t)]
end PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
