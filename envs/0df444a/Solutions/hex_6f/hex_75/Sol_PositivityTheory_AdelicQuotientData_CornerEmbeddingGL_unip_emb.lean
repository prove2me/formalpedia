-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.unip_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:09:02.338127+00:00
-- url     : https://prove2.me/submissions/483a5496-8fe2-41e2-a1a5-455b560a4aa0

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_80.hex_3e.Thm_GroundTheory_Automorphic_Iwasawa_mem_unipotent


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
open PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {k m : ℕ}
  {ι : GL (Fin k) F →* GL (Fin m) F}
namespace PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
theorem _root_.solution (hι : IsEmb ι) (n : GL (Fin k) F) (hn : n ∈ Iwasawa.unipotent F k) :
    ι n ∈ Iwasawa.unipotent F m := by
  rw [Iwasawa.mem_unipotent] at hn ⊢
  obtain ⟨hu, hd⟩ := hn
  refine ⟨fun i c hlt => ?_, fun i => ?_⟩
  · change (ι n).val i c = 0
    rw [hι, embM_apply]
    split_ifs with h
    · exact hu (show (⟨c, h.2⟩ : Fin k) < ⟨i, h.1⟩ from hlt)
    · exact Matrix.one_apply_ne (ne_of_gt hlt)
  · change (ι n).val i i = 1
    rw [hι, embM_apply]
    split_ifs with h
    · exact hd _
    · exact Matrix.one_apply_eq i
end PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
