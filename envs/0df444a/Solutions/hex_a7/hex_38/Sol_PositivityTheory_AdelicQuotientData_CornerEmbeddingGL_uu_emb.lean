-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.CornerEmbeddingGL.uu_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:09:04.332664+00:00
-- url     : https://prove2.me/submissions/1a56a2fd-68e0-496d-9870-00a7b154f0bc

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_8a.hex_e5.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CornerEmbeddingGL
import Theorems.hex_72.hex_ea.Thm_PositivityTheory_AdelicQuotientData_CornerEmbeddingGL_embM_castLE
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
open PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
variable {E : Type} [Field E] [NumberField E] {k m : ℕ} {ι : GA E k →* GA E m}
namespace PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
theorem _root_.solution (h : k ≤ m) (hι : IsEmb ι) (n : GA E k) : UU 0 (ι n) ↔ UU 0 n := by
  unfold UU
  rw [hι n]
  constructor
  · rintro ⟨h1, h2, -⟩
    refine ⟨fun i c hc => ?_, fun i => ?_, fun i c hc => absurd hc (Nat.not_lt_zero _)⟩
    · have := h1 (Fin.castLE h i) (Fin.castLE h c) (show ((Fin.castLE h c : Fin m) : ℕ) < (Fin.castLE h i : Fin m) from hc)
      rwa [embM_castLE] at this
    · have := h2 (Fin.castLE h i)
      rwa [embM_castLE] at this
  · rintro ⟨h1, h2, -⟩
    refine ⟨fun i c hc => ?_, fun i => ?_, fun i c hc => absurd hc (Nat.not_lt_zero _)⟩
    · rw [embM_apply]
      split_ifs with hh
      · exact h1 _ _ hc
      · exact Matrix.one_apply_ne (ne_of_gt hc)
    · rw [embM_apply]
      split_ifs with hh
      · exact h2 _
      · exact Matrix.one_apply_eq i
end PositivityTheory.AdelicQuotientData.CornerEmbeddingGL
