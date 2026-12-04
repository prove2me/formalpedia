-- Prove2me | solution 1 for MultiItemRev.KBundling.lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T06:43:04.993667+00:00
-- url     : https://prove2.me/submissions/5f7e3bc4-e996-40c7-8ce0-1ce314e4fa34

import Mathlib
import Definitions.hex_d1.hex_73.Def_MultiItemRev_Decomp_Model
import Definitions.hex_33.hex_94.Def_MultiItemRev_KSeparate_Model
import Theorems.hex_d4.hex_11.Thm_MultiItemRev_KSeparate_lemma_20

open MeasureTheory
open scoped NNReal ENNReal
namespace MultiItemRev.KBundling

theorem _root_.solution (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (r : ℝ≥0) :
    MultiItemRev.Decomp.Rev1 ν ≤ (r : ℝ≥0∞) ↔
      MultiItemRev.KSeparate.StochDominated ν (MultiItemRev.KSeparate.erLaw.map (fun t => r * t)) := by
  first
  | exact ⟨(fun hh1 => (((MultiItemRev.KSeparate.lemma_20 ν r)).mp hh1)), (fun hh2 => hh1)⟩
  | (intros; exact ⟨(fun hh1 => (((MultiItemRev.KSeparate.lemma_20 ν r)).mp hh1)), (fun hh2 => hh1)⟩)
  | (apply MultiItemRev.KSeparate.lemma_20 <;> first | assumption | infer_instance)

end MultiItemRev.KBundling
