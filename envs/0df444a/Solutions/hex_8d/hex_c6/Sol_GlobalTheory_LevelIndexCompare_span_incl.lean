-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.span_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:17:53.383454+00:00
-- url     : https://prove2.me/submissions/927d3470-c35f-405f-ac31-8fad3b8c0637

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_d0.hex_34.Thm_Formalism_BasicNotions_D7_intW_dvr
import Theorems.hex_1b.hex_29.Thm_Formalism_BasicNotions_D7_intW_frac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.LevelIndexCompare
theorem _root_.solution (w : D.what₂.places.Pl) : Submodule.span D.what₂.LL (Set.range (incl D u w)) = ⊤ := by
  haveI := D.intW_dvr w
  haveI := D.intW_frac w
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have h1 : x ∈ Submodule.span D.what₂.LL (((D.fm u).S 0 w : Set (LT.Vl D u 0))) := by
    have h0 : x ∈ Submodule.span D.what₂.LL (((D.fm u).lat 0).L : Set (LT.Vl D u 0)) := by
      rw [((D.fm u).lat_good 0).2.2]; trivial
    exact Submodule.span_mono Submodule.subset_span h0
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (LT.Ow D w)) D.what₂.LL _ x h1
  rw [Submodule.span_eq] at ht
  have ht0 : ((t : LT.Ow D w) : D.what₂.LL) ≠ 0 := fun h0 => nonZeroDivisors.coe_ne_zero t (Subtype.ext h0)
  have hm : (t : LT.Ow D w) • x ∈ LT.Sram D u w := ⟨ht, (D.fm u).ramSub.smul_mem ((t : LT.Ow D w) : D.what₂.LL) hx⟩
  have : (⟨x, hx⟩ : (D.fm u).ramSub) = ((t : LT.Ow D w) : D.what₂.LL)⁻¹ • incl D u w ⟨_, hm⟩ := by
    apply Subtype.ext
    show x = ((t : LT.Ow D w) : D.what₂.LL)⁻¹ • (((t : LT.Ow D w) : D.what₂.LL) • x)
    rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
end GlobalTheory.LevelIndexCompare
