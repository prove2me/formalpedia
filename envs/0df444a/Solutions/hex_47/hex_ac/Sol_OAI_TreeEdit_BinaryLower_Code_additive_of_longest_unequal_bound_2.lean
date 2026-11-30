-- Prove2me | solution 2 for OAI.TreeEdit.BinaryLower.Code.additive_of_longest_unequal_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T21:13:47.753209+00:00
-- url     : https://prove2.me/submissions/e0596b8e-2c0a-4ca3-919a-89f4eff7331e

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/CodeAdditive.lean:L66-L108
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.Code.additive_of_longest_unequal_bound. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics
import Definitions.hex_d3.hex_62.Def_OAI_Combinatorics_BinaryEdit_RandomMatching
import Definitions.hex_f0.hex_d4.Def_OAI_Combinatorics_BinaryEdit_SegmentMatchingCount
import Definitions.hex_98.hex_45.Def_OAI_Combinatorics_BinaryEdit_CodeUnionBound
import Definitions.hex_0b.hex_9b.Def_OAI_Combinatorics_BinaryEdit_SegmentCode
import Definitions.hex_82.hex_c3.Def_OAI_Combinatorics_BinaryEdit_CodeAdditive
import Theorems.hex_f6.hex_14.Thm_OAI_TreeEdit_BinaryLower_Code_equal_label_match_count_le

-- ---- from OAI.Combinatorics.BinaryEdit.CodeNumerics ----
namespace OAI

/-! Numerical estimates used in the fixed-length binary conversion. -/

open Filter Asymptotics

namespace TreeEdit.BinaryLower.Code

/-- The equal-label and unequal-label counts combine into the additive
estimate. All quantities are natural cardinalities, so no rounding is hidden. -/
theorem block_counts_to_additive {M P a₀ L r matched equal unequal δ : ℕ}
    (hpartition : matched = equal + unequal)
    (htotal : matched + δ = M * P)
    (hdeficit : r + L = M)
    (hequal : equal ≤ P * L)
    (hunequal : unequal ≤ 200 * δ + 2 * M * a₀) :
    P * r ≤ 201 * δ + 2 * M * a₀ := by
  nlinarith

end TreeEdit.BinaryLower.Code

end OAI

-- ---- from OAI.Combinatorics.BinaryEdit.CodeEqualMatches ----
namespace OAI

/-! Ordered equal-label bit matches can be colored by their ordinal modulo
block width. This avoids the bipartite edge-coloring theorem in the source. -/

namespace TreeEdit.BinaryLower.Code

/-- The same estimate for a selected subset of a larger increasing bit matching.
This is convenient when selecting exactly the equal-label edges. -/
theorem equal_label_subset_card_le {α : Type*} {N P : ℕ} (hP : 0 < P)
    (x y : List α) (f g : Fin N → ℕ) (hf : StrictMono f) (hg : StrictMono g)
    (hfx : ∀ i, f i / P < x.length) (hgy : ∀ i, g i / P < y.length)
    (s : Finset (Fin N))
    (heq : ∀ i ∈ s, x.get ⟨f i / P, hfx i⟩ = y.get ⟨g i / P, hgy i⟩) :
    s.card ≤ P * lcs x y := by
  let e := s.orderEmbOfFin rfl
  exact equal_label_match_count_le hP x y (f ∘ e) (g ∘ e)
    (hf.comp e.strictMono) (hg.comp e.strictMono)
    (fun i => hfx (e i)) (fun i => hgy (e i))
    (fun i => heq (e i) (s.orderEmbOfFin_mem rfl i))

end TreeEdit.BinaryLower.Code

end OAI

-- ---- from OAI.Combinatorics.BinaryEdit.CodeAdditive ----
namespace OAI

/-! The longest encoded matching is partitioned by equality of its
original block labels. Segment separation and the span loss budget bound
the number of unequal-label matches. -/

namespace TreeEdit.BinaryLower.Code

universe u v

/-- Equal-label coloring and the unequal-label estimate, for actual encoded
words and a matching of their longest-common-subsequence length. -/
theorem additive_of_longest_unequal_bound {α : Type u} {β : Type v}
    {M P a₀ : ℕ} (c : α → Word β P) (x y : List α)
    (hx : x.length = M) (hy : y.length = M) (hP : 0 < P)
    (f g : Fin (lcs (encode c x) (encode c y)) → Fin (M*P))
    (hf : StrictMono f) (hg : StrictMono g)
    (hunequal : (unequalEdges x y hx hy hP f g).card ≤
      200*(M*P-lcs (encode c x) (encode c y))+2*M*a₀) :
    P*deficit M x y ≤ 201*deficit (M*P) (encode c x) (encode c y)+2*M*a₀ := by
  classical
  let r := lcs (encode c x) (encode c y)
  let eqedges : Finset (Fin r) := Finset.univ.filter fun t =>
    originalLetterAtBit x hx hP (f t) = originalLetterAtBit y hy hP (g t)
  have hfx : ∀ t, (f t).val/P < x.length := by
    intro t
    rw [hx]
    exact (Nat.div_lt_iff_lt_mul hP).mpr (f t).isLt
  have hgy : ∀ t, (g t).val/P < y.length := by
    intro t
    rw [hy]
    exact (Nat.div_lt_iff_lt_mul hP).mpr (g t).isLt
  have hequal : eqedges.card ≤ P*lcs x y := by
    apply equal_label_subset_card_le hP x y (fun t => (f t).val) (fun t => (g t).val)
      (Fin.val_strictMono.comp hf) (Fin.val_strictMono.comp hg) hfx hgy eqedges
    intro t ht
    exact (Finset.mem_filter.mp ht).2
  have hpartition : r = eqedges.card + (unequalEdges x y hx hy hP f g).card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin r)))
      (p := fun t => originalLetterAtBit x hx hP (f t) =
        originalLetterAtBit y hy hP (g t))
    simpa only [eqedges, unequalEdges, Finset.card_univ, Fintype.card_fin] using h.symm
  have hr : r ≤ M*P := by
    have h := lcs_le_length_left (encode c x) (encode c y)
    simpa only [length_encode, hx] using h
  have hL : lcs x y ≤ M := by simpa only [hx] using lcs_le_length_left x y
  exact block_counts_to_additive hpartition
    (show r+deficit (M*P) (encode c x) (encode c y) = M*P by
      simp only [deficit]; exact Nat.add_sub_of_le hr)
    (show deficit M x y+lcs x y=M by
      simp only [deficit]; exact Nat.sub_add_cancel hL)
    hequal hunequal

end TreeEdit.BinaryLower.Code

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.Code


theorem solution.{u,v} : type_of% @_root_.OAI.TreeEdit.BinaryLower.Code.additive_of_longest_unequal_bound.{u,v} := @_root_.OAI.TreeEdit.BinaryLower.Code.additive_of_longest_unequal_bound.{u,v}
