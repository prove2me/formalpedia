-- Prove2me | solution 1 for DeciSigma1.Holes.Fresh.upperParse_eq_parseText
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:38:25.982775+00:00
-- url     : https://prove2.me/submissions/fcd8b53f-31c8-4be6-826d-3da10fd8e80f

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_f1.hex_df.Def_LeanPool_DeciSigma1_Holes_Fresh_ChannelPreservation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Definitions.hex_06.hex_4d.Def_LeanPool_DeciSigma1_Holes_Fresh_Bound
public import Theorems.hex_28.hex_7d.Thm_DeciSigma1_Holes_Fresh_depthCut_bounds
public import Theorems.hex_07.hex_fc.Thm_DeciSigma1_Holes_Fresh_card_relativeCuts
public import Theorems.hex_b3.hex_e9.Thm_DeciSigma1_Holes_Fresh_depthCutAt_translate
public import Theorems.hex_43.hex_54.Thm_DeciSigma1_Holes_Fresh_occurrenceText_length
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_7f.hex_c2.Thm_DeciSigma1_Holes_Fresh_length_reversedBlocks
public import Theorems.hex_84.hex_0d.Thm_DeciSigma1_Holes_Fresh_length_upperSeq
public import Theorems.hex_8c.hex_b1.Thm_DeciSigma1_Holes_Fresh_marker_zero
public import Theorems.hex_bc.hex_ed.Thm_DeciSigma1_Holes_Fresh_mem_active_one
public import Theorems.hex_b7.hex_de.Thm_DeciSigma1_Holes_Fresh_mem_active_zero
public import Theorems.hex_17.hex_7e.Thm_DeciSigma1_Holes_Fresh_upperOcc_spec
public import Theorems.hex_57.hex_c5.Thm_DeciSigma1_Words_deletePositions_empty
public import Theorems.hex_3b.hex_35.Thm_DeciSigma1_Words_deletePositions_nil
public import Theorems.hex_b4.hex_6c.Thm_DeciSigma1_Words_greatestPreimage_empty
public import Theorems.hex_e5.hex_38.Thm_DeciSigma1_Words_retainedCount_empty
public import Theorems.hex_c1.hex_80.Thm_DeciSigma1_Words_retainedCount_greatestPreimage
public import Theorems.hex_a4.hex_0c.Thm_DeciSigma1_Words_retainedCount_zero
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.Holes.Fresh.length_reversedBlocks
attribute [local simp] DeciSigma1.Holes.Fresh.length_upperSeq
attribute [local simp] DeciSigma1.Holes.Fresh.marker_zero
attribute [local simp] DeciSigma1.Holes.Fresh.mem_active_one
attribute [local simp] DeciSigma1.Holes.Fresh.mem_active_zero
attribute [local simp] DeciSigma1.Words.deletePositions_empty
attribute [local simp] DeciSigma1.Words.deletePositions_nil
attribute [local simp] DeciSigma1.Words.greatestPreimage_empty
attribute [local simp] DeciSigma1.Words.retainedCount_empty
attribute [local simp] DeciSigma1.Words.retainedCount_greatestPreimage
attribute [local simp] DeciSigma1.Words.retainedCount_zero
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc



set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α}
variable {S : Type} [Fintype S] [DecidableEq S] {T : Table α S k}
namespace DeciSigma1.Holes.Fresh
theorem _root_.solution {t : ℕ} {o : Fin k × ℕ × ℕ}
    (ho : o ∈ upperOccurrences W t) : upperParse W t o =
        parseText (occurrenceText W o) (occurrenceCuts W t o) := by
  obtain ⟨hse, hew, he, hs, _⟩ := upperOcc_spec ho
  have hlen := occurrenceText_length ho
  have hcard : (occurrenceCuts W t o).card = lowerBlockCount W t o := card_relativeCuts _ _ _
  simp only [upperParse, reversedBlocks, parseText, hcard, hlen]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro d hd
  have hd' : d < anchorCount (anchors W t o.1) o.2.1 o.2.2 := List.mem_range.mp hd
  have h1 := depthCutAt_translate hse he hs (d := d) (by omega)
  have h2 := depthCutAt_translate hse he hs (d := d + 1) (by omega)
  change ((W o.1).drop (depthCut W t o (d + 1))).take
      (depthCut W t o d - depthCut W t o (d + 1)) = _
  simp only [depthCut, h1, h2, Nat.add_sub_add_left, occurrenceText, List.drop_take, List.drop_drop,
    List.take_take, occurrenceCuts]
  congr 1
  have hbd :=
      (depthCut_bounds ho (show d ≤ lowerBlockCount W t o from Nat.le_of_lt
          (List.mem_range.mp hd))).2
  simp only [depthCut, h1] at hbd
  omega
end DeciSigma1.Holes.Fresh
