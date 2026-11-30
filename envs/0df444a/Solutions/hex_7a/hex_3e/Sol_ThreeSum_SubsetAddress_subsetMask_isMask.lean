-- Prove2me | solution 1 for ThreeSum.SubsetAddress.subsetMask_isMask
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:08:38.298542+00:00
-- url     : https://prove2.me/submissions/dd871864-9a53-4fa4-8be9-c3c91ee17cd0

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Embedding
import Mathlib.Combinatorics.Colex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Definitions.hex_1c.hex_e0.Def_Submission_ThreeSum_SubsetAddress
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_da.hex_56.Thm_ThreeSum_SubsetAddress_maskOf_isMask
import Theorems.hex_fb.hex_4d.Thm_ThreeSum_SubsetAddress_natPositions_subset
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card

set_option autoImplicit false
open ThreeSum ThreeSum.SubsetAddress
set_option maxRecDepth 4000
open Finset
open scoped BigOperators
namespace ThreeSum.SubsetAddress
theorem _root_.solution {L : ℕ} (s : Finset (Fin L)) :
    IsMask L s.card (subsetMask s) := by
  simpa only [natPositions_card, subsetMask] using maskOf_isMask (natPositions_subset s)
end ThreeSum.SubsetAddress
