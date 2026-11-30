-- Prove2me | solution 1 for ChromaticReconstruction.blk_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T01:18:13.781818+00:00
-- url     : https://prove2.me/submissions/7925d5b3-57ac-456b-a04a-ace335b6bb54

import Definitions.hex_f6.hex_d3.Def_RequestProject_PhiFormula
import Definitions.hex_c2.hex_c4.Def_RequestProject_LeafExtMaster
import Theorems.hex_cb.hex_93.Thm_ChromaticReconstruction_leafExt_adj_inl_inl
import Theorems.hex_b5.hex_e0.Thm_ChromaticReconstruction_leafExt_adj_inl_inr
import Theorems.hex_67.hex_db.Thm_ChromaticReconstruction_leafExt_adj_inr_inl
import Theorems.hex_ed.hex_17.Thm_ChromaticReconstruction_leafExt_adj_inr_inr
import Theorems.hex_03.hex_c2.Thm_ChromaticReconstruction_killP1_X_one
attribute [local simp] ChromaticReconstruction.killP1_X_one


attribute [local simp] ChromaticReconstruction.leafExt_adj_inl_inl
attribute [local simp] ChromaticReconstruction.leafExt_adj_inl_inr
attribute [local simp] ChromaticReconstruction.leafExt_adj_inr_inl
attribute [local simp] ChromaticReconstruction.leafExt_adj_inr_inr

set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
variable {K : Type*} [Fintype K] (S : SimpleGraph K) (m : K → ℕ)
variable {S m}
namespace ChromaticReconstruction
theorem _root_.solution (l0 : Σ i, Fin (m i)) : Function.Injective (blk m l0) := by
  intro C C' h
  ext i
  have : (Sum.inl i : K ⊕ Σ i, Fin (m i)) ∈ blk m l0 C ↔ Sum.inl i ∈ blk m l0 C' := by rw [h]
  simpa [blk] using this
end ChromaticReconstruction
