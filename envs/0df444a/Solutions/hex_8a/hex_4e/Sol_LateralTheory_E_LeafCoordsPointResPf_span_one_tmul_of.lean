-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.span_one_tmul_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:09:11.743469+00:00
-- url     : https://prove2.me/submissions/b29aff7f-d1e2-45cf-918b-c947cf90940e

import Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
import Definitions.hex_f7.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfY
import Theorems.hex_7d.hex_5b.Thm_GlobalTheory_SS_DefectZero_span_one_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_6e.hex_67.Thm_LateralTheory_E_LeafCoordsPointResPf_span_one_tmul
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (P : Ideal B) [P.IsPrime]
    (S : Set M) (hS : Submodule.span B S = ⊤) :
    Submodule.span P.ResidueField ((fun m => (1 : P.ResidueField) ⊗ₜ[B] m) '' S) = ⊤ := by
  rw [eq_top_iff, ← span_one_tmul (M := M) P, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  have hm : m ∈ Submodule.span B S := hS ▸ trivial
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => dsimp only at hx hy ⊢; rw [TensorProduct.tmul_add]; exact add_mem hx hy
  | smul b x _ hx =>
    dsimp only at hx ⊢
    rw [TensorProduct.tmul_smul, ← algebraMap_smul P.ResidueField b]
    exact Submodule.smul_mem _ _ hx
end LateralTheory.E.LeafCoordsPointResPf
