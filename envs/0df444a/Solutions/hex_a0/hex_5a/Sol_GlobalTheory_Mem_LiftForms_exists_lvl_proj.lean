-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.exists_lvl_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:27:46.043537+00:00
-- url     : https://prove2.me/submissions/0a2de59e-4f96-4b02-b1f2-9b58b18c49b2

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Theorems.hex_61.hex_e5.Thm_GlobalTheory_Mem_LiftForms_hform_orth
import Theorems.hex_ed.hex_8a.Thm_GlobalTheory_Mem_LiftForms_csum_hform
import Theorems.hex_16.hex_a7.Thm_GlobalTheory_Mem_LiftForms_gaOp_coord
import Theorems.hex_a5.hex_0e.Thm_GlobalTheory_Mem_LiftForms_lvlForm_apply
import Theorems.hex_63.hex_06.Thm_GlobalTheory_Mem_LiftForms_gaOp_mem
import Theorems.hex_23.hex_84.Thm_Formalism_L2_DIV_BlockDat_lf_lvl_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution (h : BlockHyp B ℓ v0 s) (hZ : ∀ g, ∀ f ∈ Z, B.r g f ∈ Z) {f : B.S.Forms} (hf : f ∈ Z) :
    ∃ x, lvlForm B.S B.r ℓ.P ℓ.ψ x ∈ Z ∧ ∀ y, B.S.csum (lvlForm B.S B.r ℓ.P ℓ.ψ y) (lvlForm B.S B.r ℓ.P ℓ.ψ x) =
      B.S.csum (lvlForm B.S B.r ℓ.P ℓ.ψ y) f := by
  obtain ⟨u, rfl⟩ := B.S.basis.equivFun.symm.surjective f
  refine ⟨B.S.lvlPr B.r ℓ.P ℓ.ψ *ᵥ u, ?_, fun y => ?_⟩
  · rw [lvlForm_apply, Matrix.mulVec_mulVec, (BlockDat.lf_lvl_proj h).2, ← gaOp_coord]
    exact gaOp_mem _ _ hZ _ hf
  · rw [lvlForm_apply, lvlForm_apply, csum_hform, csum_hform, hform_orth (BlockDat.lf_lvl_proj h).1]
end GlobalTheory.Mem.LiftForms
