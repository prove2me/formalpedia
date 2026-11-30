-- Prove2me | solution 1 for BookProof.DirectSumEsa.fockH_essentiallySelfAdjointOn
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T15:17:52.779058+00:00
-- url     : https://prove2.me/submissions/bf55ded8-e965-4dd8-9c76-91914039acef

-- Generated from ChapterDirectSumEsa.lean — theorem BookProof.DirectSumEsa.fockH_essentiallySelfAdjointOn
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Theorems.hex_59.hex_fe.Thm_BookProof_DirectSumEsa_subtype_comp_dsOpD
import Theorems.hex_87.hex_74.Thm_BookProof_DirectSumEsa_dsOp_essentiallySelfAdjointOn
import Theorems.hex_87.hex_ea.Thm_BookProof_DirectSumEsa_dsOp_symmetricOn
import Theorems.hex_9c.hex_b6.Thm_BookProof_DirectSumEsa_essentiallySelfAdjointOn_of_hasZeroDeficiencyOn
import Theorems.hex_30.hex_34.Thm_BookProof_NavierStokesFlow_FockContinuum_multOp_isSymmetricDom
import Theorems.hex_dc.hex_85.Thm_BookProof_NavierStokesFlow_FockContinuum_multOp_hasZeroDeficiencyOn
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.DirectSumEsa


open scoped ENNReal


open BookProof.FarisLavine

noncomputable section

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
  [∀ i, InnerProductSpace ℂ (G i)]

variable {D : ∀ i, Submodule ℂ (G i)}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
open BookProof BookProof.DirectSumEsa in
theorem ds_gen_esa (A : ∀ i, D i →ₗ[ℂ] D i) (h : ∀ i, BookProof.NavierStokesFlow.HasZeroDeficiencyOn (D i) (A i)) :
    EssentiallySelfAdjointOn (dsCore D) ((dsCore D).subtype.comp (dsOpD A)) := by
  rw [BookProof.DirectSumEsa.subtype_comp_dsOpD]
  exact BookProof.DirectSumEsa.dsOp_essentiallySelfAdjointOn _ (fun i =>
    BookProof.DirectSumEsa.essentiallySelfAdjointOn_of_hasZeroDeficiencyOn (A i) (h i))

open BookProof BookProof.DirectSumEsa in
theorem ds_gen_sym (A : ∀ i, D i →ₗ[ℂ] D i) (hsym : ∀ i, BookProof.NavierStokesFlow.FullEsa.IsSymmetricDom (A i)) :
    SymmetricOn (dsCore D) ((dsCore D).subtype.comp (dsOpD A)) := by
  rw [BookProof.DirectSumEsa.subtype_comp_dsOpD]
  exact BookProof.DirectSumEsa.dsOp_symmetricOn _ (fun i x y => hsym i x y)

open BookProof BookProof.DirectSumEsa in
theorem solution {w : ℝ → ℝ} (hw : Measurable w) :
    EssentiallySelfAdjointOn (fockCore w) ((fockCore w).subtype.comp (fockH hw)) := by 
  exact ds_gen_esa _ (fun n => by exact BookProof.NavierStokesFlow.FockContinuum.multOp_hasZeroDeficiencyOn _ _)
