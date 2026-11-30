-- Prove2me | solution 1 for PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose.invT_mem_unipRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:48:22.304136+00:00
-- url     : https://prove2.me/submissions/b8e13c06-2839-485d-b8ac-3b71f372f6b8

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_WhittakerSupportTildeOf
import Theorems.hex_4c.hex_e2.Thm_P2M_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_val_invT__3af7ebbc18d5
import Theorems.hex_68.hex_0b.Thm_P2M_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_mem_unipRad_iff__4bf144a1cef1
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option linter.unusedSectionVars false
open PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose
theorem _root_.solution {s N : ℕ} {d d' : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N)
    (e' : (Σ a, Fin (d' a)) ≃ Fin N) (he : ∀ x, (e'.symm x).1 = Fin.rev (e.symm x).1) {g : GL (Fin N) k}
    (hg : g ∈ unipRad k e) : GlobalTheory.CuspRep.invT N k g ∈ unipRad k e' := by
  have hi := (mem_unipRad_iff' e _).1 (inv_mem hg)
  refine (mem_unipRad_iff' e' _).2 fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩
  · rw [val_invT', Matrix.transpose_apply]
    refine (hi y x).1 ?_
    rw [he, he] at hxy
    exact Fin.rev_lt_rev.1 hxy
  · rw [val_invT', Matrix.transpose_apply, (hi y x).2 ?_]
    · by_cases hxy' : x = y
      · subst hxy'; rfl
      · rw [Matrix.one_apply_ne hxy', Matrix.one_apply_ne (Ne.symm hxy')]
    · rw [he, he] at hxy; exact (Fin.rev_injective hxy).symm
end PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.WhittakerInverseTranspose
