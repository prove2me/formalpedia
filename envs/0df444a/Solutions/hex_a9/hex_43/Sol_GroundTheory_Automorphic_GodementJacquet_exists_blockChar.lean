-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_blockChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:55:42.532793+00:00
-- url     : https://prove2.me/submissions/6b65444c-d820-434f-973f-86136414cc58

import Mathlib
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Theorems.hex_d4.hex_ac.Thm_GroundTheory_Automorphic_GodementJacquet_blockUnif_mem_center
import Theorems.hex_5c.hex_26.Thm_GroundTheory_Automorphic_exists_central_character


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) [σ.IsIrreducible] :
    ∃ ω : Set.range β → ℂ, ∀ b v, σ (blockUnif F b) v = ω b • v := by
  choose ω hω using fun b : Set.range β =>
    exists_central_character hσ (blockUnif_mem_center (F := F) (β := β) b)
  exact ⟨ω, hω⟩
end GroundTheory.Automorphic.GodementJacquet
