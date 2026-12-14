-- Prove2me | solution 2 for CrystallineSemistableComparison.GlueLim.hom_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:27:40.503908+00:00
-- url     : https://prove2.me/submissions/b0a6c7e3-496f-4093-8414-f1c0c9c52b84

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_bd.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ActSmul
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueLim
variable {R : Type} [CommRing R] {Γ : Type} (S : ℕ → Sys.{1} R) {σ : Γ → R →+* R} (act : ∀ j g, Sys.Hom (S j) (S j) (σ g))
theorem solution {R' : Type} [CommRing R'] {S₁ : Sys.{1} R} {S₂ : Sys.{1} R'} {τ : R →+* R'} (φ : Sys.Hom S₁ S₂ τ) (c : R)
    (x : S₁.lim) : φ.lim.toAddMonoidHom (c • x) = τ c • φ.lim.toAddMonoidHom x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lim.toAddMonoidHom; first | rfl | ring | abel | norm_num | simp_all | grind)
