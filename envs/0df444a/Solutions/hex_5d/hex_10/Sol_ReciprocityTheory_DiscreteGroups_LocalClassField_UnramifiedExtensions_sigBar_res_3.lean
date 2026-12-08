-- Prove2me | solution 3 for ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions.sigBar_res
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:41:27.642973+00:00
-- url     : https://prove2.me/submissions/406375cd-f7b3-4bb6-9186-a69ca62dc4c9

import Definitions.hex_82.hex_b9.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_MemOfPowQKSubOne
import Definitions.hex_ef.hex_03.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_PowPowSuccSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.UnramifiedExtensions
open _root_.Neutral.B1 ReciprocityTheory.DiscreteGroups.LocalClassField Polynomial
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
theorem solution (σ : GK p K) (x : Obar p) : sigBar σ (res x) = res (sigO σ x) := by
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
  | (try unfold sigBar; try unfold res; try unfold sigO; first | rfl | ring | abel | norm_num | simp_all | grind)
