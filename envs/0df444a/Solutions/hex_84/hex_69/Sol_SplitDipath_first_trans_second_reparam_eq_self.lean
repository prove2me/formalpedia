-- Prove2me | solution 1 for SplitDipath.first_trans_second_reparam_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:24:33.600572+00:00
-- url     : https://prove2.me/submissions/71db84ea-03c6-45ef-9121-feb857803d1a

import Definitions.hex_f8.hex_7b.Def_Lean4_SplitPath_split_path
import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_6e.hex_36.Thm_SplitPath_first_trans_second_reparam_eq_self_aux


set_option autoImplicit true
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitDipath
open SplitPath
open scoped unitInterval
namespace SplitDipath
theorem _root_.solution (γ : Dipath x₀ x₁) {T: I} (hT₀ : 0 < T) (hT₁ : T < 1) :
  γ = ((FirstPart γ T).trans (SecondPart γ T)).reparam
    (trans_reparam_map hT₀ hT₁) (trans_reparam_map_zero _ _) (trans_reparam_map_one _ _) := by
  ext t
  exact first_trans_second_reparam_eq_self_aux (γ : Path x₀ x₁) t hT₀ hT₁
end SplitDipath
