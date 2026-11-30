-- Prove2me | solution 1 for Scott1980.Neighborhood.Example62Regular.treeLang_select
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:59:19.944122+00:00
-- url     : https://prove2.me/submissions/98df7b6b-6743-49b5-b866-0438942017c8

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
import Theorems.hex_0d.hex_2c.Thm_Scott1980_Neighborhood_Example62Regular_select_apply
import Theorems.hex_44.hex_29.Thm_Scott1980_Neighborhood_Example62Regular_select_nil
import Theorems.hex_a7.hex_f6.Thm_Scott1980_Neighborhood_Example62Regular_pos_select
import Theorems.hex_55.hex_82.Thm_Scott1980_Neighborhood_Example62Regular_mem_treeLang
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_apply
attribute [local simp] Scott1980.Neighborhood.Example62Regular.select_nil
attribute [local simp] Scott1980.Neighborhood.Example62Regular.pos_select
attribute [local simp] Scott1980.Neighborhood.Example62Regular.mem_treeLang

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}
namespace Scott1980.Neighborhood.Example62Regular
theorem _root_.solution (a : Tree n) (σ : List (Fin n)) :
    treeLang (select a σ) = (treeLang a).leftQuotient σ := by
  ext τ
  simp only [mem_treeLang, select_apply, Language.mem_leftQuotient]
end Scott1980.Neighborhood.Example62Regular
