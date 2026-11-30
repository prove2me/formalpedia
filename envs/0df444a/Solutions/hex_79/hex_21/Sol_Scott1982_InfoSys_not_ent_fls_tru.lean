-- Prove2me | solution 1 for Scott1982.InfoSys.not_ent_fls_tru
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:22:37.654956+00:00
-- url     : https://prove2.me/submissions/94fd1ada-ad34-4553-b9d2-b028909238c6

import Mathlib.Data.Multiset.MapFold
import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d2.hex_aa.Def_Scott1982_Factoid25
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_7f.hex_52.Def_Scott1982_Factoid75
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
attribute [local simp] Scott1982.Constructive.mem_funion
attribute [local simp] Scott1982.InfoSys.ApproximableMap.mem_toElement



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
open ApproximableMap
namespace Scott1982.InfoSys
theorem _root_.solution : ¬ boolSystem.Ent {BoolToken.fls} BoolToken.tru := by
  intro ⟨⟨p, hp⟩, hAll⟩
  have hfls : boolSat p .fls := hp .fls (Finset.mem_singleton_self _)
  have htru : boolSat p .tru := hAll p hp
  cases p <;> simp only [boolSat] at htru hfls
end Scott1982.InfoSys
